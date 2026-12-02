import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part113
import Frankl.CertificateFeatureReplay.Part111
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3616_0_0j0 : SpanFeatureComponent (atomOwner ⟨3616,by decide⟩) 126 (⟨63,100,by decide,by decide⟩ : ℚ) (⟨6967367,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3616_0_0v (by simp) n3616_0_0t0
private theorem n3616_0_0j1 : SpanFeatureComponent (atomOwner ⟨3616,by decide⟩) 126 (⟨63,100,by decide,by decide⟩ : ℚ) (⟨6967367,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3616_0_0v (by simp) n3616_0_0t1
private theorem n3616_0_0j2 : SpanFeatureComponent (atomOwner ⟨3616,by decide⟩) 126 (⟨63,100,by decide,by decide⟩ : ℚ) (⟨6967367,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3616_0_0v (by simp) n3616_0_0t2
private theorem n3616_0_0j3 : SpanFeatureComponent (atomOwner ⟨3616,by decide⟩) 126 (⟨63,100,by decide,by decide⟩ : ℚ) (⟨6967367,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3616_0_0v (by simp) n3616_0_0t3
private theorem n3616_0_0j5 : SpanFeatureComponent (atomOwner ⟨3616,by decide⟩) 126 (⟨63,100,by decide,by decide⟩ : ℚ) (⟨6967367,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3616_0_0v (by simp) n3616_0_0t5
private theorem n3616_0_0j6 : SpanFeatureComponent (atomOwner ⟨3616,by decide⟩) 126 (⟨63,100,by decide,by decide⟩ : ℚ) (⟨6967367,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3616_0_0v (fun _ => activeSpan126) n3616_0_0t6
private theorem n3616_0_0j7 : SpanFeatureComponent (atomOwner ⟨3616,by decide⟩) 126 (⟨63,100,by decide,by decide⟩ : ℚ) (⟨6967367,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3616_0_0v (by simp) n3616_0_0t7
private theorem n3616_0_0j8 : SpanFeatureComponent (atomOwner ⟨3616,by decide⟩) 126 (⟨63,100,by decide,by decide⟩ : ℚ) (⟨6967367,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3616_0_0v (by simp) n3616_0_0t8
private theorem n3616_0_0j9 : SpanFeatureComponent (atomOwner ⟨3616,by decide⟩) 126 (⟨63,100,by decide,by decide⟩ : ℚ) (⟨6967367,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3616_0_0v (by simp) n3616_0_0t9
private theorem n3616_0_0j4 : SpanFeatureComponent (atomOwner ⟨3616,by decide⟩) 126 (⟨63,100,by decide,by decide⟩ : ℚ) (⟨6967367,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3616_valid endpointValue3617_valid endpointPass3616_4
private theorem n3616_0_0j10 : SpanFeatureComponent (atomOwner ⟨3616,by decide⟩) 126 (⟨63,100,by decide,by decide⟩ : ℚ) (⟨6967367,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3616_valid endpointValue3617_valid endpointPass3616_10
theorem atomReplay3616 : Numerics.SpanFeatureBounds (atomOwner ⟨3616,by decide⟩) (atomSpan ⟨3616,by decide⟩) (atomLeft ⟨3616,by decide⟩) (atomRight ⟨3616,by decide⟩) := by
  have hs : atomSpan ⟨3616,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3616,by decide⟩ = (⟨63,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3616,by decide⟩ = (⟨6967367,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3616_0_0j0
  · exact n3616_0_0j1
  · exact n3616_0_0j2
  · exact n3616_0_0j3
  · exact n3616_0_0j4
  · exact n3616_0_0j5
  · exact n3616_0_0j6
  · exact n3616_0_0j7
  · exact n3616_0_0j8
  · exact n3616_0_0j9
  · exact n3616_0_0j10
private theorem n3617_0_0j0 : SpanFeatureComponent (atomOwner ⟨3617,by decide⟩) 126 (⟨6967367,11059200,by decide,by decide⟩ : ℚ) (⟨2064431,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3617_0_0v (by simp) n3617_0_0t0
private theorem n3617_0_0j1 : SpanFeatureComponent (atomOwner ⟨3617,by decide⟩) 126 (⟨6967367,11059200,by decide,by decide⟩ : ℚ) (⟨2064431,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3617_0_0v (by simp) n3617_0_0t1
private theorem n3617_0_0j2 : SpanFeatureComponent (atomOwner ⟨3617,by decide⟩) 126 (⟨6967367,11059200,by decide,by decide⟩ : ℚ) (⟨2064431,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3617_0_0v (by simp) n3617_0_0t2
private theorem n3617_0_0j3 : SpanFeatureComponent (atomOwner ⟨3617,by decide⟩) 126 (⟨6967367,11059200,by decide,by decide⟩ : ℚ) (⟨2064431,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3617_0_0v (by simp) n3617_0_0t3
private theorem n3617_0_0j5 : SpanFeatureComponent (atomOwner ⟨3617,by decide⟩) 126 (⟨6967367,11059200,by decide,by decide⟩ : ℚ) (⟨2064431,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3617_0_0v (by simp) n3617_0_0t5
private theorem n3617_0_0j6 : SpanFeatureComponent (atomOwner ⟨3617,by decide⟩) 126 (⟨6967367,11059200,by decide,by decide⟩ : ℚ) (⟨2064431,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3617_0_0v (fun _ => activeSpan126) n3617_0_0t6
private theorem n3617_0_0j7 : SpanFeatureComponent (atomOwner ⟨3617,by decide⟩) 126 (⟨6967367,11059200,by decide,by decide⟩ : ℚ) (⟨2064431,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3617_0_0v (by simp) n3617_0_0t7
private theorem n3617_0_0j8 : SpanFeatureComponent (atomOwner ⟨3617,by decide⟩) 126 (⟨6967367,11059200,by decide,by decide⟩ : ℚ) (⟨2064431,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3617_0_0v (by simp) n3617_0_0t8
private theorem n3617_0_0j9 : SpanFeatureComponent (atomOwner ⟨3617,by decide⟩) 126 (⟨6967367,11059200,by decide,by decide⟩ : ℚ) (⟨2064431,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3617_0_0v (by simp) n3617_0_0t9
private theorem n3617_0_0j4 : SpanFeatureComponent (atomOwner ⟨3617,by decide⟩) 126 (⟨6967367,11059200,by decide,by decide⟩ : ℚ) (⟨2064431,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3617_valid endpointValue3618_valid endpointPass3617_4
private theorem n3617_0_0j10 : SpanFeatureComponent (atomOwner ⟨3617,by decide⟩) 126 (⟨6967367,11059200,by decide,by decide⟩ : ℚ) (⟨2064431,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3617_valid endpointValue3618_valid endpointPass3617_10
theorem atomReplay3617 : Numerics.SpanFeatureBounds (atomOwner ⟨3617,by decide⟩) (atomSpan ⟨3617,by decide⟩) (atomLeft ⟨3617,by decide⟩) (atomRight ⟨3617,by decide⟩) := by
  have hs : atomSpan ⟨3617,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3617,by decide⟩ = (⟨6967367,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3617,by decide⟩ = (⟨2064431,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3617_0_0j0
  · exact n3617_0_0j1
  · exact n3617_0_0j2
  · exact n3617_0_0j3
  · exact n3617_0_0j4
  · exact n3617_0_0j5
  · exact n3617_0_0j6
  · exact n3617_0_0j7
  · exact n3617_0_0j8
  · exact n3617_0_0j9
  · exact n3617_0_0j10
private theorem n3618_0_0j0 : SpanFeatureComponent (atomOwner ⟨3618,by decide⟩) 126 (⟨2064431,3276800,by decide,by decide⟩ : ℚ) (⟨870947,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3618_0_0v (by simp) n3618_0_0t0
private theorem n3618_0_0j1 : SpanFeatureComponent (atomOwner ⟨3618,by decide⟩) 126 (⟨2064431,3276800,by decide,by decide⟩ : ℚ) (⟨870947,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3618_0_0v (by simp) n3618_0_0t1
private theorem n3618_0_0j2 : SpanFeatureComponent (atomOwner ⟨3618,by decide⟩) 126 (⟨2064431,3276800,by decide,by decide⟩ : ℚ) (⟨870947,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3618_0_0v (by simp) n3618_0_0t2
private theorem n3618_0_0j3 : SpanFeatureComponent (atomOwner ⟨3618,by decide⟩) 126 (⟨2064431,3276800,by decide,by decide⟩ : ℚ) (⟨870947,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3618_0_0v (by simp) n3618_0_0t3
private theorem n3618_0_0j5 : SpanFeatureComponent (atomOwner ⟨3618,by decide⟩) 126 (⟨2064431,3276800,by decide,by decide⟩ : ℚ) (⟨870947,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3618_0_0v (by simp) n3618_0_0t5
private theorem n3618_0_0j6 : SpanFeatureComponent (atomOwner ⟨3618,by decide⟩) 126 (⟨2064431,3276800,by decide,by decide⟩ : ℚ) (⟨870947,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3618_0_0v (fun _ => activeSpan126) n3618_0_0t6
private theorem n3618_0_0j7 : SpanFeatureComponent (atomOwner ⟨3618,by decide⟩) 126 (⟨2064431,3276800,by decide,by decide⟩ : ℚ) (⟨870947,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3618_0_0v (by simp) n3618_0_0t7
private theorem n3618_0_0j8 : SpanFeatureComponent (atomOwner ⟨3618,by decide⟩) 126 (⟨2064431,3276800,by decide,by decide⟩ : ℚ) (⟨870947,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3618_0_0v (by simp) n3618_0_0t8
private theorem n3618_0_0j9 : SpanFeatureComponent (atomOwner ⟨3618,by decide⟩) 126 (⟨2064431,3276800,by decide,by decide⟩ : ℚ) (⟨870947,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3618_0_0v (by simp) n3618_0_0t9
private theorem n3618_0_0j4 : SpanFeatureComponent (atomOwner ⟨3618,by decide⟩) 126 (⟨2064431,3276800,by decide,by decide⟩ : ℚ) (⟨870947,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3618_valid endpointValue3619_valid endpointPass3618_4
private theorem n3618_0_0j10 : SpanFeatureComponent (atomOwner ⟨3618,by decide⟩) 126 (⟨2064431,3276800,by decide,by decide⟩ : ℚ) (⟨870947,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3618_valid endpointValue3619_valid endpointPass3618_10
theorem atomReplay3618 : Numerics.SpanFeatureBounds (atomOwner ⟨3618,by decide⟩) (atomSpan ⟨3618,by decide⟩) (atomLeft ⟨3618,by decide⟩) (atomRight ⟨3618,by decide⟩) := by
  have hs : atomSpan ⟨3618,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3618,by decide⟩ = (⟨2064431,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3618,by decide⟩ = (⟨870947,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3618_0_0j0
  · exact n3618_0_0j1
  · exact n3618_0_0j2
  · exact n3618_0_0j3
  · exact n3618_0_0j4
  · exact n3618_0_0j5
  · exact n3618_0_0j6
  · exact n3618_0_0j7
  · exact n3618_0_0j8
  · exact n3618_0_0j9
  · exact n3618_0_0j10
private theorem n3619_0_0j0 : SpanFeatureComponent (atomOwner ⟨3619,by decide⟩) 126 (⟨870947,1382400,by decide,by decide⟩ : ℚ) (⟨55741843,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3619_0_0v (by simp) n3619_0_0t0
private theorem n3619_0_0j1 : SpanFeatureComponent (atomOwner ⟨3619,by decide⟩) 126 (⟨870947,1382400,by decide,by decide⟩ : ℚ) (⟨55741843,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3619_0_0v (by simp) n3619_0_0t1
private theorem n3619_0_0j2 : SpanFeatureComponent (atomOwner ⟨3619,by decide⟩) 126 (⟨870947,1382400,by decide,by decide⟩ : ℚ) (⟨55741843,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3619_0_0v (by simp) n3619_0_0t2
private theorem n3619_0_0j3 : SpanFeatureComponent (atomOwner ⟨3619,by decide⟩) 126 (⟨870947,1382400,by decide,by decide⟩ : ℚ) (⟨55741843,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3619_0_0v (by simp) n3619_0_0t3
private theorem n3619_0_0j5 : SpanFeatureComponent (atomOwner ⟨3619,by decide⟩) 126 (⟨870947,1382400,by decide,by decide⟩ : ℚ) (⟨55741843,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3619_0_0v (by simp) n3619_0_0t5
private theorem n3619_0_0j6 : SpanFeatureComponent (atomOwner ⟨3619,by decide⟩) 126 (⟨870947,1382400,by decide,by decide⟩ : ℚ) (⟨55741843,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3619_0_0v (fun _ => activeSpan126) n3619_0_0t6
private theorem n3619_0_0j7 : SpanFeatureComponent (atomOwner ⟨3619,by decide⟩) 126 (⟨870947,1382400,by decide,by decide⟩ : ℚ) (⟨55741843,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3619_0_0v (by simp) n3619_0_0t7
private theorem n3619_0_0j8 : SpanFeatureComponent (atomOwner ⟨3619,by decide⟩) 126 (⟨870947,1382400,by decide,by decide⟩ : ℚ) (⟨55741843,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3619_0_0v (by simp) n3619_0_0t8
private theorem n3619_0_0j9 : SpanFeatureComponent (atomOwner ⟨3619,by decide⟩) 126 (⟨870947,1382400,by decide,by decide⟩ : ℚ) (⟨55741843,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3619_0_0v (by simp) n3619_0_0t9
private theorem n3619_0_0j4 : SpanFeatureComponent (atomOwner ⟨3619,by decide⟩) 126 (⟨870947,1382400,by decide,by decide⟩ : ℚ) (⟨55741843,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3619_valid endpointValue3620_valid endpointPass3619_4
private theorem n3619_0_0j10 : SpanFeatureComponent (atomOwner ⟨3619,by decide⟩) 126 (⟨870947,1382400,by decide,by decide⟩ : ℚ) (⟨55741843,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3619_valid endpointValue3620_valid endpointPass3619_10
theorem atomReplay3619 : Numerics.SpanFeatureBounds (atomOwner ⟨3619,by decide⟩) (atomSpan ⟨3619,by decide⟩) (atomLeft ⟨3619,by decide⟩) (atomRight ⟨3619,by decide⟩) := by
  have hs : atomSpan ⟨3619,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3619,by decide⟩ = (⟨870947,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3619,by decide⟩ = (⟨55741843,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3619_0_0j0
  · exact n3619_0_0j1
  · exact n3619_0_0j2
  · exact n3619_0_0j3
  · exact n3619_0_0j4
  · exact n3619_0_0j5
  · exact n3619_0_0j6
  · exact n3619_0_0j7
  · exact n3619_0_0j8
  · exact n3619_0_0j9
  · exact n3619_0_0j10
private theorem n3620_0_0j0 : SpanFeatureComponent (atomOwner ⟨3620,by decide⟩) 126 (⟨55741843,88473600,by decide,by decide⟩ : ℚ) (⟨445940461,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3620_0_0v (by simp) n3620_0_0t0
private theorem n3620_0_0j1 : SpanFeatureComponent (atomOwner ⟨3620,by decide⟩) 126 (⟨55741843,88473600,by decide,by decide⟩ : ℚ) (⟨445940461,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3620_0_0v (by simp) n3620_0_0t1
private theorem n3620_0_0j2 : SpanFeatureComponent (atomOwner ⟨3620,by decide⟩) 126 (⟨55741843,88473600,by decide,by decide⟩ : ℚ) (⟨445940461,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3620_0_0v (by simp) n3620_0_0t2
private theorem n3620_0_0j3 : SpanFeatureComponent (atomOwner ⟨3620,by decide⟩) 126 (⟨55741843,88473600,by decide,by decide⟩ : ℚ) (⟨445940461,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3620_0_0v (by simp) n3620_0_0t3
private theorem n3620_0_0j5 : SpanFeatureComponent (atomOwner ⟨3620,by decide⟩) 126 (⟨55741843,88473600,by decide,by decide⟩ : ℚ) (⟨445940461,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3620_0_0v (by simp) n3620_0_0t5
private theorem n3620_0_0j6 : SpanFeatureComponent (atomOwner ⟨3620,by decide⟩) 126 (⟨55741843,88473600,by decide,by decide⟩ : ℚ) (⟨445940461,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3620_0_0v (fun _ => activeSpan126) n3620_0_0t6
private theorem n3620_0_0j7 : SpanFeatureComponent (atomOwner ⟨3620,by decide⟩) 126 (⟨55741843,88473600,by decide,by decide⟩ : ℚ) (⟨445940461,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3620_0_0v (by simp) n3620_0_0t7
private theorem n3620_0_0j8 : SpanFeatureComponent (atomOwner ⟨3620,by decide⟩) 126 (⟨55741843,88473600,by decide,by decide⟩ : ℚ) (⟨445940461,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3620_0_0v (by simp) n3620_0_0t8
private theorem n3620_0_0j9 : SpanFeatureComponent (atomOwner ⟨3620,by decide⟩) 126 (⟨55741843,88473600,by decide,by decide⟩ : ℚ) (⟨445940461,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3620_0_0v (by simp) n3620_0_0t9
private theorem n3620_0_0j4 : SpanFeatureComponent (atomOwner ⟨3620,by decide⟩) 126 (⟨55741843,88473600,by decide,by decide⟩ : ℚ) (⟨445940461,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3620_valid endpointValue3621_valid endpointPass3620_4
private theorem n3620_0_0j10 : SpanFeatureComponent (atomOwner ⟨3620,by decide⟩) 126 (⟨55741843,88473600,by decide,by decide⟩ : ℚ) (⟨445940461,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3620_valid endpointValue3621_valid endpointPass3620_10
theorem atomReplay3620 : Numerics.SpanFeatureBounds (atomOwner ⟨3620,by decide⟩) (atomSpan ⟨3620,by decide⟩) (atomLeft ⟨3620,by decide⟩) (atomRight ⟨3620,by decide⟩) := by
  have hs : atomSpan ⟨3620,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3620,by decide⟩ = (⟨55741843,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3620,by decide⟩ = (⟨445940461,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3620_0_0j0
  · exact n3620_0_0j1
  · exact n3620_0_0j2
  · exact n3620_0_0j3
  · exact n3620_0_0j4
  · exact n3620_0_0j5
  · exact n3620_0_0j6
  · exact n3620_0_0j7
  · exact n3620_0_0j8
  · exact n3620_0_0j9
  · exact n3620_0_0j10
private theorem n3621_0_0j0 : SpanFeatureComponent (atomOwner ⟨3621,by decide⟩) 126 (⟨445940461,707788800,by decide,by decide⟩ : ℚ) (⟨258071,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3621_0_0v (by simp) n3621_0_0t0
private theorem n3621_0_0j1 : SpanFeatureComponent (atomOwner ⟨3621,by decide⟩) 126 (⟨445940461,707788800,by decide,by decide⟩ : ℚ) (⟨258071,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3621_0_0v (by simp) n3621_0_0t1
private theorem n3621_0_0j2 : SpanFeatureComponent (atomOwner ⟨3621,by decide⟩) 126 (⟨445940461,707788800,by decide,by decide⟩ : ℚ) (⟨258071,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3621_0_0v (by simp) n3621_0_0t2
private theorem n3621_0_0j3 : SpanFeatureComponent (atomOwner ⟨3621,by decide⟩) 126 (⟨445940461,707788800,by decide,by decide⟩ : ℚ) (⟨258071,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3621_0_0v (by simp) n3621_0_0t3
private theorem n3621_0_0j5 : SpanFeatureComponent (atomOwner ⟨3621,by decide⟩) 126 (⟨445940461,707788800,by decide,by decide⟩ : ℚ) (⟨258071,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3621_0_0v (by simp) n3621_0_0t5
private theorem n3621_0_0j6 : SpanFeatureComponent (atomOwner ⟨3621,by decide⟩) 126 (⟨445940461,707788800,by decide,by decide⟩ : ℚ) (⟨258071,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3621_0_0v (fun _ => activeSpan126) n3621_0_0t6
private theorem n3621_0_0j7 : SpanFeatureComponent (atomOwner ⟨3621,by decide⟩) 126 (⟨445940461,707788800,by decide,by decide⟩ : ℚ) (⟨258071,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3621_0_0v (by simp) n3621_0_0t7
private theorem n3621_0_0j8 : SpanFeatureComponent (atomOwner ⟨3621,by decide⟩) 126 (⟨445940461,707788800,by decide,by decide⟩ : ℚ) (⟨258071,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3621_0_0v (by simp) n3621_0_0t8
private theorem n3621_0_0j9 : SpanFeatureComponent (atomOwner ⟨3621,by decide⟩) 126 (⟨445940461,707788800,by decide,by decide⟩ : ℚ) (⟨258071,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3621_0_0v (by simp) n3621_0_0t9
private theorem n3621_0_0j4 : SpanFeatureComponent (atomOwner ⟨3621,by decide⟩) 126 (⟨445940461,707788800,by decide,by decide⟩ : ℚ) (⟨258071,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3621_valid endpointValue3622_valid endpointPass3621_4
private theorem n3621_0_0j10 : SpanFeatureComponent (atomOwner ⟨3621,by decide⟩) 126 (⟨445940461,707788800,by decide,by decide⟩ : ℚ) (⟨258071,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3621_valid endpointValue3622_valid endpointPass3621_10
theorem atomReplay3621 : Numerics.SpanFeatureBounds (atomOwner ⟨3621,by decide⟩) (atomSpan ⟨3621,by decide⟩) (atomLeft ⟨3621,by decide⟩) (atomRight ⟨3621,by decide⟩) := by
  have hs : atomSpan ⟨3621,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3621,by decide⟩ = (⟨445940461,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3621,by decide⟩ = (⟨258071,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3621_0_0j0
  · exact n3621_0_0j1
  · exact n3621_0_0j2
  · exact n3621_0_0j3
  · exact n3621_0_0j4
  · exact n3621_0_0j5
  · exact n3621_0_0j6
  · exact n3621_0_0j7
  · exact n3621_0_0j8
  · exact n3621_0_0j9
  · exact n3621_0_0j10
private theorem n3622_0_0j0 : SpanFeatureComponent (atomOwner ⟨3622,by decide⟩) 126 (⟨258071,409600,by decide,by decide⟩ : ℚ) (⟨445953419,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3622_0_0v (by simp) n3622_0_0t0
private theorem n3622_0_0j1 : SpanFeatureComponent (atomOwner ⟨3622,by decide⟩) 126 (⟨258071,409600,by decide,by decide⟩ : ℚ) (⟨445953419,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3622_0_0v (by simp) n3622_0_0t1
private theorem n3622_0_0j2 : SpanFeatureComponent (atomOwner ⟨3622,by decide⟩) 126 (⟨258071,409600,by decide,by decide⟩ : ℚ) (⟨445953419,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3622_0_0v (by simp) n3622_0_0t2
private theorem n3622_0_0j3 : SpanFeatureComponent (atomOwner ⟨3622,by decide⟩) 126 (⟨258071,409600,by decide,by decide⟩ : ℚ) (⟨445953419,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3622_0_0v (by simp) n3622_0_0t3
private theorem n3622_0_0j5 : SpanFeatureComponent (atomOwner ⟨3622,by decide⟩) 126 (⟨258071,409600,by decide,by decide⟩ : ℚ) (⟨445953419,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3622_0_0v (by simp) n3622_0_0t5
private theorem n3622_0_0j6 : SpanFeatureComponent (atomOwner ⟨3622,by decide⟩) 126 (⟨258071,409600,by decide,by decide⟩ : ℚ) (⟨445953419,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3622_0_0v (fun _ => activeSpan126) n3622_0_0t6
private theorem n3622_0_0j7 : SpanFeatureComponent (atomOwner ⟨3622,by decide⟩) 126 (⟨258071,409600,by decide,by decide⟩ : ℚ) (⟨445953419,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3622_0_0v (by simp) n3622_0_0t7
private theorem n3622_0_0j8 : SpanFeatureComponent (atomOwner ⟨3622,by decide⟩) 126 (⟨258071,409600,by decide,by decide⟩ : ℚ) (⟨445953419,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3622_0_0v (by simp) n3622_0_0t8
private theorem n3622_0_0j9 : SpanFeatureComponent (atomOwner ⟨3622,by decide⟩) 126 (⟨258071,409600,by decide,by decide⟩ : ℚ) (⟨445953419,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3622_0_0v (by simp) n3622_0_0t9
private theorem n3622_0_0j4 : SpanFeatureComponent (atomOwner ⟨3622,by decide⟩) 126 (⟨258071,409600,by decide,by decide⟩ : ℚ) (⟨445953419,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3622_valid endpointValue3623_valid endpointPass3622_4
private theorem n3622_0_0j10 : SpanFeatureComponent (atomOwner ⟨3622,by decide⟩) 126 (⟨258071,409600,by decide,by decide⟩ : ℚ) (⟨445953419,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3622_valid endpointValue3623_valid endpointPass3622_10
theorem atomReplay3622 : Numerics.SpanFeatureBounds (atomOwner ⟨3622,by decide⟩) (atomSpan ⟨3622,by decide⟩) (atomLeft ⟨3622,by decide⟩) (atomRight ⟨3622,by decide⟩) := by
  have hs : atomSpan ⟨3622,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3622,by decide⟩ = (⟨258071,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3622,by decide⟩ = (⟨445953419,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3622_0_0j0
  · exact n3622_0_0j1
  · exact n3622_0_0j2
  · exact n3622_0_0j3
  · exact n3622_0_0j4
  · exact n3622_0_0j5
  · exact n3622_0_0j6
  · exact n3622_0_0j7
  · exact n3622_0_0j8
  · exact n3622_0_0j9
  · exact n3622_0_0j10
private theorem n3623_0_0j0 : SpanFeatureComponent (atomOwner ⟨3623,by decide⟩) 126 (⟨445953419,707788800,by decide,by decide⟩ : ℚ) (⟨55745081,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3623_0_0v (by simp) n3623_0_0t0
private theorem n3623_0_0j1 : SpanFeatureComponent (atomOwner ⟨3623,by decide⟩) 126 (⟨445953419,707788800,by decide,by decide⟩ : ℚ) (⟨55745081,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3623_0_0v (by simp) n3623_0_0t1
private theorem n3623_0_0j2 : SpanFeatureComponent (atomOwner ⟨3623,by decide⟩) 126 (⟨445953419,707788800,by decide,by decide⟩ : ℚ) (⟨55745081,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3623_0_0v (by simp) n3623_0_0t2
private theorem n3623_0_0j3 : SpanFeatureComponent (atomOwner ⟨3623,by decide⟩) 126 (⟨445953419,707788800,by decide,by decide⟩ : ℚ) (⟨55745081,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3623_0_0v (by simp) n3623_0_0t3
private theorem n3623_0_0j5 : SpanFeatureComponent (atomOwner ⟨3623,by decide⟩) 126 (⟨445953419,707788800,by decide,by decide⟩ : ℚ) (⟨55745081,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3623_0_0v (by simp) n3623_0_0t5
private theorem n3623_0_0j6 : SpanFeatureComponent (atomOwner ⟨3623,by decide⟩) 126 (⟨445953419,707788800,by decide,by decide⟩ : ℚ) (⟨55745081,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3623_0_0v (fun _ => activeSpan126) n3623_0_0t6
private theorem n3623_0_0j7 : SpanFeatureComponent (atomOwner ⟨3623,by decide⟩) 126 (⟨445953419,707788800,by decide,by decide⟩ : ℚ) (⟨55745081,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3623_0_0v (by simp) n3623_0_0t7
private theorem n3623_0_0j8 : SpanFeatureComponent (atomOwner ⟨3623,by decide⟩) 126 (⟨445953419,707788800,by decide,by decide⟩ : ℚ) (⟨55745081,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3623_0_0v (by simp) n3623_0_0t8
private theorem n3623_0_0j9 : SpanFeatureComponent (atomOwner ⟨3623,by decide⟩) 126 (⟨445953419,707788800,by decide,by decide⟩ : ℚ) (⟨55745081,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3623_0_0v (by simp) n3623_0_0t9
private theorem n3623_0_0j4 : SpanFeatureComponent (atomOwner ⟨3623,by decide⟩) 126 (⟨445953419,707788800,by decide,by decide⟩ : ℚ) (⟨55745081,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3623_valid endpointValue3624_valid endpointPass3623_4
private theorem n3623_0_0j10 : SpanFeatureComponent (atomOwner ⟨3623,by decide⟩) 126 (⟨445953419,707788800,by decide,by decide⟩ : ℚ) (⟨55745081,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3623_valid endpointValue3624_valid endpointPass3623_10
theorem atomReplay3623 : Numerics.SpanFeatureBounds (atomOwner ⟨3623,by decide⟩) (atomSpan ⟨3623,by decide⟩) (atomLeft ⟨3623,by decide⟩) (atomRight ⟨3623,by decide⟩) := by
  have hs : atomSpan ⟨3623,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3623,by decide⟩ = (⟨445953419,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3623,by decide⟩ = (⟨55745081,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3623_0_0j0
  · exact n3623_0_0j1
  · exact n3623_0_0j2
  · exact n3623_0_0j3
  · exact n3623_0_0j4
  · exact n3623_0_0j5
  · exact n3623_0_0j6
  · exact n3623_0_0j7
  · exact n3623_0_0j8
  · exact n3623_0_0j9
  · exact n3623_0_0j10
private theorem n3624_0_0j0 : SpanFeatureComponent (atomOwner ⟨3624,by decide⟩) 126 (⟨55745081,88473600,by decide,by decide⟩ : ℚ) (⟨16517347,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3624_0_0v (by simp) n3624_0_0t0
private theorem n3624_0_0j1 : SpanFeatureComponent (atomOwner ⟨3624,by decide⟩) 126 (⟨55745081,88473600,by decide,by decide⟩ : ℚ) (⟨16517347,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3624_0_0v (by simp) n3624_0_0t1
private theorem n3624_0_0j2 : SpanFeatureComponent (atomOwner ⟨3624,by decide⟩) 126 (⟨55745081,88473600,by decide,by decide⟩ : ℚ) (⟨16517347,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3624_0_0v (by simp) n3624_0_0t2
private theorem n3624_0_0j3 : SpanFeatureComponent (atomOwner ⟨3624,by decide⟩) 126 (⟨55745081,88473600,by decide,by decide⟩ : ℚ) (⟨16517347,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3624_0_0v (by simp) n3624_0_0t3
private theorem n3624_0_0j5 : SpanFeatureComponent (atomOwner ⟨3624,by decide⟩) 126 (⟨55745081,88473600,by decide,by decide⟩ : ℚ) (⟨16517347,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3624_0_0v (by simp) n3624_0_0t5
private theorem n3624_0_0j6 : SpanFeatureComponent (atomOwner ⟨3624,by decide⟩) 126 (⟨55745081,88473600,by decide,by decide⟩ : ℚ) (⟨16517347,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3624_0_0v (fun _ => activeSpan126) n3624_0_0t6
private theorem n3624_0_0j7 : SpanFeatureComponent (atomOwner ⟨3624,by decide⟩) 126 (⟨55745081,88473600,by decide,by decide⟩ : ℚ) (⟨16517347,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3624_0_0v (by simp) n3624_0_0t7
private theorem n3624_0_0j8 : SpanFeatureComponent (atomOwner ⟨3624,by decide⟩) 126 (⟨55745081,88473600,by decide,by decide⟩ : ℚ) (⟨16517347,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3624_0_0v (by simp) n3624_0_0t8
private theorem n3624_0_0j9 : SpanFeatureComponent (atomOwner ⟨3624,by decide⟩) 126 (⟨55745081,88473600,by decide,by decide⟩ : ℚ) (⟨16517347,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3624_0_0v (by simp) n3624_0_0t9
private theorem n3624_0_0j4 : SpanFeatureComponent (atomOwner ⟨3624,by decide⟩) 126 (⟨55745081,88473600,by decide,by decide⟩ : ℚ) (⟨16517347,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3624_valid endpointValue3625_valid endpointPass3624_4
private theorem n3624_0_0j10 : SpanFeatureComponent (atomOwner ⟨3624,by decide⟩) 126 (⟨55745081,88473600,by decide,by decide⟩ : ℚ) (⟨16517347,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3624_valid endpointValue3625_valid endpointPass3624_10
theorem atomReplay3624 : Numerics.SpanFeatureBounds (atomOwner ⟨3624,by decide⟩) (atomSpan ⟨3624,by decide⟩) (atomLeft ⟨3624,by decide⟩) (atomRight ⟨3624,by decide⟩) := by
  have hs : atomSpan ⟨3624,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3624,by decide⟩ = (⟨55745081,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3624,by decide⟩ = (⟨16517347,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3624_0_0j0
  · exact n3624_0_0j1
  · exact n3624_0_0j2
  · exact n3624_0_0j3
  · exact n3624_0_0j4
  · exact n3624_0_0j5
  · exact n3624_0_0j6
  · exact n3624_0_0j7
  · exact n3624_0_0j8
  · exact n3624_0_0j9
  · exact n3624_0_0j10
private theorem n3625_0_0j0 : SpanFeatureComponent (atomOwner ⟨3625,by decide⟩) 126 (⟨16517347,26214400,by decide,by decide⟩ : ℚ) (⟨108881,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3625_0_0v (by simp) n3625_0_0t0
private theorem n3625_0_0j1 : SpanFeatureComponent (atomOwner ⟨3625,by decide⟩) 126 (⟨16517347,26214400,by decide,by decide⟩ : ℚ) (⟨108881,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3625_0_0v (by simp) n3625_0_0t1
private theorem n3625_0_0j2 : SpanFeatureComponent (atomOwner ⟨3625,by decide⟩) 126 (⟨16517347,26214400,by decide,by decide⟩ : ℚ) (⟨108881,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3625_0_0v (by simp) n3625_0_0t2
private theorem n3625_0_0j3 : SpanFeatureComponent (atomOwner ⟨3625,by decide⟩) 126 (⟨16517347,26214400,by decide,by decide⟩ : ℚ) (⟨108881,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3625_0_0v (by simp) n3625_0_0t3
private theorem n3625_0_0j5 : SpanFeatureComponent (atomOwner ⟨3625,by decide⟩) 126 (⟨16517347,26214400,by decide,by decide⟩ : ℚ) (⟨108881,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3625_0_0v (by simp) n3625_0_0t5
private theorem n3625_0_0j6 : SpanFeatureComponent (atomOwner ⟨3625,by decide⟩) 126 (⟨16517347,26214400,by decide,by decide⟩ : ℚ) (⟨108881,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3625_0_0v (fun _ => activeSpan126) n3625_0_0t6
private theorem n3625_0_0j7 : SpanFeatureComponent (atomOwner ⟨3625,by decide⟩) 126 (⟨16517347,26214400,by decide,by decide⟩ : ℚ) (⟨108881,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3625_0_0v (by simp) n3625_0_0t7
private theorem n3625_0_0j8 : SpanFeatureComponent (atomOwner ⟨3625,by decide⟩) 126 (⟨16517347,26214400,by decide,by decide⟩ : ℚ) (⟨108881,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3625_0_0v (by simp) n3625_0_0t8
private theorem n3625_0_0j9 : SpanFeatureComponent (atomOwner ⟨3625,by decide⟩) 126 (⟨16517347,26214400,by decide,by decide⟩ : ℚ) (⟨108881,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3625_0_0v (by simp) n3625_0_0t9
private theorem n3625_0_0j4 : SpanFeatureComponent (atomOwner ⟨3625,by decide⟩) 126 (⟨16517347,26214400,by decide,by decide⟩ : ℚ) (⟨108881,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3625_valid endpointValue3626_valid endpointPass3625_4
private theorem n3625_0_0j10 : SpanFeatureComponent (atomOwner ⟨3625,by decide⟩) 126 (⟨16517347,26214400,by decide,by decide⟩ : ℚ) (⟨108881,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3625_valid endpointValue3626_valid endpointPass3625_10
theorem atomReplay3625 : Numerics.SpanFeatureBounds (atomOwner ⟨3625,by decide⟩) (atomSpan ⟨3625,by decide⟩) (atomLeft ⟨3625,by decide⟩) (atomRight ⟨3625,by decide⟩) := by
  have hs : atomSpan ⟨3625,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3625,by decide⟩ = (⟨16517347,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3625,by decide⟩ = (⟨108881,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3625_0_0j0
  · exact n3625_0_0j1
  · exact n3625_0_0j2
  · exact n3625_0_0j3
  · exact n3625_0_0j4
  · exact n3625_0_0j5
  · exact n3625_0_0j6
  · exact n3625_0_0j7
  · exact n3625_0_0j8
  · exact n3625_0_0j9
  · exact n3625_0_0j10
private theorem n3626_0_0j0 : SpanFeatureComponent (atomOwner ⟨3626,by decide⟩) 126 (⟨108881,172800,by decide,by decide⟩ : ℚ) (⟨445985263,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3626_0_0v (by simp) n3626_0_0t0
private theorem n3626_0_0j1 : SpanFeatureComponent (atomOwner ⟨3626,by decide⟩) 126 (⟨108881,172800,by decide,by decide⟩ : ℚ) (⟨445985263,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3626_0_0v (by simp) n3626_0_0t1
private theorem n3626_0_0j2 : SpanFeatureComponent (atomOwner ⟨3626,by decide⟩) 126 (⟨108881,172800,by decide,by decide⟩ : ℚ) (⟨445985263,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3626_0_0v (by simp) n3626_0_0t2
private theorem n3626_0_0j3 : SpanFeatureComponent (atomOwner ⟨3626,by decide⟩) 126 (⟨108881,172800,by decide,by decide⟩ : ℚ) (⟨445985263,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3626_0_0v (by simp) n3626_0_0t3
private theorem n3626_0_0j5 : SpanFeatureComponent (atomOwner ⟨3626,by decide⟩) 126 (⟨108881,172800,by decide,by decide⟩ : ℚ) (⟨445985263,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3626_0_0v (by simp) n3626_0_0t5
private theorem n3626_0_0j6 : SpanFeatureComponent (atomOwner ⟨3626,by decide⟩) 126 (⟨108881,172800,by decide,by decide⟩ : ℚ) (⟨445985263,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3626_0_0v (fun _ => activeSpan126) n3626_0_0t6
private theorem n3626_0_0j7 : SpanFeatureComponent (atomOwner ⟨3626,by decide⟩) 126 (⟨108881,172800,by decide,by decide⟩ : ℚ) (⟨445985263,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3626_0_0v (by simp) n3626_0_0t7
private theorem n3626_0_0j8 : SpanFeatureComponent (atomOwner ⟨3626,by decide⟩) 126 (⟨108881,172800,by decide,by decide⟩ : ℚ) (⟨445985263,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3626_0_0v (by simp) n3626_0_0t8
private theorem n3626_0_0j9 : SpanFeatureComponent (atomOwner ⟨3626,by decide⟩) 126 (⟨108881,172800,by decide,by decide⟩ : ℚ) (⟨445985263,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3626_0_0v (by simp) n3626_0_0t9
private theorem n3626_0_0j4 : SpanFeatureComponent (atomOwner ⟨3626,by decide⟩) 126 (⟨108881,172800,by decide,by decide⟩ : ℚ) (⟨445985263,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3626_valid endpointValue3627_valid endpointPass3626_4
private theorem n3626_0_0j10 : SpanFeatureComponent (atomOwner ⟨3626,by decide⟩) 126 (⟨108881,172800,by decide,by decide⟩ : ℚ) (⟨445985263,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3626_valid endpointValue3627_valid endpointPass3626_10
theorem atomReplay3626 : Numerics.SpanFeatureBounds (atomOwner ⟨3626,by decide⟩) (atomSpan ⟨3626,by decide⟩) (atomLeft ⟨3626,by decide⟩) (atomRight ⟨3626,by decide⟩) := by
  have hs : atomSpan ⟨3626,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3626,by decide⟩ = (⟨108881,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3626,by decide⟩ = (⟨445985263,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3626_0_0j0
  · exact n3626_0_0j1
  · exact n3626_0_0j2
  · exact n3626_0_0j3
  · exact n3626_0_0j4
  · exact n3626_0_0j5
  · exact n3626_0_0j6
  · exact n3626_0_0j7
  · exact n3626_0_0j8
  · exact n3626_0_0j9
  · exact n3626_0_0j10
private theorem n3627_0_0j0 : SpanFeatureComponent (atomOwner ⟨3627,by decide⟩) 126 (⟨445985263,707788800,by decide,by decide⟩ : ℚ) (⟨2064789,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3627_0_0v (by simp) n3627_0_0t0
private theorem n3627_0_0j1 : SpanFeatureComponent (atomOwner ⟨3627,by decide⟩) 126 (⟨445985263,707788800,by decide,by decide⟩ : ℚ) (⟨2064789,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3627_0_0v (by simp) n3627_0_0t1
private theorem n3627_0_0j2 : SpanFeatureComponent (atomOwner ⟨3627,by decide⟩) 126 (⟨445985263,707788800,by decide,by decide⟩ : ℚ) (⟨2064789,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3627_0_0v (by simp) n3627_0_0t2
private theorem n3627_0_0j3 : SpanFeatureComponent (atomOwner ⟨3627,by decide⟩) 126 (⟨445985263,707788800,by decide,by decide⟩ : ℚ) (⟨2064789,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3627_0_0v (by simp) n3627_0_0t3
private theorem n3627_0_0j5 : SpanFeatureComponent (atomOwner ⟨3627,by decide⟩) 126 (⟨445985263,707788800,by decide,by decide⟩ : ℚ) (⟨2064789,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3627_0_0v (by simp) n3627_0_0t5
private theorem n3627_0_0j6 : SpanFeatureComponent (atomOwner ⟨3627,by decide⟩) 126 (⟨445985263,707788800,by decide,by decide⟩ : ℚ) (⟨2064789,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3627_0_0v (fun _ => activeSpan126) n3627_0_0t6
private theorem n3627_0_0j7 : SpanFeatureComponent (atomOwner ⟨3627,by decide⟩) 126 (⟨445985263,707788800,by decide,by decide⟩ : ℚ) (⟨2064789,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3627_0_0v (by simp) n3627_0_0t7
private theorem n3627_0_0j8 : SpanFeatureComponent (atomOwner ⟨3627,by decide⟩) 126 (⟨445985263,707788800,by decide,by decide⟩ : ℚ) (⟨2064789,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3627_0_0v (by simp) n3627_0_0t8
private theorem n3627_0_0j9 : SpanFeatureComponent (atomOwner ⟨3627,by decide⟩) 126 (⟨445985263,707788800,by decide,by decide⟩ : ℚ) (⟨2064789,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3627_0_0v (by simp) n3627_0_0t9
private theorem n3627_0_0j4 : SpanFeatureComponent (atomOwner ⟨3627,by decide⟩) 126 (⟨445985263,707788800,by decide,by decide⟩ : ℚ) (⟨2064789,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3627_valid endpointValue3628_valid endpointPass3627_4
private theorem n3627_0_0j10 : SpanFeatureComponent (atomOwner ⟨3627,by decide⟩) 126 (⟨445985263,707788800,by decide,by decide⟩ : ℚ) (⟨2064789,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3627_valid endpointValue3628_valid endpointPass3627_10
theorem atomReplay3627 : Numerics.SpanFeatureBounds (atomOwner ⟨3627,by decide⟩) (atomSpan ⟨3627,by decide⟩) (atomLeft ⟨3627,by decide⟩) (atomRight ⟨3627,by decide⟩) := by
  have hs : atomSpan ⟨3627,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3627,by decide⟩ = (⟨445985263,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3627,by decide⟩ = (⟨2064789,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3627_0_0j0
  · exact n3627_0_0j1
  · exact n3627_0_0j2
  · exact n3627_0_0j3
  · exact n3627_0_0j4
  · exact n3627_0_0j5
  · exact n3627_0_0j6
  · exact n3627_0_0j7
  · exact n3627_0_0j8
  · exact n3627_0_0j9
  · exact n3627_0_0j10
private theorem n3628_0_0j0 : SpanFeatureComponent (atomOwner ⟨3628,by decide⟩) 126 (⟨2064789,3276800,by decide,by decide⟩ : ℚ) (⟨446004053,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3628_0_0v (by simp) n3628_0_0t0
private theorem n3628_0_0j1 : SpanFeatureComponent (atomOwner ⟨3628,by decide⟩) 126 (⟨2064789,3276800,by decide,by decide⟩ : ℚ) (⟨446004053,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3628_0_0v (by simp) n3628_0_0t1
private theorem n3628_0_0j2 : SpanFeatureComponent (atomOwner ⟨3628,by decide⟩) 126 (⟨2064789,3276800,by decide,by decide⟩ : ℚ) (⟨446004053,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3628_0_0v (by simp) n3628_0_0t2
private theorem n3628_0_0j3 : SpanFeatureComponent (atomOwner ⟨3628,by decide⟩) 126 (⟨2064789,3276800,by decide,by decide⟩ : ℚ) (⟨446004053,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3628_0_0v (by simp) n3628_0_0t3
private theorem n3628_0_0j5 : SpanFeatureComponent (atomOwner ⟨3628,by decide⟩) 126 (⟨2064789,3276800,by decide,by decide⟩ : ℚ) (⟨446004053,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3628_0_0v (by simp) n3628_0_0t5
private theorem n3628_0_0j6 : SpanFeatureComponent (atomOwner ⟨3628,by decide⟩) 126 (⟨2064789,3276800,by decide,by decide⟩ : ℚ) (⟨446004053,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3628_0_0v (fun _ => activeSpan126) n3628_0_0t6
private theorem n3628_0_0j7 : SpanFeatureComponent (atomOwner ⟨3628,by decide⟩) 126 (⟨2064789,3276800,by decide,by decide⟩ : ℚ) (⟨446004053,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3628_0_0v (by simp) n3628_0_0t7
private theorem n3628_0_0j8 : SpanFeatureComponent (atomOwner ⟨3628,by decide⟩) 126 (⟨2064789,3276800,by decide,by decide⟩ : ℚ) (⟨446004053,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3628_0_0v (by simp) n3628_0_0t8
private theorem n3628_0_0j9 : SpanFeatureComponent (atomOwner ⟨3628,by decide⟩) 126 (⟨2064789,3276800,by decide,by decide⟩ : ℚ) (⟨446004053,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3628_0_0v (by simp) n3628_0_0t9
private theorem n3628_0_0j4 : SpanFeatureComponent (atomOwner ⟨3628,by decide⟩) 126 (⟨2064789,3276800,by decide,by decide⟩ : ℚ) (⟨446004053,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3628_valid endpointValue3629_valid endpointPass3628_4
private theorem n3628_0_0j10 : SpanFeatureComponent (atomOwner ⟨3628,by decide⟩) 126 (⟨2064789,3276800,by decide,by decide⟩ : ℚ) (⟨446004053,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3628_valid endpointValue3629_valid endpointPass3628_10
theorem atomReplay3628 : Numerics.SpanFeatureBounds (atomOwner ⟨3628,by decide⟩) (atomSpan ⟨3628,by decide⟩) (atomLeft ⟨3628,by decide⟩) (atomRight ⟨3628,by decide⟩) := by
  have hs : atomSpan ⟨3628,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3628,by decide⟩ = (⟨2064789,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3628,by decide⟩ = (⟨446004053,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3628_0_0j0
  · exact n3628_0_0j1
  · exact n3628_0_0j2
  · exact n3628_0_0j3
  · exact n3628_0_0j4
  · exact n3628_0_0j5
  · exact n3628_0_0j6
  · exact n3628_0_0j7
  · exact n3628_0_0j8
  · exact n3628_0_0j9
  · exact n3628_0_0j10
private theorem n3629_0_0j0 : SpanFeatureComponent (atomOwner ⟨3629,by decide⟩) 126 (⟨446004053,707788800,by decide,by decide⟩ : ℚ) (⟨132150827,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3629_0_0v (by simp) n3629_0_0t0
private theorem n3629_0_0j1 : SpanFeatureComponent (atomOwner ⟨3629,by decide⟩) 126 (⟨446004053,707788800,by decide,by decide⟩ : ℚ) (⟨132150827,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3629_0_0v (by simp) n3629_0_0t1
private theorem n3629_0_0j2 : SpanFeatureComponent (atomOwner ⟨3629,by decide⟩) 126 (⟨446004053,707788800,by decide,by decide⟩ : ℚ) (⟨132150827,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3629_0_0v (by simp) n3629_0_0t2
private theorem n3629_0_0j3 : SpanFeatureComponent (atomOwner ⟨3629,by decide⟩) 126 (⟨446004053,707788800,by decide,by decide⟩ : ℚ) (⟨132150827,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3629_0_0v (by simp) n3629_0_0t3
private theorem n3629_0_0j5 : SpanFeatureComponent (atomOwner ⟨3629,by decide⟩) 126 (⟨446004053,707788800,by decide,by decide⟩ : ℚ) (⟨132150827,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3629_0_0v (by simp) n3629_0_0t5
private theorem n3629_0_0j6 : SpanFeatureComponent (atomOwner ⟨3629,by decide⟩) 126 (⟨446004053,707788800,by decide,by decide⟩ : ℚ) (⟨132150827,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3629_0_0v (fun _ => activeSpan126) n3629_0_0t6
private theorem n3629_0_0j7 : SpanFeatureComponent (atomOwner ⟨3629,by decide⟩) 126 (⟨446004053,707788800,by decide,by decide⟩ : ℚ) (⟨132150827,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3629_0_0v (by simp) n3629_0_0t7
private theorem n3629_0_0j8 : SpanFeatureComponent (atomOwner ⟨3629,by decide⟩) 126 (⟨446004053,707788800,by decide,by decide⟩ : ℚ) (⟨132150827,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3629_0_0v (by simp) n3629_0_0t8
private theorem n3629_0_0j9 : SpanFeatureComponent (atomOwner ⟨3629,by decide⟩) 126 (⟨446004053,707788800,by decide,by decide⟩ : ℚ) (⟨132150827,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3629_0_0v (by simp) n3629_0_0t9
private theorem n3629_0_0j4 : SpanFeatureComponent (atomOwner ⟨3629,by decide⟩) 126 (⟨446004053,707788800,by decide,by decide⟩ : ℚ) (⟨132150827,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3629_valid endpointValue3630_valid endpointPass3629_4
private theorem n3629_0_0j10 : SpanFeatureComponent (atomOwner ⟨3629,by decide⟩) 126 (⟨446004053,707788800,by decide,by decide⟩ : ℚ) (⟨132150827,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3629_valid endpointValue3630_valid endpointPass3629_10
theorem atomReplay3629 : Numerics.SpanFeatureBounds (atomOwner ⟨3629,by decide⟩) (atomSpan ⟨3629,by decide⟩) (atomLeft ⟨3629,by decide⟩) (atomRight ⟨3629,by decide⟩) := by
  have hs : atomSpan ⟨3629,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3629,by decide⟩ = (⟨446004053,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3629,by decide⟩ = (⟨132150827,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3629_0_0j0
  · exact n3629_0_0j1
  · exact n3629_0_0j2
  · exact n3629_0_0j3
  · exact n3629_0_0j4
  · exact n3629_0_0j5
  · exact n3629_0_0j6
  · exact n3629_0_0j7
  · exact n3629_0_0j8
  · exact n3629_0_0j9
  · exact n3629_0_0j10
private theorem n3630_0_0j0 : SpanFeatureComponent (atomOwner ⟨3630,by decide⟩) 126 (⟨132150827,209715200,by decide,by decide⟩ : ℚ) (⟨6968971,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3630_0_0v (by simp) n3630_0_0t0
private theorem n3630_0_0j1 : SpanFeatureComponent (atomOwner ⟨3630,by decide⟩) 126 (⟨132150827,209715200,by decide,by decide⟩ : ℚ) (⟨6968971,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3630_0_0v (by simp) n3630_0_0t1
private theorem n3630_0_0j2 : SpanFeatureComponent (atomOwner ⟨3630,by decide⟩) 126 (⟨132150827,209715200,by decide,by decide⟩ : ℚ) (⟨6968971,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3630_0_0v (by simp) n3630_0_0t2
private theorem n3630_0_0j3 : SpanFeatureComponent (atomOwner ⟨3630,by decide⟩) 126 (⟨132150827,209715200,by decide,by decide⟩ : ℚ) (⟨6968971,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3630_0_0v (by simp) n3630_0_0t3
private theorem n3630_0_0j5 : SpanFeatureComponent (atomOwner ⟨3630,by decide⟩) 126 (⟨132150827,209715200,by decide,by decide⟩ : ℚ) (⟨6968971,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3630_0_0v (by simp) n3630_0_0t5
private theorem n3630_0_0j6 : SpanFeatureComponent (atomOwner ⟨3630,by decide⟩) 126 (⟨132150827,209715200,by decide,by decide⟩ : ℚ) (⟨6968971,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3630_0_0v (fun _ => activeSpan126) n3630_0_0t6
private theorem n3630_0_0j7 : SpanFeatureComponent (atomOwner ⟨3630,by decide⟩) 126 (⟨132150827,209715200,by decide,by decide⟩ : ℚ) (⟨6968971,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3630_0_0v (by simp) n3630_0_0t7
private theorem n3630_0_0j8 : SpanFeatureComponent (atomOwner ⟨3630,by decide⟩) 126 (⟨132150827,209715200,by decide,by decide⟩ : ℚ) (⟨6968971,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3630_0_0v (by simp) n3630_0_0t8
private theorem n3630_0_0j9 : SpanFeatureComponent (atomOwner ⟨3630,by decide⟩) 126 (⟨132150827,209715200,by decide,by decide⟩ : ℚ) (⟨6968971,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3630_0_0v (by simp) n3630_0_0t9
private theorem n3630_0_0j4 : SpanFeatureComponent (atomOwner ⟨3630,by decide⟩) 126 (⟨132150827,209715200,by decide,by decide⟩ : ℚ) (⟨6968971,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3630_valid endpointValue3631_valid endpointPass3630_4
private theorem n3630_0_0j10 : SpanFeatureComponent (atomOwner ⟨3630,by decide⟩) 126 (⟨132150827,209715200,by decide,by decide⟩ : ℚ) (⟨6968971,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3630_valid endpointValue3631_valid endpointPass3630_10
theorem atomReplay3630 : Numerics.SpanFeatureBounds (atomOwner ⟨3630,by decide⟩) (atomSpan ⟨3630,by decide⟩) (atomLeft ⟨3630,by decide⟩) (atomRight ⟨3630,by decide⟩) := by
  have hs : atomSpan ⟨3630,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3630,by decide⟩ = (⟨132150827,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3630,by decide⟩ = (⟨6968971,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3630_0_0j0
  · exact n3630_0_0j1
  · exact n3630_0_0j2
  · exact n3630_0_0j3
  · exact n3630_0_0j4
  · exact n3630_0_0j5
  · exact n3630_0_0j6
  · exact n3630_0_0j7
  · exact n3630_0_0j8
  · exact n3630_0_0j9
  · exact n3630_0_0j10
private theorem n3631_0_0j0 : SpanFeatureComponent (atomOwner ⟨3631,by decide⟩) 126 (⟨6968971,11059200,by decide,by decide⟩ : ℚ) (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3631_0_0v (by simp) n3631_0_0t0
private theorem n3631_0_0j1 : SpanFeatureComponent (atomOwner ⟨3631,by decide⟩) 126 (⟨6968971,11059200,by decide,by decide⟩ : ℚ) (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3631_0_0v (by simp) n3631_0_0t1
private theorem n3631_0_0j2 : SpanFeatureComponent (atomOwner ⟨3631,by decide⟩) 126 (⟨6968971,11059200,by decide,by decide⟩ : ℚ) (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3631_0_0v (by simp) n3631_0_0t2
private theorem n3631_0_0j3 : SpanFeatureComponent (atomOwner ⟨3631,by decide⟩) 126 (⟨6968971,11059200,by decide,by decide⟩ : ℚ) (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3631_0_0v (by simp) n3631_0_0t3
private theorem n3631_0_0j5 : SpanFeatureComponent (atomOwner ⟨3631,by decide⟩) 126 (⟨6968971,11059200,by decide,by decide⟩ : ℚ) (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3631_0_0v (by simp) n3631_0_0t5
private theorem n3631_0_0j6 : SpanFeatureComponent (atomOwner ⟨3631,by decide⟩) 126 (⟨6968971,11059200,by decide,by decide⟩ : ℚ) (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3631_0_0v (fun _ => activeSpan126) n3631_0_0t6
private theorem n3631_0_0j7 : SpanFeatureComponent (atomOwner ⟨3631,by decide⟩) 126 (⟨6968971,11059200,by decide,by decide⟩ : ℚ) (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3631_0_0v (by simp) n3631_0_0t7
private theorem n3631_0_0j8 : SpanFeatureComponent (atomOwner ⟨3631,by decide⟩) 126 (⟨6968971,11059200,by decide,by decide⟩ : ℚ) (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3631_0_0v (by simp) n3631_0_0t8
private theorem n3631_0_0j9 : SpanFeatureComponent (atomOwner ⟨3631,by decide⟩) 126 (⟨6968971,11059200,by decide,by decide⟩ : ℚ) (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3631_0_0v (by simp) n3631_0_0t9
private theorem n3631_0_0j4 : SpanFeatureComponent (atomOwner ⟨3631,by decide⟩) 126 (⟨6968971,11059200,by decide,by decide⟩ : ℚ) (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3631_valid endpointValue3632_valid endpointPass3631_4
private theorem n3631_0_0j10 : SpanFeatureComponent (atomOwner ⟨3631,by decide⟩) 126 (⟨6968971,11059200,by decide,by decide⟩ : ℚ) (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3631_valid endpointValue3632_valid endpointPass3631_10
theorem atomReplay3631 : Numerics.SpanFeatureBounds (atomOwner ⟨3631,by decide⟩) (atomSpan ⟨3631,by decide⟩) (atomLeft ⟨3631,by decide⟩) (atomRight ⟨3631,by decide⟩) := by
  have hs : atomSpan ⟨3631,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3631,by decide⟩ = (⟨6968971,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3631,by decide⟩ = (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3631_0_0j0
  · exact n3631_0_0j1
  · exact n3631_0_0j2
  · exact n3631_0_0j3
  · exact n3631_0_0j4
  · exact n3631_0_0j5
  · exact n3631_0_0j6
  · exact n3631_0_0j7
  · exact n3631_0_0j8
  · exact n3631_0_0j9
  · exact n3631_0_0j10
private theorem n3632_0_0j0 : SpanFeatureComponent (atomOwner ⟨3632,by decide⟩) 126 (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) (⟨16519433,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3632_0_0v (by simp) n3632_0_0t0
private theorem n3632_0_0j1 : SpanFeatureComponent (atomOwner ⟨3632,by decide⟩) 126 (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) (⟨16519433,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3632_0_0v (by simp) n3632_0_0t1
private theorem n3632_0_0j2 : SpanFeatureComponent (atomOwner ⟨3632,by decide⟩) 126 (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) (⟨16519433,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3632_0_0v (by simp) n3632_0_0t2
private theorem n3632_0_0j3 : SpanFeatureComponent (atomOwner ⟨3632,by decide⟩) 126 (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) (⟨16519433,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3632_0_0v (by simp) n3632_0_0t3
private theorem n3632_0_0j5 : SpanFeatureComponent (atomOwner ⟨3632,by decide⟩) 126 (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) (⟨16519433,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3632_0_0v (by simp) n3632_0_0t5
private theorem n3632_0_0j6 : SpanFeatureComponent (atomOwner ⟨3632,by decide⟩) 126 (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) (⟨16519433,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3632_0_0v (fun _ => activeSpan126) n3632_0_0t6
private theorem n3632_0_0j7 : SpanFeatureComponent (atomOwner ⟨3632,by decide⟩) 126 (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) (⟨16519433,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3632_0_0v (by simp) n3632_0_0t7
private theorem n3632_0_0j8 : SpanFeatureComponent (atomOwner ⟨3632,by decide⟩) 126 (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) (⟨16519433,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3632_0_0v (by simp) n3632_0_0t8
private theorem n3632_0_0j9 : SpanFeatureComponent (atomOwner ⟨3632,by decide⟩) 126 (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) (⟨16519433,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3632_0_0v (by simp) n3632_0_0t9
private theorem n3632_0_0j4 : SpanFeatureComponent (atomOwner ⟨3632,by decide⟩) 126 (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) (⟨16519433,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3632_valid endpointValue3633_valid endpointPass3632_4
private theorem n3632_0_0j10 : SpanFeatureComponent (atomOwner ⟨3632,by decide⟩) 126 (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) (⟨16519433,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3632_valid endpointValue3633_valid endpointPass3632_10
theorem atomReplay3632 : Numerics.SpanFeatureBounds (atomOwner ⟨3632,by decide⟩) (atomSpan ⟨3632,by decide⟩) (atomLeft ⟨3632,by decide⟩) (atomRight ⟨3632,by decide⟩) := by
  have hs : atomSpan ⟨3632,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3632,by decide⟩ = (⟨3568154887,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3632,by decide⟩ = (⟨16519433,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3632_0_0j0
  · exact n3632_0_0j1
  · exact n3632_0_0j2
  · exact n3632_0_0j3
  · exact n3632_0_0j4
  · exact n3632_0_0j5
  · exact n3632_0_0j6
  · exact n3632_0_0j7
  · exact n3632_0_0j8
  · exact n3632_0_0j9
  · exact n3632_0_0j10
private theorem n3633_0_0j0 : SpanFeatureComponent (atomOwner ⟨3633,by decide⟩) 126 (⟨16519433,26214400,by decide,by decide⟩ : ℚ) (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3633_0_0v (by simp) n3633_0_0t0
private theorem n3633_0_0j1 : SpanFeatureComponent (atomOwner ⟨3633,by decide⟩) 126 (⟨16519433,26214400,by decide,by decide⟩ : ℚ) (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3633_0_0v (by simp) n3633_0_0t1
private theorem n3633_0_0j2 : SpanFeatureComponent (atomOwner ⟨3633,by decide⟩) 126 (⟨16519433,26214400,by decide,by decide⟩ : ℚ) (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3633_0_0v (by simp) n3633_0_0t2
private theorem n3633_0_0j3 : SpanFeatureComponent (atomOwner ⟨3633,by decide⟩) 126 (⟨16519433,26214400,by decide,by decide⟩ : ℚ) (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3633_0_0v (by simp) n3633_0_0t3
private theorem n3633_0_0j5 : SpanFeatureComponent (atomOwner ⟨3633,by decide⟩) 126 (⟨16519433,26214400,by decide,by decide⟩ : ℚ) (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3633_0_0v (by simp) n3633_0_0t5
private theorem n3633_0_0j6 : SpanFeatureComponent (atomOwner ⟨3633,by decide⟩) 126 (⟨16519433,26214400,by decide,by decide⟩ : ℚ) (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3633_0_0v (fun _ => activeSpan126) n3633_0_0t6
private theorem n3633_0_0j7 : SpanFeatureComponent (atomOwner ⟨3633,by decide⟩) 126 (⟨16519433,26214400,by decide,by decide⟩ : ℚ) (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3633_0_0v (by simp) n3633_0_0t7
private theorem n3633_0_0j8 : SpanFeatureComponent (atomOwner ⟨3633,by decide⟩) 126 (⟨16519433,26214400,by decide,by decide⟩ : ℚ) (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3633_0_0v (by simp) n3633_0_0t8
private theorem n3633_0_0j9 : SpanFeatureComponent (atomOwner ⟨3633,by decide⟩) 126 (⟨16519433,26214400,by decide,by decide⟩ : ℚ) (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3633_0_0v (by simp) n3633_0_0t9
private theorem n3633_0_0j4 : SpanFeatureComponent (atomOwner ⟨3633,by decide⟩) 126 (⟨16519433,26214400,by decide,by decide⟩ : ℚ) (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3633_valid endpointValue3634_valid endpointPass3633_4
private theorem n3633_0_0j10 : SpanFeatureComponent (atomOwner ⟨3633,by decide⟩) 126 (⟨16519433,26214400,by decide,by decide⟩ : ℚ) (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3633_valid endpointValue3634_valid endpointPass3633_10
theorem atomReplay3633 : Numerics.SpanFeatureBounds (atomOwner ⟨3633,by decide⟩) (atomSpan ⟨3633,by decide⟩) (atomLeft ⟨3633,by decide⟩) (atomRight ⟨3633,by decide⟩) := by
  have hs : atomSpan ⟨3633,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3633,by decide⟩ = (⟨16519433,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3633,by decide⟩ = (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3633_0_0j0
  · exact n3633_0_0j1
  · exact n3633_0_0j2
  · exact n3633_0_0j3
  · exact n3633_0_0j4
  · exact n3633_0_0j5
  · exact n3633_0_0j6
  · exact n3633_0_0j7
  · exact n3633_0_0j8
  · exact n3633_0_0j9
  · exact n3633_0_0j10
private theorem n3634_0_0j0 : SpanFeatureComponent (atomOwner ⟨3634,by decide⟩) 126 (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) (⟨55754461,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3634_0_0v (by simp) n3634_0_0t0
private theorem n3634_0_0j1 : SpanFeatureComponent (atomOwner ⟨3634,by decide⟩) 126 (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) (⟨55754461,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3634_0_0v (by simp) n3634_0_0t1
private theorem n3634_0_0j2 : SpanFeatureComponent (atomOwner ⟨3634,by decide⟩) 126 (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) (⟨55754461,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3634_0_0v (by simp) n3634_0_0t2
private theorem n3634_0_0j3 : SpanFeatureComponent (atomOwner ⟨3634,by decide⟩) 126 (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) (⟨55754461,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3634_0_0v (by simp) n3634_0_0t3
private theorem n3634_0_0j5 : SpanFeatureComponent (atomOwner ⟨3634,by decide⟩) 126 (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) (⟨55754461,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3634_0_0v (by simp) n3634_0_0t5
private theorem n3634_0_0j6 : SpanFeatureComponent (atomOwner ⟨3634,by decide⟩) 126 (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) (⟨55754461,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3634_0_0v (fun _ => activeSpan126) n3634_0_0t6
private theorem n3634_0_0j7 : SpanFeatureComponent (atomOwner ⟨3634,by decide⟩) 126 (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) (⟨55754461,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3634_0_0v (by simp) n3634_0_0t7
private theorem n3634_0_0j8 : SpanFeatureComponent (atomOwner ⟨3634,by decide⟩) 126 (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) (⟨55754461,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3634_0_0v (by simp) n3634_0_0t8
private theorem n3634_0_0j9 : SpanFeatureComponent (atomOwner ⟨3634,by decide⟩) 126 (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) (⟨55754461,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3634_0_0v (by simp) n3634_0_0t9
private theorem n3634_0_0j4 : SpanFeatureComponent (atomOwner ⟨3634,by decide⟩) 126 (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) (⟨55754461,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3634_valid endpointValue3635_valid endpointPass3634_4
private theorem n3634_0_0j10 : SpanFeatureComponent (atomOwner ⟨3634,by decide⟩) 126 (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) (⟨55754461,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3634_valid endpointValue3635_valid endpointPass3634_10
theorem atomReplay3634 : Numerics.SpanFeatureBounds (atomOwner ⟨3634,by decide⟩) (atomSpan ⟨3634,by decide⟩) (atomLeft ⟨3634,by decide⟩) (atomRight ⟨3634,by decide⟩) := by
  have hs : atomSpan ⟨3634,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3634,by decide⟩ = (⟨3568241069,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3634,by decide⟩ = (⟨55754461,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3634_0_0j0
  · exact n3634_0_0j1
  · exact n3634_0_0j2
  · exact n3634_0_0j3
  · exact n3634_0_0j4
  · exact n3634_0_0j5
  · exact n3634_0_0j6
  · exact n3634_0_0j7
  · exact n3634_0_0j8
  · exact n3634_0_0j9
  · exact n3634_0_0j10
private theorem n3635_0_0j0 : SpanFeatureComponent (atomOwner ⟨3635,by decide⟩) 126 (⟨55754461,88473600,by decide,by decide⟩ : ℚ) (⟨132160401,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3635_0_0v (by simp) n3635_0_0t0
private theorem n3635_0_0j1 : SpanFeatureComponent (atomOwner ⟨3635,by decide⟩) 126 (⟨55754461,88473600,by decide,by decide⟩ : ℚ) (⟨132160401,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3635_0_0v (by simp) n3635_0_0t1
private theorem n3635_0_0j2 : SpanFeatureComponent (atomOwner ⟨3635,by decide⟩) 126 (⟨55754461,88473600,by decide,by decide⟩ : ℚ) (⟨132160401,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3635_0_0v (by simp) n3635_0_0t2
private theorem n3635_0_0j3 : SpanFeatureComponent (atomOwner ⟨3635,by decide⟩) 126 (⟨55754461,88473600,by decide,by decide⟩ : ℚ) (⟨132160401,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3635_0_0v (by simp) n3635_0_0t3
private theorem n3635_0_0j5 : SpanFeatureComponent (atomOwner ⟨3635,by decide⟩) 126 (⟨55754461,88473600,by decide,by decide⟩ : ℚ) (⟨132160401,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3635_0_0v (by simp) n3635_0_0t5
private theorem n3635_0_0j6 : SpanFeatureComponent (atomOwner ⟨3635,by decide⟩) 126 (⟨55754461,88473600,by decide,by decide⟩ : ℚ) (⟨132160401,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3635_0_0v (fun _ => activeSpan126) n3635_0_0t6
private theorem n3635_0_0j7 : SpanFeatureComponent (atomOwner ⟨3635,by decide⟩) 126 (⟨55754461,88473600,by decide,by decide⟩ : ℚ) (⟨132160401,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3635_0_0v (by simp) n3635_0_0t7
private theorem n3635_0_0j8 : SpanFeatureComponent (atomOwner ⟨3635,by decide⟩) 126 (⟨55754461,88473600,by decide,by decide⟩ : ℚ) (⟨132160401,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3635_0_0v (by simp) n3635_0_0t8
private theorem n3635_0_0j9 : SpanFeatureComponent (atomOwner ⟨3635,by decide⟩) 126 (⟨55754461,88473600,by decide,by decide⟩ : ℚ) (⟨132160401,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3635_0_0v (by simp) n3635_0_0t9
private theorem n3635_0_0j4 : SpanFeatureComponent (atomOwner ⟨3635,by decide⟩) 126 (⟨55754461,88473600,by decide,by decide⟩ : ℚ) (⟨132160401,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3635_valid endpointValue3636_valid endpointPass3635_4
private theorem n3635_0_0j10 : SpanFeatureComponent (atomOwner ⟨3635,by decide⟩) 126 (⟨55754461,88473600,by decide,by decide⟩ : ℚ) (⟨132160401,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3635_valid endpointValue3636_valid endpointPass3635_10
theorem atomReplay3635 : Numerics.SpanFeatureBounds (atomOwner ⟨3635,by decide⟩) (atomSpan ⟨3635,by decide⟩) (atomLeft ⟨3635,by decide⟩) (atomRight ⟨3635,by decide⟩) := by
  have hs : atomSpan ⟨3635,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3635,by decide⟩ = (⟨55754461,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3635,by decide⟩ = (⟨132160401,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3635_0_0j0
  · exact n3635_0_0j1
  · exact n3635_0_0j2
  · exact n3635_0_0j3
  · exact n3635_0_0j4
  · exact n3635_0_0j5
  · exact n3635_0_0j6
  · exact n3635_0_0j7
  · exact n3635_0_0j8
  · exact n3635_0_0j9
  · exact n3635_0_0j10
private theorem n3636_0_0j0 : SpanFeatureComponent (atomOwner ⟨3636,by decide⟩) 126 (⟨132160401,209715200,by decide,by decide⟩ : ℚ) (⟨446047129,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3636_0_0v (by simp) n3636_0_0t0
private theorem n3636_0_0j1 : SpanFeatureComponent (atomOwner ⟨3636,by decide⟩) 126 (⟨132160401,209715200,by decide,by decide⟩ : ℚ) (⟨446047129,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3636_0_0v (by simp) n3636_0_0t1
private theorem n3636_0_0j2 : SpanFeatureComponent (atomOwner ⟨3636,by decide⟩) 126 (⟨132160401,209715200,by decide,by decide⟩ : ℚ) (⟨446047129,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3636_0_0v (by simp) n3636_0_0t2
private theorem n3636_0_0j3 : SpanFeatureComponent (atomOwner ⟨3636,by decide⟩) 126 (⟨132160401,209715200,by decide,by decide⟩ : ℚ) (⟨446047129,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3636_0_0v (by simp) n3636_0_0t3
private theorem n3636_0_0j5 : SpanFeatureComponent (atomOwner ⟨3636,by decide⟩) 126 (⟨132160401,209715200,by decide,by decide⟩ : ℚ) (⟨446047129,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3636_0_0v (by simp) n3636_0_0t5
private theorem n3636_0_0j6 : SpanFeatureComponent (atomOwner ⟨3636,by decide⟩) 126 (⟨132160401,209715200,by decide,by decide⟩ : ℚ) (⟨446047129,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3636_0_0v (fun _ => activeSpan126) n3636_0_0t6
private theorem n3636_0_0j7 : SpanFeatureComponent (atomOwner ⟨3636,by decide⟩) 126 (⟨132160401,209715200,by decide,by decide⟩ : ℚ) (⟨446047129,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3636_0_0v (by simp) n3636_0_0t7
private theorem n3636_0_0j8 : SpanFeatureComponent (atomOwner ⟨3636,by decide⟩) 126 (⟨132160401,209715200,by decide,by decide⟩ : ℚ) (⟨446047129,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3636_0_0v (by simp) n3636_0_0t8
private theorem n3636_0_0j9 : SpanFeatureComponent (atomOwner ⟨3636,by decide⟩) 126 (⟨132160401,209715200,by decide,by decide⟩ : ℚ) (⟨446047129,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3636_0_0v (by simp) n3636_0_0t9
private theorem n3636_0_0j4 : SpanFeatureComponent (atomOwner ⟨3636,by decide⟩) 126 (⟨132160401,209715200,by decide,by decide⟩ : ℚ) (⟨446047129,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3636_valid endpointValue3637_valid endpointPass3636_4
private theorem n3636_0_0j10 : SpanFeatureComponent (atomOwner ⟨3636,by decide⟩) 126 (⟨132160401,209715200,by decide,by decide⟩ : ℚ) (⟨446047129,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3636_valid endpointValue3637_valid endpointPass3636_10
theorem atomReplay3636 : Numerics.SpanFeatureBounds (atomOwner ⟨3636,by decide⟩) (atomSpan ⟨3636,by decide⟩) (atomLeft ⟨3636,by decide⟩) (atomRight ⟨3636,by decide⟩) := by
  have hs : atomSpan ⟨3636,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3636,by decide⟩ = (⟨132160401,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3636,by decide⟩ = (⟨446047129,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3636_0_0j0
  · exact n3636_0_0j1
  · exact n3636_0_0j2
  · exact n3636_0_0j3
  · exact n3636_0_0j4
  · exact n3636_0_0j5
  · exact n3636_0_0j6
  · exact n3636_0_0j7
  · exact n3636_0_0j8
  · exact n3636_0_0j9
  · exact n3636_0_0j10
private theorem n3637_0_0j0 : SpanFeatureComponent (atomOwner ⟨3637,by decide⟩) 126 (⟨446047129,707788800,by decide,by decide⟩ : ℚ) (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3637_0_0v (by simp) n3637_0_0t0
private theorem n3637_0_0j1 : SpanFeatureComponent (atomOwner ⟨3637,by decide⟩) 126 (⟨446047129,707788800,by decide,by decide⟩ : ℚ) (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3637_0_0v (by simp) n3637_0_0t1
private theorem n3637_0_0j2 : SpanFeatureComponent (atomOwner ⟨3637,by decide⟩) 126 (⟨446047129,707788800,by decide,by decide⟩ : ℚ) (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3637_0_0v (by simp) n3637_0_0t2
private theorem n3637_0_0j3 : SpanFeatureComponent (atomOwner ⟨3637,by decide⟩) 126 (⟨446047129,707788800,by decide,by decide⟩ : ℚ) (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3637_0_0v (by simp) n3637_0_0t3
private theorem n3637_0_0j5 : SpanFeatureComponent (atomOwner ⟨3637,by decide⟩) 126 (⟨446047129,707788800,by decide,by decide⟩ : ℚ) (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3637_0_0v (by simp) n3637_0_0t5
private theorem n3637_0_0j6 : SpanFeatureComponent (atomOwner ⟨3637,by decide⟩) 126 (⟨446047129,707788800,by decide,by decide⟩ : ℚ) (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3637_0_0v (fun _ => activeSpan126) n3637_0_0t6
private theorem n3637_0_0j7 : SpanFeatureComponent (atomOwner ⟨3637,by decide⟩) 126 (⟨446047129,707788800,by decide,by decide⟩ : ℚ) (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3637_0_0v (by simp) n3637_0_0t7
private theorem n3637_0_0j8 : SpanFeatureComponent (atomOwner ⟨3637,by decide⟩) 126 (⟨446047129,707788800,by decide,by decide⟩ : ℚ) (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3637_0_0v (by simp) n3637_0_0t8
private theorem n3637_0_0j9 : SpanFeatureComponent (atomOwner ⟨3637,by decide⟩) 126 (⟨446047129,707788800,by decide,by decide⟩ : ℚ) (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3637_0_0v (by simp) n3637_0_0t9
private theorem n3637_0_0j4 : SpanFeatureComponent (atomOwner ⟨3637,by decide⟩) 126 (⟨446047129,707788800,by decide,by decide⟩ : ℚ) (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3637_valid endpointValue3638_valid endpointPass3637_4
private theorem n3637_0_0j10 : SpanFeatureComponent (atomOwner ⟨3637,by decide⟩) 126 (⟨446047129,707788800,by decide,by decide⟩ : ℚ) (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3637_valid endpointValue3638_valid endpointPass3637_10
theorem atomReplay3637 : Numerics.SpanFeatureBounds (atomOwner ⟨3637,by decide⟩) (atomSpan ⟨3637,by decide⟩) (atomLeft ⟨3637,by decide⟩) (atomRight ⟨3637,by decide⟩) := by
  have hs : atomSpan ⟨3637,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3637,by decide⟩ = (⟨446047129,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3637,by decide⟩ = (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3637_0_0j0
  · exact n3637_0_0j1
  · exact n3637_0_0j2
  · exact n3637_0_0j3
  · exact n3637_0_0j4
  · exact n3637_0_0j5
  · exact n3637_0_0j6
  · exact n3637_0_0j7
  · exact n3637_0_0j8
  · exact n3637_0_0j9
  · exact n3637_0_0j10
private theorem n3638_0_0j0 : SpanFeatureComponent (atomOwner ⟨3638,by decide⟩) 126 (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) (⟨32267,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3638_0_0v (by simp) n3638_0_0t0
private theorem n3638_0_0j1 : SpanFeatureComponent (atomOwner ⟨3638,by decide⟩) 126 (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) (⟨32267,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3638_0_0v (by simp) n3638_0_0t1
private theorem n3638_0_0j2 : SpanFeatureComponent (atomOwner ⟨3638,by decide⟩) 126 (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) (⟨32267,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3638_0_0v (by simp) n3638_0_0t2
private theorem n3638_0_0j3 : SpanFeatureComponent (atomOwner ⟨3638,by decide⟩) 126 (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) (⟨32267,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3638_0_0v (by simp) n3638_0_0t3
private theorem n3638_0_0j5 : SpanFeatureComponent (atomOwner ⟨3638,by decide⟩) 126 (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) (⟨32267,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3638_0_0v (by simp) n3638_0_0t5
private theorem n3638_0_0j6 : SpanFeatureComponent (atomOwner ⟨3638,by decide⟩) 126 (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) (⟨32267,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3638_0_0v (fun _ => activeSpan126) n3638_0_0t6
private theorem n3638_0_0j7 : SpanFeatureComponent (atomOwner ⟨3638,by decide⟩) 126 (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) (⟨32267,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3638_0_0v (by simp) n3638_0_0t7
private theorem n3638_0_0j8 : SpanFeatureComponent (atomOwner ⟨3638,by decide⟩) 126 (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) (⟨32267,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3638_0_0v (by simp) n3638_0_0t8
private theorem n3638_0_0j9 : SpanFeatureComponent (atomOwner ⟨3638,by decide⟩) 126 (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) (⟨32267,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3638_0_0v (by simp) n3638_0_0t9
private theorem n3638_0_0j4 : SpanFeatureComponent (atomOwner ⟨3638,by decide⟩) 126 (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) (⟨32267,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3638_valid endpointValue3639_valid endpointPass3638_4
private theorem n3638_0_0j10 : SpanFeatureComponent (atomOwner ⟨3638,by decide⟩) 126 (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) (⟨32267,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3638_valid endpointValue3639_valid endpointPass3638_10
theorem atomReplay3638 : Numerics.SpanFeatureBounds (atomOwner ⟨3638,by decide⟩) (atomSpan ⟨3638,by decide⟩) (atomLeft ⟨3638,by decide⟩) (atomRight ⟨3638,by decide⟩) := by
  have hs : atomSpan ⟨3638,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3638,by decide⟩ = (⟨3568424113,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3638,by decide⟩ = (⟨32267,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3638_0_0j0
  · exact n3638_0_0j1
  · exact n3638_0_0j2
  · exact n3638_0_0j3
  · exact n3638_0_0j4
  · exact n3638_0_0j5
  · exact n3638_0_0j6
  · exact n3638_0_0j7
  · exact n3638_0_0j8
  · exact n3638_0_0j9
  · exact n3638_0_0j10
private theorem n3639_0_0j0 : SpanFeatureComponent (atomOwner ⟨3639,by decide⟩) 126 (⟨32267,51200,by decide,by decide⟩ : ℚ) (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3639_0_0v (by simp) n3639_0_0t0
private theorem n3639_0_0j1 : SpanFeatureComponent (atomOwner ⟨3639,by decide⟩) 126 (⟨32267,51200,by decide,by decide⟩ : ℚ) (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3639_0_0v (by simp) n3639_0_0t1
private theorem n3639_0_0j2 : SpanFeatureComponent (atomOwner ⟨3639,by decide⟩) 126 (⟨32267,51200,by decide,by decide⟩ : ℚ) (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3639_0_0v (by simp) n3639_0_0t2
private theorem n3639_0_0j3 : SpanFeatureComponent (atomOwner ⟨3639,by decide⟩) 126 (⟨32267,51200,by decide,by decide⟩ : ℚ) (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3639_0_0v (by simp) n3639_0_0t3
private theorem n3639_0_0j5 : SpanFeatureComponent (atomOwner ⟨3639,by decide⟩) 126 (⟨32267,51200,by decide,by decide⟩ : ℚ) (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3639_0_0v (by simp) n3639_0_0t5
private theorem n3639_0_0j6 : SpanFeatureComponent (atomOwner ⟨3639,by decide⟩) 126 (⟨32267,51200,by decide,by decide⟩ : ℚ) (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3639_0_0v (fun _ => activeSpan126) n3639_0_0t6
private theorem n3639_0_0j7 : SpanFeatureComponent (atomOwner ⟨3639,by decide⟩) 126 (⟨32267,51200,by decide,by decide⟩ : ℚ) (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3639_0_0v (by simp) n3639_0_0t7
private theorem n3639_0_0j8 : SpanFeatureComponent (atomOwner ⟨3639,by decide⟩) 126 (⟨32267,51200,by decide,by decide⟩ : ℚ) (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3639_0_0v (by simp) n3639_0_0t8
private theorem n3639_0_0j9 : SpanFeatureComponent (atomOwner ⟨3639,by decide⟩) 126 (⟨32267,51200,by decide,by decide⟩ : ℚ) (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3639_0_0v (by simp) n3639_0_0t9
private theorem n3639_0_0j4 : SpanFeatureComponent (atomOwner ⟨3639,by decide⟩) 126 (⟨32267,51200,by decide,by decide⟩ : ℚ) (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3639_valid endpointValue3640_valid endpointPass3639_4
private theorem n3639_0_0j10 : SpanFeatureComponent (atomOwner ⟨3639,by decide⟩) 126 (⟨32267,51200,by decide,by decide⟩ : ℚ) (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3639_valid endpointValue3640_valid endpointPass3639_10
theorem atomReplay3639 : Numerics.SpanFeatureBounds (atomOwner ⟨3639,by decide⟩) (atomSpan ⟨3639,by decide⟩) (atomLeft ⟨3639,by decide⟩) (atomRight ⟨3639,by decide⟩) := by
  have hs : atomSpan ⟨3639,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3639,by decide⟩ = (⟨32267,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3639,by decide⟩ = (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3639_0_0j0
  · exact n3639_0_0j1
  · exact n3639_0_0j2
  · exact n3639_0_0j3
  · exact n3639_0_0j4
  · exact n3639_0_0j5
  · exact n3639_0_0j6
  · exact n3639_0_0j7
  · exact n3639_0_0j8
  · exact n3639_0_0j9
  · exact n3639_0_0j10
private theorem n3640_0_0j0 : SpanFeatureComponent (atomOwner ⟨3640,by decide⟩) 126 (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) (⟨446071319,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3640_0_0v (by simp) n3640_0_0t0
private theorem n3640_0_0j1 : SpanFeatureComponent (atomOwner ⟨3640,by decide⟩) 126 (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) (⟨446071319,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3640_0_0v (by simp) n3640_0_0t1
private theorem n3640_0_0j2 : SpanFeatureComponent (atomOwner ⟨3640,by decide⟩) 126 (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) (⟨446071319,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3640_0_0v (by simp) n3640_0_0t2
private theorem n3640_0_0j3 : SpanFeatureComponent (atomOwner ⟨3640,by decide⟩) 126 (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) (⟨446071319,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3640_0_0v (by simp) n3640_0_0t3
private theorem n3640_0_0j5 : SpanFeatureComponent (atomOwner ⟨3640,by decide⟩) 126 (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) (⟨446071319,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3640_0_0v (by simp) n3640_0_0t5
private theorem n3640_0_0j6 : SpanFeatureComponent (atomOwner ⟨3640,by decide⟩) 126 (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) (⟨446071319,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3640_0_0v (fun _ => activeSpan126) n3640_0_0t6
private theorem n3640_0_0j7 : SpanFeatureComponent (atomOwner ⟨3640,by decide⟩) 126 (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) (⟨446071319,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3640_0_0v (by simp) n3640_0_0t7
private theorem n3640_0_0j8 : SpanFeatureComponent (atomOwner ⟨3640,by decide⟩) 126 (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) (⟨446071319,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3640_0_0v (by simp) n3640_0_0t8
private theorem n3640_0_0j9 : SpanFeatureComponent (atomOwner ⟨3640,by decide⟩) 126 (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) (⟨446071319,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3640_0_0v (by simp) n3640_0_0t9
private theorem n3640_0_0j4 : SpanFeatureComponent (atomOwner ⟨3640,by decide⟩) 126 (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) (⟨446071319,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3640_valid endpointValue3641_valid endpointPass3640_4
private theorem n3640_0_0j10 : SpanFeatureComponent (atomOwner ⟨3640,by decide⟩) 126 (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) (⟨446071319,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3640_valid endpointValue3641_valid endpointPass3640_10
theorem atomReplay3640 : Numerics.SpanFeatureBounds (atomOwner ⟨3640,by decide⟩) (atomSpan ⟨3640,by decide⟩) (atomLeft ⟨3640,by decide⟩) (atomRight ⟨3640,by decide⟩) := by
  have hs : atomSpan ⟨3640,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3640,by decide⟩ = (⟨3568520879,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3640,by decide⟩ = (⟨446071319,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3640_0_0j0
  · exact n3640_0_0j1
  · exact n3640_0_0j2
  · exact n3640_0_0j3
  · exact n3640_0_0j4
  · exact n3640_0_0j5
  · exact n3640_0_0j6
  · exact n3640_0_0j7
  · exact n3640_0_0j8
  · exact n3640_0_0j9
  · exact n3640_0_0j10
private theorem n3641_0_0j0 : SpanFeatureComponent (atomOwner ⟨3641,by decide⟩) 126 (⟨446071319,707788800,by decide,by decide⟩ : ℚ) (⟨132171151,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3641_0_0v (by simp) n3641_0_0t0
private theorem n3641_0_0j1 : SpanFeatureComponent (atomOwner ⟨3641,by decide⟩) 126 (⟨446071319,707788800,by decide,by decide⟩ : ℚ) (⟨132171151,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3641_0_0v (by simp) n3641_0_0t1
private theorem n3641_0_0j2 : SpanFeatureComponent (atomOwner ⟨3641,by decide⟩) 126 (⟨446071319,707788800,by decide,by decide⟩ : ℚ) (⟨132171151,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3641_0_0v (by simp) n3641_0_0t2
private theorem n3641_0_0j3 : SpanFeatureComponent (atomOwner ⟨3641,by decide⟩) 126 (⟨446071319,707788800,by decide,by decide⟩ : ℚ) (⟨132171151,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3641_0_0v (by simp) n3641_0_0t3
private theorem n3641_0_0j5 : SpanFeatureComponent (atomOwner ⟨3641,by decide⟩) 126 (⟨446071319,707788800,by decide,by decide⟩ : ℚ) (⟨132171151,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3641_0_0v (by simp) n3641_0_0t5
private theorem n3641_0_0j6 : SpanFeatureComponent (atomOwner ⟨3641,by decide⟩) 126 (⟨446071319,707788800,by decide,by decide⟩ : ℚ) (⟨132171151,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3641_0_0v (fun _ => activeSpan126) n3641_0_0t6
private theorem n3641_0_0j7 : SpanFeatureComponent (atomOwner ⟨3641,by decide⟩) 126 (⟨446071319,707788800,by decide,by decide⟩ : ℚ) (⟨132171151,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3641_0_0v (by simp) n3641_0_0t7
private theorem n3641_0_0j8 : SpanFeatureComponent (atomOwner ⟨3641,by decide⟩) 126 (⟨446071319,707788800,by decide,by decide⟩ : ℚ) (⟨132171151,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3641_0_0v (by simp) n3641_0_0t8
private theorem n3641_0_0j9 : SpanFeatureComponent (atomOwner ⟨3641,by decide⟩) 126 (⟨446071319,707788800,by decide,by decide⟩ : ℚ) (⟨132171151,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3641_0_0v (by simp) n3641_0_0t9
private theorem n3641_0_0j4 : SpanFeatureComponent (atomOwner ⟨3641,by decide⟩) 126 (⟨446071319,707788800,by decide,by decide⟩ : ℚ) (⟨132171151,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3641_valid endpointValue3642_valid endpointPass3641_4
private theorem n3641_0_0j10 : SpanFeatureComponent (atomOwner ⟨3641,by decide⟩) 126 (⟨446071319,707788800,by decide,by decide⟩ : ℚ) (⟨132171151,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3641_valid endpointValue3642_valid endpointPass3641_10
theorem atomReplay3641 : Numerics.SpanFeatureBounds (atomOwner ⟨3641,by decide⟩) (atomSpan ⟨3641,by decide⟩) (atomLeft ⟨3641,by decide⟩) (atomRight ⟨3641,by decide⟩) := by
  have hs : atomSpan ⟨3641,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3641,by decide⟩ = (⟨446071319,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3641,by decide⟩ = (⟨132171151,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3641_0_0j0
  · exact n3641_0_0j1
  · exact n3641_0_0j2
  · exact n3641_0_0j3
  · exact n3641_0_0j4
  · exact n3641_0_0j5
  · exact n3641_0_0j6
  · exact n3641_0_0j7
  · exact n3641_0_0j8
  · exact n3641_0_0j9
  · exact n3641_0_0j10
private theorem n3642_0_0j0 : SpanFeatureComponent (atomOwner ⟨3642,by decide⟩) 126 (⟨132171151,209715200,by decide,by decide⟩ : ℚ) (⟨55760507,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3642_0_0v (by simp) n3642_0_0t0
private theorem n3642_0_0j1 : SpanFeatureComponent (atomOwner ⟨3642,by decide⟩) 126 (⟨132171151,209715200,by decide,by decide⟩ : ℚ) (⟨55760507,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3642_0_0v (by simp) n3642_0_0t1
private theorem n3642_0_0j2 : SpanFeatureComponent (atomOwner ⟨3642,by decide⟩) 126 (⟨132171151,209715200,by decide,by decide⟩ : ℚ) (⟨55760507,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3642_0_0v (by simp) n3642_0_0t2
private theorem n3642_0_0j3 : SpanFeatureComponent (atomOwner ⟨3642,by decide⟩) 126 (⟨132171151,209715200,by decide,by decide⟩ : ℚ) (⟨55760507,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3642_0_0v (by simp) n3642_0_0t3
private theorem n3642_0_0j5 : SpanFeatureComponent (atomOwner ⟨3642,by decide⟩) 126 (⟨132171151,209715200,by decide,by decide⟩ : ℚ) (⟨55760507,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3642_0_0v (by simp) n3642_0_0t5
private theorem n3642_0_0j6 : SpanFeatureComponent (atomOwner ⟨3642,by decide⟩) 126 (⟨132171151,209715200,by decide,by decide⟩ : ℚ) (⟨55760507,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3642_0_0v (fun _ => activeSpan126) n3642_0_0t6
private theorem n3642_0_0j7 : SpanFeatureComponent (atomOwner ⟨3642,by decide⟩) 126 (⟨132171151,209715200,by decide,by decide⟩ : ℚ) (⟨55760507,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3642_0_0v (by simp) n3642_0_0t7
private theorem n3642_0_0j8 : SpanFeatureComponent (atomOwner ⟨3642,by decide⟩) 126 (⟨132171151,209715200,by decide,by decide⟩ : ℚ) (⟨55760507,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3642_0_0v (by simp) n3642_0_0t8
private theorem n3642_0_0j9 : SpanFeatureComponent (atomOwner ⟨3642,by decide⟩) 126 (⟨132171151,209715200,by decide,by decide⟩ : ℚ) (⟨55760507,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3642_0_0v (by simp) n3642_0_0t9
private theorem n3642_0_0j4 : SpanFeatureComponent (atomOwner ⟨3642,by decide⟩) 126 (⟨132171151,209715200,by decide,by decide⟩ : ℚ) (⟨55760507,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3642_valid endpointValue3643_valid endpointPass3642_4
private theorem n3642_0_0j10 : SpanFeatureComponent (atomOwner ⟨3642,by decide⟩) 126 (⟨132171151,209715200,by decide,by decide⟩ : ℚ) (⟨55760507,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3642_valid endpointValue3643_valid endpointPass3642_10
theorem atomReplay3642 : Numerics.SpanFeatureBounds (atomOwner ⟨3642,by decide⟩) (atomSpan ⟨3642,by decide⟩) (atomLeft ⟨3642,by decide⟩) (atomRight ⟨3642,by decide⟩) := by
  have hs : atomSpan ⟨3642,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3642,by decide⟩ = (⟨132171151,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3642,by decide⟩ = (⟨55760507,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3642_0_0j0
  · exact n3642_0_0j1
  · exact n3642_0_0j2
  · exact n3642_0_0j3
  · exact n3642_0_0j4
  · exact n3642_0_0j5
  · exact n3642_0_0j6
  · exact n3642_0_0j7
  · exact n3642_0_0j8
  · exact n3642_0_0j9
  · exact n3642_0_0j10
private theorem n3643_0_0j0 : SpanFeatureComponent (atomOwner ⟨3643,by decide⟩) 126 (⟨55760507,88473600,by decide,by decide⟩ : ℚ) (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3643_0_0v (by simp) n3643_0_0t0
private theorem n3643_0_0j1 : SpanFeatureComponent (atomOwner ⟨3643,by decide⟩) 126 (⟨55760507,88473600,by decide,by decide⟩ : ℚ) (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3643_0_0v (by simp) n3643_0_0t1
private theorem n3643_0_0j2 : SpanFeatureComponent (atomOwner ⟨3643,by decide⟩) 126 (⟨55760507,88473600,by decide,by decide⟩ : ℚ) (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3643_0_0v (by simp) n3643_0_0t2
private theorem n3643_0_0j3 : SpanFeatureComponent (atomOwner ⟨3643,by decide⟩) 126 (⟨55760507,88473600,by decide,by decide⟩ : ℚ) (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3643_0_0v (by simp) n3643_0_0t3
private theorem n3643_0_0j5 : SpanFeatureComponent (atomOwner ⟨3643,by decide⟩) 126 (⟨55760507,88473600,by decide,by decide⟩ : ℚ) (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3643_0_0v (by simp) n3643_0_0t5
private theorem n3643_0_0j6 : SpanFeatureComponent (atomOwner ⟨3643,by decide⟩) 126 (⟨55760507,88473600,by decide,by decide⟩ : ℚ) (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3643_0_0v (fun _ => activeSpan126) n3643_0_0t6
private theorem n3643_0_0j7 : SpanFeatureComponent (atomOwner ⟨3643,by decide⟩) 126 (⟨55760507,88473600,by decide,by decide⟩ : ℚ) (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3643_0_0v (by simp) n3643_0_0t7
private theorem n3643_0_0j8 : SpanFeatureComponent (atomOwner ⟨3643,by decide⟩) 126 (⟨55760507,88473600,by decide,by decide⟩ : ℚ) (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3643_0_0v (by simp) n3643_0_0t8
private theorem n3643_0_0j9 : SpanFeatureComponent (atomOwner ⟨3643,by decide⟩) 126 (⟨55760507,88473600,by decide,by decide⟩ : ℚ) (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3643_0_0v (by simp) n3643_0_0t9
private theorem n3643_0_0j4 : SpanFeatureComponent (atomOwner ⟨3643,by decide⟩) 126 (⟨55760507,88473600,by decide,by decide⟩ : ℚ) (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3643_valid endpointValue3644_valid endpointPass3643_4
private theorem n3643_0_0j10 : SpanFeatureComponent (atomOwner ⟨3643,by decide⟩) 126 (⟨55760507,88473600,by decide,by decide⟩ : ℚ) (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3643_valid endpointValue3644_valid endpointPass3643_10
theorem atomReplay3643 : Numerics.SpanFeatureBounds (atomOwner ⟨3643,by decide⟩) (atomSpan ⟨3643,by decide⟩) (atomLeft ⟨3643,by decide⟩) (atomRight ⟨3643,by decide⟩) := by
  have hs : atomSpan ⟨3643,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3643,by decide⟩ = (⟨55760507,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3643,by decide⟩ = (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3643_0_0j0
  · exact n3643_0_0j1
  · exact n3643_0_0j2
  · exact n3643_0_0j3
  · exact n3643_0_0j4
  · exact n3643_0_0j5
  · exact n3643_0_0j6
  · exact n3643_0_0j7
  · exact n3643_0_0j8
  · exact n3643_0_0j9
  · exact n3643_0_0j10
private theorem n3644_0_0j0 : SpanFeatureComponent (atomOwner ⟨3644,by decide⟩) 126 (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) (⟨16522119,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3644_0_0v (by simp) n3644_0_0t0
private theorem n3644_0_0j1 : SpanFeatureComponent (atomOwner ⟨3644,by decide⟩) 126 (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) (⟨16522119,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3644_0_0v (by simp) n3644_0_0t1
private theorem n3644_0_0j2 : SpanFeatureComponent (atomOwner ⟨3644,by decide⟩) 126 (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) (⟨16522119,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3644_0_0v (by simp) n3644_0_0t2
private theorem n3644_0_0j3 : SpanFeatureComponent (atomOwner ⟨3644,by decide⟩) 126 (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) (⟨16522119,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3644_0_0v (by simp) n3644_0_0t3
private theorem n3644_0_0j5 : SpanFeatureComponent (atomOwner ⟨3644,by decide⟩) 126 (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) (⟨16522119,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3644_0_0v (by simp) n3644_0_0t5
private theorem n3644_0_0j6 : SpanFeatureComponent (atomOwner ⟨3644,by decide⟩) 126 (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) (⟨16522119,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3644_0_0v (fun _ => activeSpan126) n3644_0_0t6
private theorem n3644_0_0j7 : SpanFeatureComponent (atomOwner ⟨3644,by decide⟩) 126 (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) (⟨16522119,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3644_0_0v (by simp) n3644_0_0t7
private theorem n3644_0_0j8 : SpanFeatureComponent (atomOwner ⟨3644,by decide⟩) 126 (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) (⟨16522119,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3644_0_0v (by simp) n3644_0_0t8
private theorem n3644_0_0j9 : SpanFeatureComponent (atomOwner ⟨3644,by decide⟩) 126 (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) (⟨16522119,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3644_0_0v (by simp) n3644_0_0t9
private theorem n3644_0_0j4 : SpanFeatureComponent (atomOwner ⟨3644,by decide⟩) 126 (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) (⟨16522119,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3644_valid endpointValue3645_valid endpointPass3644_4
private theorem n3644_0_0j10 : SpanFeatureComponent (atomOwner ⟨3644,by decide⟩) 126 (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) (⟨16522119,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3644_valid endpointValue3645_valid endpointPass3644_10
theorem atomReplay3644 : Numerics.SpanFeatureBounds (atomOwner ⟨3644,by decide⟩) (atomSpan ⟨3644,by decide⟩) (atomLeft ⟨3644,by decide⟩) (atomRight ⟨3644,by decide⟩) := by
  have hs : atomSpan ⟨3644,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3644,by decide⟩ = (⟨3568724659,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3644,by decide⟩ = (⟨16522119,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3644_0_0j0
  · exact n3644_0_0j1
  · exact n3644_0_0j2
  · exact n3644_0_0j3
  · exact n3644_0_0j4
  · exact n3644_0_0j5
  · exact n3644_0_0j6
  · exact n3644_0_0j7
  · exact n3644_0_0j8
  · exact n3644_0_0j9
  · exact n3644_0_0j10
private theorem n3645_0_0j0 : SpanFeatureComponent (atomOwner ⟨3645,by decide⟩) 126 (⟨16522119,26214400,by decide,by decide⟩ : ℚ) (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3645_0_0v (by simp) n3645_0_0t0
private theorem n3645_0_0j1 : SpanFeatureComponent (atomOwner ⟨3645,by decide⟩) 126 (⟨16522119,26214400,by decide,by decide⟩ : ℚ) (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3645_0_0v (by simp) n3645_0_0t1
private theorem n3645_0_0j2 : SpanFeatureComponent (atomOwner ⟨3645,by decide⟩) 126 (⟨16522119,26214400,by decide,by decide⟩ : ℚ) (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3645_0_0v (by simp) n3645_0_0t2
private theorem n3645_0_0j3 : SpanFeatureComponent (atomOwner ⟨3645,by decide⟩) 126 (⟨16522119,26214400,by decide,by decide⟩ : ℚ) (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3645_0_0v (by simp) n3645_0_0t3
private theorem n3645_0_0j5 : SpanFeatureComponent (atomOwner ⟨3645,by decide⟩) 126 (⟨16522119,26214400,by decide,by decide⟩ : ℚ) (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3645_0_0v (by simp) n3645_0_0t5
private theorem n3645_0_0j6 : SpanFeatureComponent (atomOwner ⟨3645,by decide⟩) 126 (⟨16522119,26214400,by decide,by decide⟩ : ℚ) (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3645_0_0v (fun _ => activeSpan126) n3645_0_0t6
private theorem n3645_0_0j7 : SpanFeatureComponent (atomOwner ⟨3645,by decide⟩) 126 (⟨16522119,26214400,by decide,by decide⟩ : ℚ) (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3645_0_0v (by simp) n3645_0_0t7
private theorem n3645_0_0j8 : SpanFeatureComponent (atomOwner ⟨3645,by decide⟩) 126 (⟨16522119,26214400,by decide,by decide⟩ : ℚ) (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3645_0_0v (by simp) n3645_0_0t8
private theorem n3645_0_0j9 : SpanFeatureComponent (atomOwner ⟨3645,by decide⟩) 126 (⟨16522119,26214400,by decide,by decide⟩ : ℚ) (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3645_0_0v (by simp) n3645_0_0t9
private theorem n3645_0_0j4 : SpanFeatureComponent (atomOwner ⟨3645,by decide⟩) 126 (⟨16522119,26214400,by decide,by decide⟩ : ℚ) (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3645_valid endpointValue3646_valid endpointPass3645_4
private theorem n3645_0_0j10 : SpanFeatureComponent (atomOwner ⟨3645,by decide⟩) 126 (⟨16522119,26214400,by decide,by decide⟩ : ℚ) (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3645_valid endpointValue3646_valid endpointPass3645_10
theorem atomReplay3645 : Numerics.SpanFeatureBounds (atomOwner ⟨3645,by decide⟩) (atomSpan ⟨3645,by decide⟩) (atomLeft ⟨3645,by decide⟩) (atomRight ⟨3645,by decide⟩) := by
  have hs : atomSpan ⟨3645,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3645,by decide⟩ = (⟨16522119,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3645,by decide⟩ = (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3645_0_0j0
  · exact n3645_0_0j1
  · exact n3645_0_0j2
  · exact n3645_0_0j3
  · exact n3645_0_0j4
  · exact n3645_0_0j5
  · exact n3645_0_0j6
  · exact n3645_0_0j7
  · exact n3645_0_0j8
  · exact n3645_0_0j9
  · exact n3645_0_0j10
private theorem n3646_0_0j0 : SpanFeatureComponent (atomOwner ⟨3646,by decide⟩) 126 (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) (⟨6970481,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3646_0_0v (by simp) n3646_0_0t0
private theorem n3646_0_0j1 : SpanFeatureComponent (atomOwner ⟨3646,by decide⟩) 126 (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) (⟨6970481,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3646_0_0v (by simp) n3646_0_0t1
private theorem n3646_0_0j2 : SpanFeatureComponent (atomOwner ⟨3646,by decide⟩) 126 (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) (⟨6970481,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3646_0_0v (by simp) n3646_0_0t2
private theorem n3646_0_0j3 : SpanFeatureComponent (atomOwner ⟨3646,by decide⟩) 126 (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) (⟨6970481,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3646_0_0v (by simp) n3646_0_0t3
private theorem n3646_0_0j5 : SpanFeatureComponent (atomOwner ⟨3646,by decide⟩) 126 (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) (⟨6970481,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3646_0_0v (by simp) n3646_0_0t5
private theorem n3646_0_0j6 : SpanFeatureComponent (atomOwner ⟨3646,by decide⟩) 126 (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) (⟨6970481,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3646_0_0v (fun _ => activeSpan126) n3646_0_0t6
private theorem n3646_0_0j7 : SpanFeatureComponent (atomOwner ⟨3646,by decide⟩) 126 (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) (⟨6970481,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3646_0_0v (by simp) n3646_0_0t7
private theorem n3646_0_0j8 : SpanFeatureComponent (atomOwner ⟨3646,by decide⟩) 126 (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) (⟨6970481,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3646_0_0v (by simp) n3646_0_0t8
private theorem n3646_0_0j9 : SpanFeatureComponent (atomOwner ⟨3646,by decide⟩) 126 (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) (⟨6970481,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3646_0_0v (by simp) n3646_0_0t9
private theorem n3646_0_0j4 : SpanFeatureComponent (atomOwner ⟨3646,by decide⟩) 126 (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) (⟨6970481,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3646_valid endpointValue3647_valid endpointPass3646_4
private theorem n3646_0_0j10 : SpanFeatureComponent (atomOwner ⟨3646,by decide⟩) 126 (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) (⟨6970481,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3646_valid endpointValue3647_valid endpointPass3646_10
theorem atomReplay3646 : Numerics.SpanFeatureBounds (atomOwner ⟨3646,by decide⟩) (atomSpan ⟨3646,by decide⟩) (atomLeft ⟨3646,by decide⟩) (atomRight ⟨3646,by decide⟩) := by
  have hs : atomSpan ⟨3646,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3646,by decide⟩ = (⟨3568831577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3646,by decide⟩ = (⟨6970481,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3646_0_0j0
  · exact n3646_0_0j1
  · exact n3646_0_0j2
  · exact n3646_0_0j3
  · exact n3646_0_0j4
  · exact n3646_0_0j5
  · exact n3646_0_0j6
  · exact n3646_0_0j7
  · exact n3646_0_0j8
  · exact n3646_0_0j9
  · exact n3646_0_0j10
private theorem n3647_0_0j0 : SpanFeatureComponent (atomOwner ⟨3647,by decide⟩) 126 (⟨6970481,11059200,by decide,by decide⟩ : ℚ) (⟨132183029,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3647_0_0v (by simp) n3647_0_0t0
private theorem n3647_0_0j1 : SpanFeatureComponent (atomOwner ⟨3647,by decide⟩) 126 (⟨6970481,11059200,by decide,by decide⟩ : ℚ) (⟨132183029,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3647_0_0v (by simp) n3647_0_0t1
private theorem n3647_0_0j2 : SpanFeatureComponent (atomOwner ⟨3647,by decide⟩) 126 (⟨6970481,11059200,by decide,by decide⟩ : ℚ) (⟨132183029,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3647_0_0v (by simp) n3647_0_0t2
private theorem n3647_0_0j3 : SpanFeatureComponent (atomOwner ⟨3647,by decide⟩) 126 (⟨6970481,11059200,by decide,by decide⟩ : ℚ) (⟨132183029,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3647_0_0v (by simp) n3647_0_0t3
private theorem n3647_0_0j5 : SpanFeatureComponent (atomOwner ⟨3647,by decide⟩) 126 (⟨6970481,11059200,by decide,by decide⟩ : ℚ) (⟨132183029,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3647_0_0v (by simp) n3647_0_0t5
private theorem n3647_0_0j6 : SpanFeatureComponent (atomOwner ⟨3647,by decide⟩) 126 (⟨6970481,11059200,by decide,by decide⟩ : ℚ) (⟨132183029,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3647_0_0v (fun _ => activeSpan126) n3647_0_0t6
private theorem n3647_0_0j7 : SpanFeatureComponent (atomOwner ⟨3647,by decide⟩) 126 (⟨6970481,11059200,by decide,by decide⟩ : ℚ) (⟨132183029,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3647_0_0v (by simp) n3647_0_0t7
private theorem n3647_0_0j8 : SpanFeatureComponent (atomOwner ⟨3647,by decide⟩) 126 (⟨6970481,11059200,by decide,by decide⟩ : ℚ) (⟨132183029,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3647_0_0v (by simp) n3647_0_0t8
private theorem n3647_0_0j9 : SpanFeatureComponent (atomOwner ⟨3647,by decide⟩) 126 (⟨6970481,11059200,by decide,by decide⟩ : ℚ) (⟨132183029,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3647_0_0v (by simp) n3647_0_0t9
private theorem n3647_0_0j4 : SpanFeatureComponent (atomOwner ⟨3647,by decide⟩) 126 (⟨6970481,11059200,by decide,by decide⟩ : ℚ) (⟨132183029,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3647_valid endpointValue3648_valid endpointPass3647_4
private theorem n3647_0_0j10 : SpanFeatureComponent (atomOwner ⟨3647,by decide⟩) 126 (⟨6970481,11059200,by decide,by decide⟩ : ℚ) (⟨132183029,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3647_valid endpointValue3648_valid endpointPass3647_10
theorem atomReplay3647 : Numerics.SpanFeatureBounds (atomOwner ⟨3647,by decide⟩) (atomSpan ⟨3647,by decide⟩) (atomLeft ⟨3647,by decide⟩) (atomRight ⟨3647,by decide⟩) := by
  have hs : atomSpan ⟨3647,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3647,by decide⟩ = (⟨6970481,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3647,by decide⟩ = (⟨132183029,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3647_0_0j0
  · exact n3647_0_0j1
  · exact n3647_0_0j2
  · exact n3647_0_0j3
  · exact n3647_0_0j4
  · exact n3647_0_0j5
  · exact n3647_0_0j6
  · exact n3647_0_0j7
  · exact n3647_0_0j8
  · exact n3647_0_0j9
  · exact n3647_0_0j10

theorem replayPart113 : CoversIndices AtomReplayed 3616 3648 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3616 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3616
  · intro h
    exact atomReplay3617
  · intro h
    exact atomReplay3618
  · intro h
    exact atomReplay3619
  · intro h
    exact atomReplay3620
  · intro h
    exact atomReplay3621
  · intro h
    exact atomReplay3622
  · intro h
    exact atomReplay3623
  · intro h
    exact atomReplay3624
  · intro h
    exact atomReplay3625
  · intro h
    exact atomReplay3626
  · intro h
    exact atomReplay3627
  · intro h
    exact atomReplay3628
  · intro h
    exact atomReplay3629
  · intro h
    exact atomReplay3630
  · intro h
    exact atomReplay3631
  · intro h
    exact atomReplay3632
  · intro h
    exact atomReplay3633
  · intro h
    exact atomReplay3634
  · intro h
    exact atomReplay3635
  · intro h
    exact atomReplay3636
  · intro h
    exact atomReplay3637
  · intro h
    exact atomReplay3638
  · intro h
    exact atomReplay3639
  · intro h
    exact atomReplay3640
  · intro h
    exact atomReplay3641
  · intro h
    exact atomReplay3642
  · intro h
    exact atomReplay3643
  · intro h
    exact atomReplay3644
  · intro h
    exact atomReplay3645
  · intro h
    exact atomReplay3646
  · intro h
    exact atomReplay3647
end Frankl.CertificateFeature
