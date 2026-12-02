import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part129
import Frankl.CertificateFeatureReplay.Part127
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4128_0_0j0 : SpanFeatureComponent (atomOwner ⟨4128,by decide⟩) 126 (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) (⟨56135611,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4128_0_0v (by simp) n4128_0_0t0
private theorem n4128_0_0j1 : SpanFeatureComponent (atomOwner ⟨4128,by decide⟩) 126 (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) (⟨56135611,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4128_0_0v (by simp) n4128_0_0t1
private theorem n4128_0_0j2 : SpanFeatureComponent (atomOwner ⟨4128,by decide⟩) 126 (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) (⟨56135611,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4128_0_0v (by simp) n4128_0_0t2
private theorem n4128_0_0j3 : SpanFeatureComponent (atomOwner ⟨4128,by decide⟩) 126 (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) (⟨56135611,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4128_0_0v (by simp) n4128_0_0t3
private theorem n4128_0_0j5 : SpanFeatureComponent (atomOwner ⟨4128,by decide⟩) 126 (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) (⟨56135611,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4128_0_0v (by simp) n4128_0_0t5
private theorem n4128_0_0j6 : SpanFeatureComponent (atomOwner ⟨4128,by decide⟩) 126 (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) (⟨56135611,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4128_0_0v (fun _ => activeSpan126) n4128_0_0t6
private theorem n4128_0_0j7 : SpanFeatureComponent (atomOwner ⟨4128,by decide⟩) 126 (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) (⟨56135611,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4128_0_0v (by simp) n4128_0_0t7
private theorem n4128_0_0j8 : SpanFeatureComponent (atomOwner ⟨4128,by decide⟩) 126 (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) (⟨56135611,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4128_0_0v (by simp) n4128_0_0t8
private theorem n4128_0_0j9 : SpanFeatureComponent (atomOwner ⟨4128,by decide⟩) 126 (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) (⟨56135611,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4128_0_0v (by simp) n4128_0_0t9
private theorem n4128_0_0j4 : SpanFeatureComponent (atomOwner ⟨4128,by decide⟩) 126 (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) (⟨56135611,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4128_valid endpointValue4129_valid endpointPass4128_4
private theorem n4128_0_0j10 : SpanFeatureComponent (atomOwner ⟨4128,by decide⟩) 126 (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) (⟨56135611,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4128_valid endpointValue4129_valid endpointPass4128_10
theorem atomReplay4128 : Numerics.SpanFeatureBounds (atomOwner ⟨4128,by decide⟩) (atomSpan ⟨4128,by decide⟩) (atomLeft ⟨4128,by decide⟩) (atomRight ⟨4128,by decide⟩) := by
  have hs : atomSpan ⟨4128,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4128,by decide⟩ = (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4128,by decide⟩ = (⟨56135611,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4128_0_0j0
  · exact n4128_0_0j1
  · exact n4128_0_0j2
  · exact n4128_0_0j3
  · exact n4128_0_0j4
  · exact n4128_0_0j5
  · exact n4128_0_0j6
  · exact n4128_0_0j7
  · exact n4128_0_0j8
  · exact n4128_0_0j9
  · exact n4128_0_0j10
private theorem n4129_0_0j0 : SpanFeatureComponent (atomOwner ⟨4129,by decide⟩) 126 (⟨56135611,88473600,by decide,by decide⟩ : ℚ) (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4129_0_0v (by simp) n4129_0_0t0
private theorem n4129_0_0j1 : SpanFeatureComponent (atomOwner ⟨4129,by decide⟩) 126 (⟨56135611,88473600,by decide,by decide⟩ : ℚ) (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4129_0_0v (by simp) n4129_0_0t1
private theorem n4129_0_0j2 : SpanFeatureComponent (atomOwner ⟨4129,by decide⟩) 126 (⟨56135611,88473600,by decide,by decide⟩ : ℚ) (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4129_0_0v (by simp) n4129_0_0t2
private theorem n4129_0_0j3 : SpanFeatureComponent (atomOwner ⟨4129,by decide⟩) 126 (⟨56135611,88473600,by decide,by decide⟩ : ℚ) (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4129_0_0v (by simp) n4129_0_0t3
private theorem n4129_0_0j5 : SpanFeatureComponent (atomOwner ⟨4129,by decide⟩) 126 (⟨56135611,88473600,by decide,by decide⟩ : ℚ) (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4129_0_0v (by simp) n4129_0_0t5
private theorem n4129_0_0j6 : SpanFeatureComponent (atomOwner ⟨4129,by decide⟩) 126 (⟨56135611,88473600,by decide,by decide⟩ : ℚ) (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4129_0_0v (fun _ => activeSpan126) n4129_0_0t6
private theorem n4129_0_0j7 : SpanFeatureComponent (atomOwner ⟨4129,by decide⟩) 126 (⟨56135611,88473600,by decide,by decide⟩ : ℚ) (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4129_0_0v (by simp) n4129_0_0t7
private theorem n4129_0_0j8 : SpanFeatureComponent (atomOwner ⟨4129,by decide⟩) 126 (⟨56135611,88473600,by decide,by decide⟩ : ℚ) (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4129_0_0v (by simp) n4129_0_0t8
private theorem n4129_0_0j9 : SpanFeatureComponent (atomOwner ⟨4129,by decide⟩) 126 (⟨56135611,88473600,by decide,by decide⟩ : ℚ) (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4129_0_0v (by simp) n4129_0_0t9
private theorem n4129_0_0j4 : SpanFeatureComponent (atomOwner ⟨4129,by decide⟩) 126 (⟨56135611,88473600,by decide,by decide⟩ : ℚ) (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4129_valid endpointValue4130_valid endpointPass4129_4
private theorem n4129_0_0j10 : SpanFeatureComponent (atomOwner ⟨4129,by decide⟩) 126 (⟨56135611,88473600,by decide,by decide⟩ : ℚ) (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4129_valid endpointValue4130_valid endpointPass4129_10
theorem atomReplay4129 : Numerics.SpanFeatureBounds (atomOwner ⟨4129,by decide⟩) (atomSpan ⟨4129,by decide⟩) (atomLeft ⟨4129,by decide⟩) (atomRight ⟨4129,by decide⟩) := by
  have hs : atomSpan ⟨4129,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4129,by decide⟩ = (⟨56135611,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4129,by decide⟩ = (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4129_0_0j0
  · exact n4129_0_0j1
  · exact n4129_0_0j2
  · exact n4129_0_0j3
  · exact n4129_0_0j4
  · exact n4129_0_0j5
  · exact n4129_0_0j6
  · exact n4129_0_0j7
  · exact n4129_0_0j8
  · exact n4129_0_0j9
  · exact n4129_0_0j10
private theorem n4130_0_0j0 : SpanFeatureComponent (atomOwner ⟨4130,by decide⟩) 126 (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) (⟨133064777,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4130_0_0v (by simp) n4130_0_0t0
private theorem n4130_0_0j1 : SpanFeatureComponent (atomOwner ⟨4130,by decide⟩) 126 (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) (⟨133064777,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4130_0_0v (by simp) n4130_0_0t1
private theorem n4130_0_0j2 : SpanFeatureComponent (atomOwner ⟨4130,by decide⟩) 126 (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) (⟨133064777,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4130_0_0v (by simp) n4130_0_0t2
private theorem n4130_0_0j3 : SpanFeatureComponent (atomOwner ⟨4130,by decide⟩) 126 (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) (⟨133064777,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4130_0_0v (by simp) n4130_0_0t3
private theorem n4130_0_0j5 : SpanFeatureComponent (atomOwner ⟨4130,by decide⟩) 126 (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) (⟨133064777,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4130_0_0v (by simp) n4130_0_0t5
private theorem n4130_0_0j6 : SpanFeatureComponent (atomOwner ⟨4130,by decide⟩) 126 (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) (⟨133064777,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4130_0_0v (fun _ => activeSpan126) n4130_0_0t6
private theorem n4130_0_0j7 : SpanFeatureComponent (atomOwner ⟨4130,by decide⟩) 126 (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) (⟨133064777,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4130_0_0v (by simp) n4130_0_0t7
private theorem n4130_0_0j8 : SpanFeatureComponent (atomOwner ⟨4130,by decide⟩) 126 (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) (⟨133064777,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4130_0_0v (by simp) n4130_0_0t8
private theorem n4130_0_0j9 : SpanFeatureComponent (atomOwner ⟨4130,by decide⟩) 126 (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) (⟨133064777,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4130_0_0v (by simp) n4130_0_0t9
private theorem n4130_0_0j4 : SpanFeatureComponent (atomOwner ⟨4130,by decide⟩) 126 (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) (⟨133064777,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4130_valid endpointValue4131_valid endpointPass4130_4
private theorem n4130_0_0j10 : SpanFeatureComponent (atomOwner ⟨4130,by decide⟩) 126 (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) (⟨133064777,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4130_valid endpointValue4131_valid endpointPass4130_10
theorem atomReplay4130 : Numerics.SpanFeatureBounds (atomOwner ⟨4130,by decide⟩) (atomSpan ⟨4130,by decide⟩) (atomLeft ⟨4130,by decide⟩) (atomRight ⟨4130,by decide⟩) := by
  have hs : atomSpan ⟨4130,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4130,by decide⟩ = (⟨28741713031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4130,by decide⟩ = (⟨133064777,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4130_0_0j0
  · exact n4130_0_0j1
  · exact n4130_0_0j2
  · exact n4130_0_0j3
  · exact n4130_0_0j4
  · exact n4130_0_0j5
  · exact n4130_0_0j6
  · exact n4130_0_0j7
  · exact n4130_0_0j8
  · exact n4130_0_0j9
  · exact n4130_0_0j10
private theorem n4131_0_0j0 : SpanFeatureComponent (atomOwner ⟨4131,by decide⟩) 126 (⟨133064777,209715200,by decide,by decide⟩ : ℚ) (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4131_0_0v (by simp) n4131_0_0t0
private theorem n4131_0_0j1 : SpanFeatureComponent (atomOwner ⟨4131,by decide⟩) 126 (⟨133064777,209715200,by decide,by decide⟩ : ℚ) (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4131_0_0v (by simp) n4131_0_0t1
private theorem n4131_0_0j2 : SpanFeatureComponent (atomOwner ⟨4131,by decide⟩) 126 (⟨133064777,209715200,by decide,by decide⟩ : ℚ) (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4131_0_0v (by simp) n4131_0_0t2
private theorem n4131_0_0j3 : SpanFeatureComponent (atomOwner ⟨4131,by decide⟩) 126 (⟨133064777,209715200,by decide,by decide⟩ : ℚ) (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4131_0_0v (by simp) n4131_0_0t3
private theorem n4131_0_0j5 : SpanFeatureComponent (atomOwner ⟨4131,by decide⟩) 126 (⟨133064777,209715200,by decide,by decide⟩ : ℚ) (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4131_0_0v (by simp) n4131_0_0t5
private theorem n4131_0_0j6 : SpanFeatureComponent (atomOwner ⟨4131,by decide⟩) 126 (⟨133064777,209715200,by decide,by decide⟩ : ℚ) (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4131_0_0v (fun _ => activeSpan126) n4131_0_0t6
private theorem n4131_0_0j7 : SpanFeatureComponent (atomOwner ⟨4131,by decide⟩) 126 (⟨133064777,209715200,by decide,by decide⟩ : ℚ) (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4131_0_0v (by simp) n4131_0_0t7
private theorem n4131_0_0j8 : SpanFeatureComponent (atomOwner ⟨4131,by decide⟩) 126 (⟨133064777,209715200,by decide,by decide⟩ : ℚ) (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4131_0_0v (by simp) n4131_0_0t8
private theorem n4131_0_0j9 : SpanFeatureComponent (atomOwner ⟨4131,by decide⟩) 126 (⟨133064777,209715200,by decide,by decide⟩ : ℚ) (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4131_0_0v (by simp) n4131_0_0t9
private theorem n4131_0_0j4 : SpanFeatureComponent (atomOwner ⟨4131,by decide⟩) 126 (⟨133064777,209715200,by decide,by decide⟩ : ℚ) (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4131_valid endpointValue4132_valid endpointPass4131_4
private theorem n4131_0_0j10 : SpanFeatureComponent (atomOwner ⟨4131,by decide⟩) 126 (⟨133064777,209715200,by decide,by decide⟩ : ℚ) (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4131_valid endpointValue4132_valid endpointPass4131_10
theorem atomReplay4131 : Numerics.SpanFeatureBounds (atomOwner ⟨4131,by decide⟩) (atomSpan ⟨4131,by decide⟩) (atomLeft ⟨4131,by decide⟩) (atomRight ⟨4131,by decide⟩) := by
  have hs : atomSpan ⟨4131,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4131,by decide⟩ = (⟨133064777,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4131,by decide⟩ = (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4131_0_0j0
  · exact n4131_0_0j1
  · exact n4131_0_0j2
  · exact n4131_0_0j3
  · exact n4131_0_0j4
  · exact n4131_0_0j5
  · exact n4131_0_0j6
  · exact n4131_0_0j7
  · exact n4131_0_0j8
  · exact n4131_0_0j9
  · exact n4131_0_0j10
private theorem n4132_0_0j0 : SpanFeatureComponent (atomOwner ⟨4132,by decide⟩) 126 (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) (⟨449102269,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4132_0_0v (by simp) n4132_0_0t0
private theorem n4132_0_0j1 : SpanFeatureComponent (atomOwner ⟨4132,by decide⟩) 126 (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) (⟨449102269,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4132_0_0v (by simp) n4132_0_0t1
private theorem n4132_0_0j2 : SpanFeatureComponent (atomOwner ⟨4132,by decide⟩) 126 (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) (⟨449102269,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4132_0_0v (by simp) n4132_0_0t2
private theorem n4132_0_0j3 : SpanFeatureComponent (atomOwner ⟨4132,by decide⟩) 126 (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) (⟨449102269,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4132_0_0v (by simp) n4132_0_0t3
private theorem n4132_0_0j5 : SpanFeatureComponent (atomOwner ⟨4132,by decide⟩) 126 (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) (⟨449102269,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4132_0_0v (by simp) n4132_0_0t5
private theorem n4132_0_0j6 : SpanFeatureComponent (atomOwner ⟨4132,by decide⟩) 126 (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) (⟨449102269,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4132_0_0v (fun _ => activeSpan126) n4132_0_0t6
private theorem n4132_0_0j7 : SpanFeatureComponent (atomOwner ⟨4132,by decide⟩) 126 (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) (⟨449102269,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4132_0_0v (by simp) n4132_0_0t7
private theorem n4132_0_0j8 : SpanFeatureComponent (atomOwner ⟨4132,by decide⟩) 126 (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) (⟨449102269,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4132_0_0v (by simp) n4132_0_0t8
private theorem n4132_0_0j9 : SpanFeatureComponent (atomOwner ⟨4132,by decide⟩) 126 (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) (⟨449102269,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4132_0_0v (by simp) n4132_0_0t9
private theorem n4132_0_0j4 : SpanFeatureComponent (atomOwner ⟨4132,by decide⟩) 126 (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) (⟨449102269,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4132_valid endpointValue4133_valid endpointPass4132_4
private theorem n4132_0_0j10 : SpanFeatureComponent (atomOwner ⟨4132,by decide⟩) 126 (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) (⟨449102269,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4132_valid endpointValue4133_valid endpointPass4132_10
theorem atomReplay4132 : Numerics.SpanFeatureBounds (atomOwner ⟨4132,by decide⟩) (atomSpan ⟨4132,by decide⟩) (atomLeft ⟨4132,by decide⟩) (atomRight ⟨4132,by decide⟩) := by
  have hs : atomSpan ⟨4132,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4132,by decide⟩ = (⟨28742269229,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4132,by decide⟩ = (⟨449102269,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4132_0_0j0
  · exact n4132_0_0j1
  · exact n4132_0_0j2
  · exact n4132_0_0j3
  · exact n4132_0_0j4
  · exact n4132_0_0j5
  · exact n4132_0_0j6
  · exact n4132_0_0j7
  · exact n4132_0_0j8
  · exact n4132_0_0j9
  · exact n4132_0_0j10
private theorem n4133_0_0j0 : SpanFeatureComponent (atomOwner ⟨4133,by decide⟩) 126 (⟨449102269,707788800,by decide,by decide⟩ : ℚ) (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4133_0_0v (by simp) n4133_0_0t0
private theorem n4133_0_0j1 : SpanFeatureComponent (atomOwner ⟨4133,by decide⟩) 126 (⟨449102269,707788800,by decide,by decide⟩ : ℚ) (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4133_0_0v (by simp) n4133_0_0t1
private theorem n4133_0_0j2 : SpanFeatureComponent (atomOwner ⟨4133,by decide⟩) 126 (⟨449102269,707788800,by decide,by decide⟩ : ℚ) (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4133_0_0v (by simp) n4133_0_0t2
private theorem n4133_0_0j3 : SpanFeatureComponent (atomOwner ⟨4133,by decide⟩) 126 (⟨449102269,707788800,by decide,by decide⟩ : ℚ) (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4133_0_0v (by simp) n4133_0_0t3
private theorem n4133_0_0j5 : SpanFeatureComponent (atomOwner ⟨4133,by decide⟩) 126 (⟨449102269,707788800,by decide,by decide⟩ : ℚ) (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4133_0_0v (by simp) n4133_0_0t5
private theorem n4133_0_0j6 : SpanFeatureComponent (atomOwner ⟨4133,by decide⟩) 126 (⟨449102269,707788800,by decide,by decide⟩ : ℚ) (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4133_0_0v (fun _ => activeSpan126) n4133_0_0t6
private theorem n4133_0_0j7 : SpanFeatureComponent (atomOwner ⟨4133,by decide⟩) 126 (⟨449102269,707788800,by decide,by decide⟩ : ℚ) (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4133_0_0v (by simp) n4133_0_0t7
private theorem n4133_0_0j8 : SpanFeatureComponent (atomOwner ⟨4133,by decide⟩) 126 (⟨449102269,707788800,by decide,by decide⟩ : ℚ) (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4133_0_0v (by simp) n4133_0_0t8
private theorem n4133_0_0j9 : SpanFeatureComponent (atomOwner ⟨4133,by decide⟩) 126 (⟨449102269,707788800,by decide,by decide⟩ : ℚ) (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4133_0_0v (by simp) n4133_0_0t9
private theorem n4133_0_0j4 : SpanFeatureComponent (atomOwner ⟨4133,by decide⟩) 126 (⟨449102269,707788800,by decide,by decide⟩ : ℚ) (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4133_valid endpointValue4134_valid endpointPass4133_4
private theorem n4133_0_0j10 : SpanFeatureComponent (atomOwner ⟨4133,by decide⟩) 126 (⟨449102269,707788800,by decide,by decide⟩ : ℚ) (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4133_valid endpointValue4134_valid endpointPass4133_10
theorem atomReplay4133 : Numerics.SpanFeatureBounds (atomOwner ⟨4133,by decide⟩) (atomSpan ⟨4133,by decide⟩) (atomLeft ⟨4133,by decide⟩) (atomRight ⟨4133,by decide⟩) := by
  have hs : atomSpan ⟨4133,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4133,by decide⟩ = (⟨449102269,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4133,by decide⟩ = (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4133_0_0j0
  · exact n4133_0_0j1
  · exact n4133_0_0j2
  · exact n4133_0_0j3
  · exact n4133_0_0j4
  · exact n4133_0_0j5
  · exact n4133_0_0j6
  · exact n4133_0_0j7
  · exact n4133_0_0j8
  · exact n4133_0_0j9
  · exact n4133_0_0j10
private theorem n4134_0_0j0 : SpanFeatureComponent (atomOwner ⟨4134,by decide⟩) 126 (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4134_0_0v (by simp) n4134_0_0t0
private theorem n4134_0_0j1 : SpanFeatureComponent (atomOwner ⟨4134,by decide⟩) 126 (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4134_0_0v (by simp) n4134_0_0t1
private theorem n4134_0_0j2 : SpanFeatureComponent (atomOwner ⟨4134,by decide⟩) 126 (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4134_0_0v (by simp) n4134_0_0t2
private theorem n4134_0_0j3 : SpanFeatureComponent (atomOwner ⟨4134,by decide⟩) 126 (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4134_0_0v (by simp) n4134_0_0t3
private theorem n4134_0_0j5 : SpanFeatureComponent (atomOwner ⟨4134,by decide⟩) 126 (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4134_0_0v (by simp) n4134_0_0t5
private theorem n4134_0_0j6 : SpanFeatureComponent (atomOwner ⟨4134,by decide⟩) 126 (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4134_0_0v (fun _ => activeSpan126) n4134_0_0t6
private theorem n4134_0_0j7 : SpanFeatureComponent (atomOwner ⟨4134,by decide⟩) 126 (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4134_0_0v (by simp) n4134_0_0t7
private theorem n4134_0_0j8 : SpanFeatureComponent (atomOwner ⟨4134,by decide⟩) 126 (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4134_0_0v (by simp) n4134_0_0t8
private theorem n4134_0_0j9 : SpanFeatureComponent (atomOwner ⟨4134,by decide⟩) 126 (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4134_0_0v (by simp) n4134_0_0t9
private theorem n4134_0_0j4 : SpanFeatureComponent (atomOwner ⟨4134,by decide⟩) 126 (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4134_valid endpointValue4135_valid endpointPass4134_4
private theorem n4134_0_0j10 : SpanFeatureComponent (atomOwner ⟨4134,by decide⟩) 126 (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4134_valid endpointValue4135_valid endpointPass4134_10
theorem atomReplay4134 : Numerics.SpanFeatureBounds (atomOwner ⟨4134,by decide⟩) (atomSpan ⟨4134,by decide⟩) (atomLeft ⟨4134,by decide⟩) (atomRight ⟨4134,by decide⟩) := by
  have hs : atomSpan ⟨4134,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4134,by decide⟩ = (⟨1064548881,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4134,by decide⟩ = (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4134_0_0j0
  · exact n4134_0_0j1
  · exact n4134_0_0j2
  · exact n4134_0_0j3
  · exact n4134_0_0j4
  · exact n4134_0_0j5
  · exact n4134_0_0j6
  · exact n4134_0_0j7
  · exact n4134_0_0j8
  · exact n4134_0_0j9
  · exact n4134_0_0j10
private theorem n4135_0_0j0 : SpanFeatureComponent (atomOwner ⟨4135,by decide⟩) 126 (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4135_0_0v (by simp) n4135_0_0t0
private theorem n4135_0_0j1 : SpanFeatureComponent (atomOwner ⟨4135,by decide⟩) 126 (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4135_0_0v (by simp) n4135_0_0t1
private theorem n4135_0_0j2 : SpanFeatureComponent (atomOwner ⟨4135,by decide⟩) 126 (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4135_0_0v (by simp) n4135_0_0t2
private theorem n4135_0_0j3 : SpanFeatureComponent (atomOwner ⟨4135,by decide⟩) 126 (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4135_0_0v (by simp) n4135_0_0t3
private theorem n4135_0_0j5 : SpanFeatureComponent (atomOwner ⟨4135,by decide⟩) 126 (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4135_0_0v (by simp) n4135_0_0t5
private theorem n4135_0_0j6 : SpanFeatureComponent (atomOwner ⟨4135,by decide⟩) 126 (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4135_0_0v (fun _ => activeSpan126) n4135_0_0t6
private theorem n4135_0_0j7 : SpanFeatureComponent (atomOwner ⟨4135,by decide⟩) 126 (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4135_0_0v (by simp) n4135_0_0t7
private theorem n4135_0_0j8 : SpanFeatureComponent (atomOwner ⟨4135,by decide⟩) 126 (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4135_0_0v (by simp) n4135_0_0t8
private theorem n4135_0_0j9 : SpanFeatureComponent (atomOwner ⟨4135,by decide⟩) 126 (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4135_0_0v (by simp) n4135_0_0t9
private theorem n4135_0_0j4 : SpanFeatureComponent (atomOwner ⟨4135,by decide⟩) 126 (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4135_valid endpointValue4136_valid endpointPass4135_4
private theorem n4135_0_0j10 : SpanFeatureComponent (atomOwner ⟨4135,by decide⟩) 126 (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4135_valid endpointValue4136_valid endpointPass4135_10
theorem atomReplay4135 : Numerics.SpanFeatureBounds (atomOwner ⟨4135,by decide⟩) (atomSpan ⟨4135,by decide⟩) (atomLeft ⟨4135,by decide⟩) (atomRight ⟨4135,by decide⟩) := by
  have hs : atomSpan ⟨4135,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4135,by decide⟩ = (⟨3592886617,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4135,by decide⟩ = (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4135_0_0j0
  · exact n4135_0_0j1
  · exact n4135_0_0j2
  · exact n4135_0_0j3
  · exact n4135_0_0j4
  · exact n4135_0_0j5
  · exact n4135_0_0j6
  · exact n4135_0_0j7
  · exact n4135_0_0j8
  · exact n4135_0_0j9
  · exact n4135_0_0j10
private theorem n4136_0_0j0 : SpanFeatureComponent (atomOwner ⟨4136,by decide⟩) 126 (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) (⟨259907,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4136_0_0v (by simp) n4136_0_0t0
private theorem n4136_0_0j1 : SpanFeatureComponent (atomOwner ⟨4136,by decide⟩) 126 (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) (⟨259907,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4136_0_0v (by simp) n4136_0_0t1
private theorem n4136_0_0j2 : SpanFeatureComponent (atomOwner ⟨4136,by decide⟩) 126 (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) (⟨259907,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4136_0_0v (by simp) n4136_0_0t2
private theorem n4136_0_0j3 : SpanFeatureComponent (atomOwner ⟨4136,by decide⟩) 126 (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) (⟨259907,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4136_0_0v (by simp) n4136_0_0t3
private theorem n4136_0_0j5 : SpanFeatureComponent (atomOwner ⟨4136,by decide⟩) 126 (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) (⟨259907,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4136_0_0v (by simp) n4136_0_0t5
private theorem n4136_0_0j6 : SpanFeatureComponent (atomOwner ⟨4136,by decide⟩) 126 (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) (⟨259907,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4136_0_0v (fun _ => activeSpan126) n4136_0_0t6
private theorem n4136_0_0j7 : SpanFeatureComponent (atomOwner ⟨4136,by decide⟩) 126 (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) (⟨259907,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4136_0_0v (by simp) n4136_0_0t7
private theorem n4136_0_0j8 : SpanFeatureComponent (atomOwner ⟨4136,by decide⟩) 126 (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) (⟨259907,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4136_0_0v (by simp) n4136_0_0t8
private theorem n4136_0_0j9 : SpanFeatureComponent (atomOwner ⟨4136,by decide⟩) 126 (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) (⟨259907,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4136_0_0v (by simp) n4136_0_0t9
private theorem n4136_0_0j4 : SpanFeatureComponent (atomOwner ⟨4136,by decide⟩) 126 (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) (⟨259907,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4136_valid endpointValue4137_valid endpointPass4136_4
private theorem n4136_0_0j10 : SpanFeatureComponent (atomOwner ⟨4136,by decide⟩) 126 (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) (⟨259907,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4136_valid endpointValue4137_valid endpointPass4136_10
theorem atomReplay4136 : Numerics.SpanFeatureBounds (atomOwner ⟨4136,by decide⟩) (atomSpan ⟨4136,by decide⟩) (atomLeft ⟨4136,by decide⟩) (atomRight ⟨4136,by decide⟩) := by
  have hs : atomSpan ⟨4136,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4136,by decide⟩ = (⟨28743364657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4136,by decide⟩ = (⟨259907,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4136_0_0j0
  · exact n4136_0_0j1
  · exact n4136_0_0j2
  · exact n4136_0_0j3
  · exact n4136_0_0j4
  · exact n4136_0_0j5
  · exact n4136_0_0j6
  · exact n4136_0_0j7
  · exact n4136_0_0j8
  · exact n4136_0_0j9
  · exact n4136_0_0j10
private theorem n4137_0_0j0 : SpanFeatureComponent (atomOwner ⟨4137,by decide⟩) 126 (⟨259907,409600,by decide,by decide⟩ : ℚ) (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4137_0_0v (by simp) n4137_0_0t0
private theorem n4137_0_0j1 : SpanFeatureComponent (atomOwner ⟨4137,by decide⟩) 126 (⟨259907,409600,by decide,by decide⟩ : ℚ) (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4137_0_0v (by simp) n4137_0_0t1
private theorem n4137_0_0j2 : SpanFeatureComponent (atomOwner ⟨4137,by decide⟩) 126 (⟨259907,409600,by decide,by decide⟩ : ℚ) (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4137_0_0v (by simp) n4137_0_0t2
private theorem n4137_0_0j3 : SpanFeatureComponent (atomOwner ⟨4137,by decide⟩) 126 (⟨259907,409600,by decide,by decide⟩ : ℚ) (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4137_0_0v (by simp) n4137_0_0t3
private theorem n4137_0_0j5 : SpanFeatureComponent (atomOwner ⟨4137,by decide⟩) 126 (⟨259907,409600,by decide,by decide⟩ : ℚ) (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4137_0_0v (by simp) n4137_0_0t5
private theorem n4137_0_0j6 : SpanFeatureComponent (atomOwner ⟨4137,by decide⟩) 126 (⟨259907,409600,by decide,by decide⟩ : ℚ) (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4137_0_0v (fun _ => activeSpan126) n4137_0_0t6
private theorem n4137_0_0j7 : SpanFeatureComponent (atomOwner ⟨4137,by decide⟩) 126 (⟨259907,409600,by decide,by decide⟩ : ℚ) (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4137_0_0v (by simp) n4137_0_0t7
private theorem n4137_0_0j8 : SpanFeatureComponent (atomOwner ⟨4137,by decide⟩) 126 (⟨259907,409600,by decide,by decide⟩ : ℚ) (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4137_0_0v (by simp) n4137_0_0t8
private theorem n4137_0_0j9 : SpanFeatureComponent (atomOwner ⟨4137,by decide⟩) 126 (⟨259907,409600,by decide,by decide⟩ : ℚ) (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4137_0_0v (by simp) n4137_0_0t9
private theorem n4137_0_0j4 : SpanFeatureComponent (atomOwner ⟨4137,by decide⟩) 126 (⟨259907,409600,by decide,by decide⟩ : ℚ) (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4137_valid endpointValue4138_valid endpointPass4137_4
private theorem n4137_0_0j10 : SpanFeatureComponent (atomOwner ⟨4137,by decide⟩) 126 (⟨259907,409600,by decide,by decide⟩ : ℚ) (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4137_valid endpointValue4138_valid endpointPass4137_10
theorem atomReplay4137 : Numerics.SpanFeatureBounds (atomOwner ⟨4137,by decide⟩) (atomSpan ⟨4137,by decide⟩) (atomLeft ⟨4137,by decide⟩) (atomRight ⟨4137,by decide⟩) := by
  have hs : atomSpan ⟨4137,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4137,by decide⟩ = (⟨259907,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4137,by decide⟩ = (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4137_0_0j0
  · exact n4137_0_0j1
  · exact n4137_0_0j2
  · exact n4137_0_0j3
  · exact n4137_0_0j4
  · exact n4137_0_0j5
  · exact n4137_0_0j6
  · exact n4137_0_0j7
  · exact n4137_0_0j8
  · exact n4137_0_0j9
  · exact n4137_0_0j10
private theorem n4138_0_0j0 : SpanFeatureComponent (atomOwner ⟨4138,by decide⟩) 126 (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4138_0_0v (by simp) n4138_0_0t0
private theorem n4138_0_0j1 : SpanFeatureComponent (atomOwner ⟨4138,by decide⟩) 126 (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4138_0_0v (by simp) n4138_0_0t1
private theorem n4138_0_0j2 : SpanFeatureComponent (atomOwner ⟨4138,by decide⟩) 126 (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4138_0_0v (by simp) n4138_0_0t2
private theorem n4138_0_0j3 : SpanFeatureComponent (atomOwner ⟨4138,by decide⟩) 126 (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4138_0_0v (by simp) n4138_0_0t3
private theorem n4138_0_0j5 : SpanFeatureComponent (atomOwner ⟨4138,by decide⟩) 126 (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4138_0_0v (by simp) n4138_0_0t5
private theorem n4138_0_0j6 : SpanFeatureComponent (atomOwner ⟨4138,by decide⟩) 126 (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4138_0_0v (fun _ => activeSpan126) n4138_0_0t6
private theorem n4138_0_0j7 : SpanFeatureComponent (atomOwner ⟨4138,by decide⟩) 126 (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4138_0_0v (by simp) n4138_0_0t7
private theorem n4138_0_0j8 : SpanFeatureComponent (atomOwner ⟨4138,by decide⟩) 126 (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4138_0_0v (by simp) n4138_0_0t8
private theorem n4138_0_0j9 : SpanFeatureComponent (atomOwner ⟨4138,by decide⟩) 126 (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4138_0_0v (by simp) n4138_0_0t9
private theorem n4138_0_0j4 : SpanFeatureComponent (atomOwner ⟨4138,by decide⟩) 126 (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4138_valid endpointValue4139_valid endpointPass4138_4
private theorem n4138_0_0j10 : SpanFeatureComponent (atomOwner ⟨4138,by decide⟩) 126 (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4138_valid endpointValue4139_valid endpointPass4138_10
theorem atomReplay4138 : Numerics.SpanFeatureBounds (atomOwner ⟨4138,by decide⟩) (atomSpan ⟨4138,by decide⟩) (atomLeft ⟨4138,by decide⟩) (atomRight ⟨4138,by decide⟩) := by
  have hs : atomSpan ⟨4138,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4138,by decide⟩ = (⟨28743903791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4138,by decide⟩ = (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4138_0_0j0
  · exact n4138_0_0j1
  · exact n4138_0_0j2
  · exact n4138_0_0j3
  · exact n4138_0_0j4
  · exact n4138_0_0j5
  · exact n4138_0_0j6
  · exact n4138_0_0j7
  · exact n4138_0_0j8
  · exact n4138_0_0j9
  · exact n4138_0_0j10
private theorem n4139_0_0j0 : SpanFeatureComponent (atomOwner ⟨4139,by decide⟩) 126 (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4139_0_0v (by simp) n4139_0_0t0
private theorem n4139_0_0j1 : SpanFeatureComponent (atomOwner ⟨4139,by decide⟩) 126 (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4139_0_0v (by simp) n4139_0_0t1
private theorem n4139_0_0j2 : SpanFeatureComponent (atomOwner ⟨4139,by decide⟩) 126 (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4139_0_0v (by simp) n4139_0_0t2
private theorem n4139_0_0j3 : SpanFeatureComponent (atomOwner ⟨4139,by decide⟩) 126 (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4139_0_0v (by simp) n4139_0_0t3
private theorem n4139_0_0j5 : SpanFeatureComponent (atomOwner ⟨4139,by decide⟩) 126 (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4139_0_0v (by simp) n4139_0_0t5
private theorem n4139_0_0j6 : SpanFeatureComponent (atomOwner ⟨4139,by decide⟩) 126 (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4139_0_0v (fun _ => activeSpan126) n4139_0_0t6
private theorem n4139_0_0j7 : SpanFeatureComponent (atomOwner ⟨4139,by decide⟩) 126 (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4139_0_0v (by simp) n4139_0_0t7
private theorem n4139_0_0j8 : SpanFeatureComponent (atomOwner ⟨4139,by decide⟩) 126 (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4139_0_0v (by simp) n4139_0_0t8
private theorem n4139_0_0j9 : SpanFeatureComponent (atomOwner ⟨4139,by decide⟩) 126 (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4139_0_0v (by simp) n4139_0_0t9
private theorem n4139_0_0j4 : SpanFeatureComponent (atomOwner ⟨4139,by decide⟩) 126 (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4139_valid endpointValue4140_valid endpointPass4139_4
private theorem n4139_0_0j10 : SpanFeatureComponent (atomOwner ⟨4139,by decide⟩) 126 (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4139_valid endpointValue4140_valid endpointPass4139_10
theorem atomReplay4139 : Numerics.SpanFeatureBounds (atomOwner ⟨4139,by decide⟩) (atomSpan ⟨4139,by decide⟩) (atomLeft ⟨4139,by decide⟩) (atomRight ⟨4139,by decide⟩) := by
  have hs : atomSpan ⟨4139,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4139,by decide⟩ = (⟨3593021399,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4139,by decide⟩ = (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4139_0_0j0
  · exact n4139_0_0j1
  · exact n4139_0_0j2
  · exact n4139_0_0j3
  · exact n4139_0_0j4
  · exact n4139_0_0j5
  · exact n4139_0_0j6
  · exact n4139_0_0j7
  · exact n4139_0_0j8
  · exact n4139_0_0j9
  · exact n4139_0_0j10
private theorem n4140_0_0j0 : SpanFeatureComponent (atomOwner ⟨4140,by decide⟩) 126 (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) (⟨449135963,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4140_0_0v (by simp) n4140_0_0t0
private theorem n4140_0_0j1 : SpanFeatureComponent (atomOwner ⟨4140,by decide⟩) 126 (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) (⟨449135963,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4140_0_0v (by simp) n4140_0_0t1
private theorem n4140_0_0j2 : SpanFeatureComponent (atomOwner ⟨4140,by decide⟩) 126 (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) (⟨449135963,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4140_0_0v (by simp) n4140_0_0t2
private theorem n4140_0_0j3 : SpanFeatureComponent (atomOwner ⟨4140,by decide⟩) 126 (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) (⟨449135963,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4140_0_0v (by simp) n4140_0_0t3
private theorem n4140_0_0j5 : SpanFeatureComponent (atomOwner ⟨4140,by decide⟩) 126 (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) (⟨449135963,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4140_0_0v (by simp) n4140_0_0t5
private theorem n4140_0_0j6 : SpanFeatureComponent (atomOwner ⟨4140,by decide⟩) 126 (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) (⟨449135963,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4140_0_0v (fun _ => activeSpan126) n4140_0_0t6
private theorem n4140_0_0j7 : SpanFeatureComponent (atomOwner ⟨4140,by decide⟩) 126 (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) (⟨449135963,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4140_0_0v (by simp) n4140_0_0t7
private theorem n4140_0_0j8 : SpanFeatureComponent (atomOwner ⟨4140,by decide⟩) 126 (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) (⟨449135963,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4140_0_0v (by simp) n4140_0_0t8
private theorem n4140_0_0j9 : SpanFeatureComponent (atomOwner ⟨4140,by decide⟩) 126 (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) (⟨449135963,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4140_0_0v (by simp) n4140_0_0t9
private theorem n4140_0_0j4 : SpanFeatureComponent (atomOwner ⟨4140,by decide⟩) 126 (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) (⟨449135963,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4140_valid endpointValue4141_valid endpointPass4140_4
private theorem n4140_0_0j10 : SpanFeatureComponent (atomOwner ⟨4140,by decide⟩) 126 (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) (⟨449135963,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4140_valid endpointValue4141_valid endpointPass4140_10
theorem atomReplay4140 : Numerics.SpanFeatureBounds (atomOwner ⟨4140,by decide⟩) (atomSpan ⟨4140,by decide⟩) (atomLeft ⟨4140,by decide⟩) (atomRight ⟨4140,by decide⟩) := by
  have hs : atomSpan ⟨4140,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4140,by decide⟩ = (⟨1064608783,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4140,by decide⟩ = (⟨449135963,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4140_0_0j0
  · exact n4140_0_0j1
  · exact n4140_0_0j2
  · exact n4140_0_0j3
  · exact n4140_0_0j4
  · exact n4140_0_0j5
  · exact n4140_0_0j6
  · exact n4140_0_0j7
  · exact n4140_0_0j8
  · exact n4140_0_0j9
  · exact n4140_0_0j10
private theorem n4141_0_0j0 : SpanFeatureComponent (atomOwner ⟨4141,by decide⟩) 126 (⟨449135963,707788800,by decide,by decide⟩ : ℚ) (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4141_0_0v (by simp) n4141_0_0t0
private theorem n4141_0_0j1 : SpanFeatureComponent (atomOwner ⟨4141,by decide⟩) 126 (⟨449135963,707788800,by decide,by decide⟩ : ℚ) (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4141_0_0v (by simp) n4141_0_0t1
private theorem n4141_0_0j2 : SpanFeatureComponent (atomOwner ⟨4141,by decide⟩) 126 (⟨449135963,707788800,by decide,by decide⟩ : ℚ) (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4141_0_0v (by simp) n4141_0_0t2
private theorem n4141_0_0j3 : SpanFeatureComponent (atomOwner ⟨4141,by decide⟩) 126 (⟨449135963,707788800,by decide,by decide⟩ : ℚ) (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4141_0_0v (by simp) n4141_0_0t3
private theorem n4141_0_0j5 : SpanFeatureComponent (atomOwner ⟨4141,by decide⟩) 126 (⟨449135963,707788800,by decide,by decide⟩ : ℚ) (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4141_0_0v (by simp) n4141_0_0t5
private theorem n4141_0_0j6 : SpanFeatureComponent (atomOwner ⟨4141,by decide⟩) 126 (⟨449135963,707788800,by decide,by decide⟩ : ℚ) (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4141_0_0v (fun _ => activeSpan126) n4141_0_0t6
private theorem n4141_0_0j7 : SpanFeatureComponent (atomOwner ⟨4141,by decide⟩) 126 (⟨449135963,707788800,by decide,by decide⟩ : ℚ) (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4141_0_0v (by simp) n4141_0_0t7
private theorem n4141_0_0j8 : SpanFeatureComponent (atomOwner ⟨4141,by decide⟩) 126 (⟨449135963,707788800,by decide,by decide⟩ : ℚ) (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4141_0_0v (by simp) n4141_0_0t8
private theorem n4141_0_0j9 : SpanFeatureComponent (atomOwner ⟨4141,by decide⟩) 126 (⟨449135963,707788800,by decide,by decide⟩ : ℚ) (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4141_0_0v (by simp) n4141_0_0t9
private theorem n4141_0_0j4 : SpanFeatureComponent (atomOwner ⟨4141,by decide⟩) 126 (⟨449135963,707788800,by decide,by decide⟩ : ℚ) (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4141_valid endpointValue4142_valid endpointPass4141_4
private theorem n4141_0_0j10 : SpanFeatureComponent (atomOwner ⟨4141,by decide⟩) 126 (⟨449135963,707788800,by decide,by decide⟩ : ℚ) (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4141_valid endpointValue4142_valid endpointPass4141_10
theorem atomReplay4141 : Numerics.SpanFeatureBounds (atomOwner ⟨4141,by decide⟩) (atomSpan ⟨4141,by decide⟩) (atomLeft ⟨4141,by decide⟩) (atomRight ⟨4141,by decide⟩) := by
  have hs : atomSpan ⟨4141,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4141,by decide⟩ = (⟨449135963,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4141,by decide⟩ = (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4141_0_0j0
  · exact n4141_0_0j1
  · exact n4141_0_0j2
  · exact n4141_0_0j3
  · exact n4141_0_0j4
  · exact n4141_0_0j5
  · exact n4141_0_0j6
  · exact n4141_0_0j7
  · exact n4141_0_0j8
  · exact n4141_0_0j9
  · exact n4141_0_0j10
private theorem n4142_0_0j0 : SpanFeatureComponent (atomOwner ⟨4142,by decide⟩) 126 (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) (⟨133079751,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4142_0_0v (by simp) n4142_0_0t0
private theorem n4142_0_0j1 : SpanFeatureComponent (atomOwner ⟨4142,by decide⟩) 126 (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) (⟨133079751,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4142_0_0v (by simp) n4142_0_0t1
private theorem n4142_0_0j2 : SpanFeatureComponent (atomOwner ⟨4142,by decide⟩) 126 (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) (⟨133079751,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4142_0_0v (by simp) n4142_0_0t2
private theorem n4142_0_0j3 : SpanFeatureComponent (atomOwner ⟨4142,by decide⟩) 126 (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) (⟨133079751,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4142_0_0v (by simp) n4142_0_0t3
private theorem n4142_0_0j5 : SpanFeatureComponent (atomOwner ⟨4142,by decide⟩) 126 (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) (⟨133079751,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4142_0_0v (by simp) n4142_0_0t5
private theorem n4142_0_0j6 : SpanFeatureComponent (atomOwner ⟨4142,by decide⟩) 126 (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) (⟨133079751,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4142_0_0v (fun _ => activeSpan126) n4142_0_0t6
private theorem n4142_0_0j7 : SpanFeatureComponent (atomOwner ⟨4142,by decide⟩) 126 (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) (⟨133079751,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4142_0_0v (by simp) n4142_0_0t7
private theorem n4142_0_0j8 : SpanFeatureComponent (atomOwner ⟨4142,by decide⟩) 126 (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) (⟨133079751,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4142_0_0v (by simp) n4142_0_0t8
private theorem n4142_0_0j9 : SpanFeatureComponent (atomOwner ⟨4142,by decide⟩) 126 (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) (⟨133079751,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4142_0_0v (by simp) n4142_0_0t9
private theorem n4142_0_0j4 : SpanFeatureComponent (atomOwner ⟨4142,by decide⟩) 126 (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) (⟨133079751,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4142_valid endpointValue4143_valid endpointPass4142_4
private theorem n4142_0_0j10 : SpanFeatureComponent (atomOwner ⟨4142,by decide⟩) 126 (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) (⟨133079751,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4142_valid endpointValue4143_valid endpointPass4142_10
theorem atomReplay4142 : Numerics.SpanFeatureBounds (atomOwner ⟨4142,by decide⟩) (atomSpan ⟨4142,by decide⟩) (atomLeft ⟨4142,by decide⟩) (atomRight ⟨4142,by decide⟩) := by
  have hs : atomSpan ⟨4142,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4142,by decide⟩ = (⟨28744964659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4142,by decide⟩ = (⟨133079751,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4142_0_0j0
  · exact n4142_0_0j1
  · exact n4142_0_0j2
  · exact n4142_0_0j3
  · exact n4142_0_0j4
  · exact n4142_0_0j5
  · exact n4142_0_0j6
  · exact n4142_0_0j7
  · exact n4142_0_0j8
  · exact n4142_0_0j9
  · exact n4142_0_0j10
private theorem n4143_0_0j0 : SpanFeatureComponent (atomOwner ⟨4143,by decide⟩) 126 (⟨133079751,209715200,by decide,by decide⟩ : ℚ) (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4143_0_0v (by simp) n4143_0_0t0
private theorem n4143_0_0j1 : SpanFeatureComponent (atomOwner ⟨4143,by decide⟩) 126 (⟨133079751,209715200,by decide,by decide⟩ : ℚ) (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4143_0_0v (by simp) n4143_0_0t1
private theorem n4143_0_0j2 : SpanFeatureComponent (atomOwner ⟨4143,by decide⟩) 126 (⟨133079751,209715200,by decide,by decide⟩ : ℚ) (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4143_0_0v (by simp) n4143_0_0t2
private theorem n4143_0_0j3 : SpanFeatureComponent (atomOwner ⟨4143,by decide⟩) 126 (⟨133079751,209715200,by decide,by decide⟩ : ℚ) (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4143_0_0v (by simp) n4143_0_0t3
private theorem n4143_0_0j5 : SpanFeatureComponent (atomOwner ⟨4143,by decide⟩) 126 (⟨133079751,209715200,by decide,by decide⟩ : ℚ) (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4143_0_0v (by simp) n4143_0_0t5
private theorem n4143_0_0j6 : SpanFeatureComponent (atomOwner ⟨4143,by decide⟩) 126 (⟨133079751,209715200,by decide,by decide⟩ : ℚ) (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4143_0_0v (fun _ => activeSpan126) n4143_0_0t6
private theorem n4143_0_0j7 : SpanFeatureComponent (atomOwner ⟨4143,by decide⟩) 126 (⟨133079751,209715200,by decide,by decide⟩ : ℚ) (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4143_0_0v (by simp) n4143_0_0t7
private theorem n4143_0_0j8 : SpanFeatureComponent (atomOwner ⟨4143,by decide⟩) 126 (⟨133079751,209715200,by decide,by decide⟩ : ℚ) (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4143_0_0v (by simp) n4143_0_0t8
private theorem n4143_0_0j9 : SpanFeatureComponent (atomOwner ⟨4143,by decide⟩) 126 (⟨133079751,209715200,by decide,by decide⟩ : ℚ) (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4143_0_0v (by simp) n4143_0_0t9
private theorem n4143_0_0j4 : SpanFeatureComponent (atomOwner ⟨4143,by decide⟩) 126 (⟨133079751,209715200,by decide,by decide⟩ : ℚ) (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4143_valid endpointValue4144_valid endpointPass4143_4
private theorem n4143_0_0j10 : SpanFeatureComponent (atomOwner ⟨4143,by decide⟩) 126 (⟨133079751,209715200,by decide,by decide⟩ : ℚ) (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4143_valid endpointValue4144_valid endpointPass4143_10
theorem atomReplay4143 : Numerics.SpanFeatureBounds (atomOwner ⟨4143,by decide⟩) (atomSpan ⟨4143,by decide⟩) (atomLeft ⟨4143,by decide⟩) (atomRight ⟨4143,by decide⟩) := by
  have hs : atomSpan ⟨4143,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4143,by decide⟩ = (⟨133079751,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4143,by decide⟩ = (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4143_0_0j0
  · exact n4143_0_0j1
  · exact n4143_0_0j2
  · exact n4143_0_0j3
  · exact n4143_0_0j4
  · exact n4143_0_0j5
  · exact n4143_0_0j6
  · exact n4143_0_0j7
  · exact n4143_0_0j8
  · exact n4143_0_0j9
  · exact n4143_0_0j10
private theorem n4144_0_0j0 : SpanFeatureComponent (atomOwner ⟨4144,by decide⟩) 126 (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) (⟨56144033,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4144_0_0v (by simp) n4144_0_0t0
private theorem n4144_0_0j1 : SpanFeatureComponent (atomOwner ⟨4144,by decide⟩) 126 (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) (⟨56144033,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4144_0_0v (by simp) n4144_0_0t1
private theorem n4144_0_0j2 : SpanFeatureComponent (atomOwner ⟨4144,by decide⟩) 126 (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) (⟨56144033,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4144_0_0v (by simp) n4144_0_0t2
private theorem n4144_0_0j3 : SpanFeatureComponent (atomOwner ⟨4144,by decide⟩) 126 (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) (⟨56144033,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4144_0_0v (by simp) n4144_0_0t3
private theorem n4144_0_0j5 : SpanFeatureComponent (atomOwner ⟨4144,by decide⟩) 126 (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) (⟨56144033,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4144_0_0v (by simp) n4144_0_0t5
private theorem n4144_0_0j6 : SpanFeatureComponent (atomOwner ⟨4144,by decide⟩) 126 (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) (⟨56144033,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4144_0_0v (fun _ => activeSpan126) n4144_0_0t6
private theorem n4144_0_0j7 : SpanFeatureComponent (atomOwner ⟨4144,by decide⟩) 126 (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) (⟨56144033,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4144_0_0v (by simp) n4144_0_0t7
private theorem n4144_0_0j8 : SpanFeatureComponent (atomOwner ⟨4144,by decide⟩) 126 (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) (⟨56144033,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4144_0_0v (by simp) n4144_0_0t8
private theorem n4144_0_0j9 : SpanFeatureComponent (atomOwner ⟨4144,by decide⟩) 126 (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) (⟨56144033,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4144_0_0v (by simp) n4144_0_0t9
private theorem n4144_0_0j4 : SpanFeatureComponent (atomOwner ⟨4144,by decide⟩) 126 (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) (⟨56144033,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4144_valid endpointValue4145_valid endpointPass4144_4
private theorem n4144_0_0j10 : SpanFeatureComponent (atomOwner ⟨4144,by decide⟩) 126 (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) (⟨56144033,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4144_valid endpointValue4145_valid endpointPass4144_10
theorem atomReplay4144 : Numerics.SpanFeatureBounds (atomOwner ⟨4144,by decide⟩) (atomSpan ⟨4144,by decide⟩) (atomLeft ⟨4144,by decide⟩) (atomRight ⟨4144,by decide⟩) := by
  have hs : atomSpan ⟨4144,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4144,by decide⟩ = (⟨28745486297,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4144,by decide⟩ = (⟨56144033,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4144_0_0j0
  · exact n4144_0_0j1
  · exact n4144_0_0j2
  · exact n4144_0_0j3
  · exact n4144_0_0j4
  · exact n4144_0_0j5
  · exact n4144_0_0j6
  · exact n4144_0_0j7
  · exact n4144_0_0j8
  · exact n4144_0_0j9
  · exact n4144_0_0j10
private theorem n4145_0_0j0 : SpanFeatureComponent (atomOwner ⟨4145,by decide⟩) 126 (⟨56144033,88473600,by decide,by decide⟩ : ℚ) (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4145_0_0v (by simp) n4145_0_0t0
private theorem n4145_0_0j1 : SpanFeatureComponent (atomOwner ⟨4145,by decide⟩) 126 (⟨56144033,88473600,by decide,by decide⟩ : ℚ) (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4145_0_0v (by simp) n4145_0_0t1
private theorem n4145_0_0j2 : SpanFeatureComponent (atomOwner ⟨4145,by decide⟩) 126 (⟨56144033,88473600,by decide,by decide⟩ : ℚ) (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4145_0_0v (by simp) n4145_0_0t2
private theorem n4145_0_0j3 : SpanFeatureComponent (atomOwner ⟨4145,by decide⟩) 126 (⟨56144033,88473600,by decide,by decide⟩ : ℚ) (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4145_0_0v (by simp) n4145_0_0t3
private theorem n4145_0_0j5 : SpanFeatureComponent (atomOwner ⟨4145,by decide⟩) 126 (⟨56144033,88473600,by decide,by decide⟩ : ℚ) (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4145_0_0v (by simp) n4145_0_0t5
private theorem n4145_0_0j6 : SpanFeatureComponent (atomOwner ⟨4145,by decide⟩) 126 (⟨56144033,88473600,by decide,by decide⟩ : ℚ) (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4145_0_0v (fun _ => activeSpan126) n4145_0_0t6
private theorem n4145_0_0j7 : SpanFeatureComponent (atomOwner ⟨4145,by decide⟩) 126 (⟨56144033,88473600,by decide,by decide⟩ : ℚ) (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4145_0_0v (by simp) n4145_0_0t7
private theorem n4145_0_0j8 : SpanFeatureComponent (atomOwner ⟨4145,by decide⟩) 126 (⟨56144033,88473600,by decide,by decide⟩ : ℚ) (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4145_0_0v (by simp) n4145_0_0t8
private theorem n4145_0_0j9 : SpanFeatureComponent (atomOwner ⟨4145,by decide⟩) 126 (⟨56144033,88473600,by decide,by decide⟩ : ℚ) (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4145_0_0v (by simp) n4145_0_0t9
private theorem n4145_0_0j4 : SpanFeatureComponent (atomOwner ⟨4145,by decide⟩) 126 (⟨56144033,88473600,by decide,by decide⟩ : ℚ) (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4145_valid endpointValue4146_valid endpointPass4145_4
private theorem n4145_0_0j10 : SpanFeatureComponent (atomOwner ⟨4145,by decide⟩) 126 (⟨56144033,88473600,by decide,by decide⟩ : ℚ) (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4145_valid endpointValue4146_valid endpointPass4145_10
theorem atomReplay4145 : Numerics.SpanFeatureBounds (atomOwner ⟨4145,by decide⟩) (atomSpan ⟨4145,by decide⟩) (atomLeft ⟨4145,by decide⟩) (atomRight ⟨4145,by decide⟩) := by
  have hs : atomSpan ⟨4145,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4145,by decide⟩ = (⟨56144033,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4145,by decide⟩ = (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4145_0_0j0
  · exact n4145_0_0j1
  · exact n4145_0_0j2
  · exact n4145_0_0j3
  · exact n4145_0_0j4
  · exact n4145_0_0j5
  · exact n4145_0_0j6
  · exact n4145_0_0j7
  · exact n4145_0_0j8
  · exact n4145_0_0j9
  · exact n4145_0_0j10
private theorem n4146_0_0j0 : SpanFeatureComponent (atomOwner ⟨4146,by decide⟩) 126 (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4146_0_0v (by simp) n4146_0_0t0
private theorem n4146_0_0j1 : SpanFeatureComponent (atomOwner ⟨4146,by decide⟩) 126 (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4146_0_0v (by simp) n4146_0_0t1
private theorem n4146_0_0j2 : SpanFeatureComponent (atomOwner ⟨4146,by decide⟩) 126 (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4146_0_0v (by simp) n4146_0_0t2
private theorem n4146_0_0j3 : SpanFeatureComponent (atomOwner ⟨4146,by decide⟩) 126 (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4146_0_0v (by simp) n4146_0_0t3
private theorem n4146_0_0j5 : SpanFeatureComponent (atomOwner ⟨4146,by decide⟩) 126 (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4146_0_0v (by simp) n4146_0_0t5
private theorem n4146_0_0j6 : SpanFeatureComponent (atomOwner ⟨4146,by decide⟩) 126 (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4146_0_0v (fun _ => activeSpan126) n4146_0_0t6
private theorem n4146_0_0j7 : SpanFeatureComponent (atomOwner ⟨4146,by decide⟩) 126 (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4146_0_0v (by simp) n4146_0_0t7
private theorem n4146_0_0j8 : SpanFeatureComponent (atomOwner ⟨4146,by decide⟩) 126 (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4146_0_0v (by simp) n4146_0_0t8
private theorem n4146_0_0j9 : SpanFeatureComponent (atomOwner ⟨4146,by decide⟩) 126 (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4146_0_0v (by simp) n4146_0_0t9
private theorem n4146_0_0j4 : SpanFeatureComponent (atomOwner ⟨4146,by decide⟩) 126 (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4146_valid endpointValue4147_valid endpointPass4146_4
private theorem n4146_0_0j10 : SpanFeatureComponent (atomOwner ⟨4146,by decide⟩) 126 (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4146_valid endpointValue4147_valid endpointPass4146_10
theorem atomReplay4146 : Numerics.SpanFeatureBounds (atomOwner ⟨4146,by decide⟩) (atomSpan ⟨4146,by decide⟩) (atomLeft ⟨4146,by decide⟩) (atomRight ⟨4146,by decide⟩) := by
  have hs : atomSpan ⟨4146,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4146,by decide⟩ = (⟨1064666741,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4146,by decide⟩ = (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4146_0_0j0
  · exact n4146_0_0j1
  · exact n4146_0_0j2
  · exact n4146_0_0j3
  · exact n4146_0_0j4
  · exact n4146_0_0j5
  · exact n4146_0_0j6
  · exact n4146_0_0j7
  · exact n4146_0_0j8
  · exact n4146_0_0j9
  · exact n4146_0_0j10
private theorem n4147_0_0j0 : SpanFeatureComponent (atomOwner ⟨4147,by decide⟩) 126 (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4147_0_0v (by simp) n4147_0_0t0
private theorem n4147_0_0j1 : SpanFeatureComponent (atomOwner ⟨4147,by decide⟩) 126 (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4147_0_0v (by simp) n4147_0_0t1
private theorem n4147_0_0j2 : SpanFeatureComponent (atomOwner ⟨4147,by decide⟩) 126 (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4147_0_0v (by simp) n4147_0_0t2
private theorem n4147_0_0j3 : SpanFeatureComponent (atomOwner ⟨4147,by decide⟩) 126 (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4147_0_0v (by simp) n4147_0_0t3
private theorem n4147_0_0j5 : SpanFeatureComponent (atomOwner ⟨4147,by decide⟩) 126 (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4147_0_0v (by simp) n4147_0_0t5
private theorem n4147_0_0j6 : SpanFeatureComponent (atomOwner ⟨4147,by decide⟩) 126 (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4147_0_0v (fun _ => activeSpan126) n4147_0_0t6
private theorem n4147_0_0j7 : SpanFeatureComponent (atomOwner ⟨4147,by decide⟩) 126 (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4147_0_0v (by simp) n4147_0_0t7
private theorem n4147_0_0j8 : SpanFeatureComponent (atomOwner ⟨4147,by decide⟩) 126 (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4147_0_0v (by simp) n4147_0_0t8
private theorem n4147_0_0j9 : SpanFeatureComponent (atomOwner ⟨4147,by decide⟩) 126 (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4147_0_0v (by simp) n4147_0_0t9
private theorem n4147_0_0j4 : SpanFeatureComponent (atomOwner ⟨4147,by decide⟩) 126 (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4147_valid endpointValue4148_valid endpointPass4147_4
private theorem n4147_0_0j10 : SpanFeatureComponent (atomOwner ⟨4147,by decide⟩) 126 (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4147_valid endpointValue4148_valid endpointPass4147_10
theorem atomReplay4147 : Numerics.SpanFeatureBounds (atomOwner ⟨4147,by decide⟩) (atomSpan ⟨4147,by decide⟩) (atomLeft ⟨4147,by decide⟩) (atomRight ⟨4147,by decide⟩) := by
  have hs : atomSpan ⟨4147,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4147,by decide⟩ = (⟨3593282203,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4147,by decide⟩ = (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4147_0_0j0
  · exact n4147_0_0j1
  · exact n4147_0_0j2
  · exact n4147_0_0j3
  · exact n4147_0_0j4
  · exact n4147_0_0j5
  · exact n4147_0_0j6
  · exact n4147_0_0j7
  · exact n4147_0_0j8
  · exact n4147_0_0j9
  · exact n4147_0_0j10
private theorem n4148_0_0j0 : SpanFeatureComponent (atomOwner ⟨4148,by decide⟩) 126 (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) (⟨16635859,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4148_0_0v (by simp) n4148_0_0t0
private theorem n4148_0_0j1 : SpanFeatureComponent (atomOwner ⟨4148,by decide⟩) 126 (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) (⟨16635859,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4148_0_0v (by simp) n4148_0_0t1
private theorem n4148_0_0j2 : SpanFeatureComponent (atomOwner ⟨4148,by decide⟩) 126 (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) (⟨16635859,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4148_0_0v (by simp) n4148_0_0t2
private theorem n4148_0_0j3 : SpanFeatureComponent (atomOwner ⟨4148,by decide⟩) 126 (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) (⟨16635859,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4148_0_0v (by simp) n4148_0_0t3
private theorem n4148_0_0j5 : SpanFeatureComponent (atomOwner ⟨4148,by decide⟩) 126 (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) (⟨16635859,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4148_0_0v (by simp) n4148_0_0t5
private theorem n4148_0_0j6 : SpanFeatureComponent (atomOwner ⟨4148,by decide⟩) 126 (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) (⟨16635859,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4148_0_0v (fun _ => activeSpan126) n4148_0_0t6
private theorem n4148_0_0j7 : SpanFeatureComponent (atomOwner ⟨4148,by decide⟩) 126 (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) (⟨16635859,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4148_0_0v (by simp) n4148_0_0t7
private theorem n4148_0_0j8 : SpanFeatureComponent (atomOwner ⟨4148,by decide⟩) 126 (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) (⟨16635859,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4148_0_0v (by simp) n4148_0_0t8
private theorem n4148_0_0j9 : SpanFeatureComponent (atomOwner ⟨4148,by decide⟩) 126 (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) (⟨16635859,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4148_0_0v (by simp) n4148_0_0t9
private theorem n4148_0_0j4 : SpanFeatureComponent (atomOwner ⟨4148,by decide⟩) 126 (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) (⟨16635859,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4148_valid endpointValue4149_valid endpointPass4148_4
private theorem n4148_0_0j10 : SpanFeatureComponent (atomOwner ⟨4148,by decide⟩) 126 (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) (⟨16635859,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4148_valid endpointValue4149_valid endpointPass4148_10
theorem atomReplay4148 : Numerics.SpanFeatureBounds (atomOwner ⟨4148,by decide⟩) (atomSpan ⟨4148,by decide⟩) (atomLeft ⟨4148,by decide⟩) (atomRight ⟨4148,by decide⟩) := by
  have hs : atomSpan ⟨4148,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4148,by decide⟩ = (⟨28746511741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4148,by decide⟩ = (⟨16635859,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4148_0_0j0
  · exact n4148_0_0j1
  · exact n4148_0_0j2
  · exact n4148_0_0j3
  · exact n4148_0_0j4
  · exact n4148_0_0j5
  · exact n4148_0_0j6
  · exact n4148_0_0j7
  · exact n4148_0_0j8
  · exact n4148_0_0j9
  · exact n4148_0_0j10
private theorem n4149_0_0j0 : SpanFeatureComponent (atomOwner ⟨4149,by decide⟩) 126 (⟨16635859,26214400,by decide,by decide⟩ : ℚ) (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4149_0_0v (by simp) n4149_0_0t0
private theorem n4149_0_0j1 : SpanFeatureComponent (atomOwner ⟨4149,by decide⟩) 126 (⟨16635859,26214400,by decide,by decide⟩ : ℚ) (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4149_0_0v (by simp) n4149_0_0t1
private theorem n4149_0_0j2 : SpanFeatureComponent (atomOwner ⟨4149,by decide⟩) 126 (⟨16635859,26214400,by decide,by decide⟩ : ℚ) (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4149_0_0v (by simp) n4149_0_0t2
private theorem n4149_0_0j3 : SpanFeatureComponent (atomOwner ⟨4149,by decide⟩) 126 (⟨16635859,26214400,by decide,by decide⟩ : ℚ) (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4149_0_0v (by simp) n4149_0_0t3
private theorem n4149_0_0j5 : SpanFeatureComponent (atomOwner ⟨4149,by decide⟩) 126 (⟨16635859,26214400,by decide,by decide⟩ : ℚ) (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4149_0_0v (by simp) n4149_0_0t5
private theorem n4149_0_0j6 : SpanFeatureComponent (atomOwner ⟨4149,by decide⟩) 126 (⟨16635859,26214400,by decide,by decide⟩ : ℚ) (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4149_0_0v (fun _ => activeSpan126) n4149_0_0t6
private theorem n4149_0_0j7 : SpanFeatureComponent (atomOwner ⟨4149,by decide⟩) 126 (⟨16635859,26214400,by decide,by decide⟩ : ℚ) (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4149_0_0v (by simp) n4149_0_0t7
private theorem n4149_0_0j8 : SpanFeatureComponent (atomOwner ⟨4149,by decide⟩) 126 (⟨16635859,26214400,by decide,by decide⟩ : ℚ) (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4149_0_0v (by simp) n4149_0_0t8
private theorem n4149_0_0j9 : SpanFeatureComponent (atomOwner ⟨4149,by decide⟩) 126 (⟨16635859,26214400,by decide,by decide⟩ : ℚ) (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4149_0_0v (by simp) n4149_0_0t9
private theorem n4149_0_0j4 : SpanFeatureComponent (atomOwner ⟨4149,by decide⟩) 126 (⟨16635859,26214400,by decide,by decide⟩ : ℚ) (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4149_valid endpointValue4150_valid endpointPass4149_4
private theorem n4149_0_0j10 : SpanFeatureComponent (atomOwner ⟨4149,by decide⟩) 126 (⟨16635859,26214400,by decide,by decide⟩ : ℚ) (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4149_valid endpointValue4150_valid endpointPass4149_10
theorem atomReplay4149 : Numerics.SpanFeatureBounds (atomOwner ⟨4149,by decide⟩) (atomSpan ⟨4149,by decide⟩) (atomLeft ⟨4149,by decide⟩) (atomRight ⟨4149,by decide⟩) := by
  have hs : atomSpan ⟨4149,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4149,by decide⟩ = (⟨16635859,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4149,by decide⟩ = (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4149_0_0j0
  · exact n4149_0_0j1
  · exact n4149_0_0j2
  · exact n4149_0_0j3
  · exact n4149_0_0j4
  · exact n4149_0_0j5
  · exact n4149_0_0j6
  · exact n4149_0_0j7
  · exact n4149_0_0j8
  · exact n4149_0_0j9
  · exact n4149_0_0j10
private theorem n4150_0_0j0 : SpanFeatureComponent (atomOwner ⟨4150,by decide⟩) 126 (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4150_0_0v (by simp) n4150_0_0t0
private theorem n4150_0_0j1 : SpanFeatureComponent (atomOwner ⟨4150,by decide⟩) 126 (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4150_0_0v (by simp) n4150_0_0t1
private theorem n4150_0_0j2 : SpanFeatureComponent (atomOwner ⟨4150,by decide⟩) 126 (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4150_0_0v (by simp) n4150_0_0t2
private theorem n4150_0_0j3 : SpanFeatureComponent (atomOwner ⟨4150,by decide⟩) 126 (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4150_0_0v (by simp) n4150_0_0t3
private theorem n4150_0_0j5 : SpanFeatureComponent (atomOwner ⟨4150,by decide⟩) 126 (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4150_0_0v (by simp) n4150_0_0t5
private theorem n4150_0_0j6 : SpanFeatureComponent (atomOwner ⟨4150,by decide⟩) 126 (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4150_0_0v (fun _ => activeSpan126) n4150_0_0t6
private theorem n4150_0_0j7 : SpanFeatureComponent (atomOwner ⟨4150,by decide⟩) 126 (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4150_0_0v (by simp) n4150_0_0t7
private theorem n4150_0_0j8 : SpanFeatureComponent (atomOwner ⟨4150,by decide⟩) 126 (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4150_0_0v (by simp) n4150_0_0t8
private theorem n4150_0_0j9 : SpanFeatureComponent (atomOwner ⟨4150,by decide⟩) 126 (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4150_0_0v (by simp) n4150_0_0t9
private theorem n4150_0_0j4 : SpanFeatureComponent (atomOwner ⟨4150,by decide⟩) 126 (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4150_valid endpointValue4151_valid endpointPass4150_4
private theorem n4150_0_0j10 : SpanFeatureComponent (atomOwner ⟨4150,by decide⟩) 126 (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4150_valid endpointValue4151_valid endpointPass4150_10
theorem atomReplay4150 : Numerics.SpanFeatureBounds (atomOwner ⟨4150,by decide⟩) (atomSpan ⟨4150,by decide⟩) (atomLeft ⟨4150,by decide⟩) (atomRight ⟨4150,by decide⟩) := by
  have hs : atomSpan ⟨4150,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4150,by decide⟩ = (⟨28747015451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4150,by decide⟩ = (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4150_0_0j0
  · exact n4150_0_0j1
  · exact n4150_0_0j2
  · exact n4150_0_0j3
  · exact n4150_0_0j4
  · exact n4150_0_0j5
  · exact n4150_0_0j6
  · exact n4150_0_0j7
  · exact n4150_0_0j8
  · exact n4150_0_0j9
  · exact n4150_0_0j10
private theorem n4151_0_0j0 : SpanFeatureComponent (atomOwner ⟨4151,by decide⟩) 126 (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4151_0_0v (by simp) n4151_0_0t0
private theorem n4151_0_0j1 : SpanFeatureComponent (atomOwner ⟨4151,by decide⟩) 126 (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4151_0_0v (by simp) n4151_0_0t1
private theorem n4151_0_0j2 : SpanFeatureComponent (atomOwner ⟨4151,by decide⟩) 126 (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4151_0_0v (by simp) n4151_0_0t2
private theorem n4151_0_0j3 : SpanFeatureComponent (atomOwner ⟨4151,by decide⟩) 126 (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4151_0_0v (by simp) n4151_0_0t3
private theorem n4151_0_0j5 : SpanFeatureComponent (atomOwner ⟨4151,by decide⟩) 126 (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4151_0_0v (by simp) n4151_0_0t5
private theorem n4151_0_0j6 : SpanFeatureComponent (atomOwner ⟨4151,by decide⟩) 126 (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4151_0_0v (fun _ => activeSpan126) n4151_0_0t6
private theorem n4151_0_0j7 : SpanFeatureComponent (atomOwner ⟨4151,by decide⟩) 126 (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4151_0_0v (by simp) n4151_0_0t7
private theorem n4151_0_0j8 : SpanFeatureComponent (atomOwner ⟨4151,by decide⟩) 126 (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4151_0_0v (by simp) n4151_0_0t8
private theorem n4151_0_0j9 : SpanFeatureComponent (atomOwner ⟨4151,by decide⟩) 126 (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4151_0_0v (by simp) n4151_0_0t9
private theorem n4151_0_0j4 : SpanFeatureComponent (atomOwner ⟨4151,by decide⟩) 126 (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4151_valid endpointValue4152_valid endpointPass4151_4
private theorem n4151_0_0j10 : SpanFeatureComponent (atomOwner ⟨4151,by decide⟩) 126 (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4151_valid endpointValue4152_valid endpointPass4151_10
theorem atomReplay4151 : Numerics.SpanFeatureBounds (atomOwner ⟨4151,by decide⟩) (atomSpan ⟨4151,by decide⟩) (atomLeft ⟨4151,by decide⟩) (atomRight ⟨4151,by decide⟩) := by
  have hs : atomSpan ⟨4151,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4151,by decide⟩ = (⟨3593408129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4151,by decide⟩ = (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4151_0_0j0
  · exact n4151_0_0j1
  · exact n4151_0_0j2
  · exact n4151_0_0j3
  · exact n4151_0_0j4
  · exact n4151_0_0j5
  · exact n4151_0_0j6
  · exact n4151_0_0j7
  · exact n4151_0_0j8
  · exact n4151_0_0j9
  · exact n4151_0_0j10
private theorem n4152_0_0j0 : SpanFeatureComponent (atomOwner ⟨4152,by decide⟩) 126 (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) (⟨3427,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4152_0_0v (by simp) n4152_0_0t0
private theorem n4152_0_0j1 : SpanFeatureComponent (atomOwner ⟨4152,by decide⟩) 126 (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) (⟨3427,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4152_0_0v (by simp) n4152_0_0t1
private theorem n4152_0_0j2 : SpanFeatureComponent (atomOwner ⟨4152,by decide⟩) 126 (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) (⟨3427,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4152_0_0v (by simp) n4152_0_0t2
private theorem n4152_0_0j3 : SpanFeatureComponent (atomOwner ⟨4152,by decide⟩) 126 (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) (⟨3427,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4152_0_0v (by simp) n4152_0_0t3
private theorem n4152_0_0j5 : SpanFeatureComponent (atomOwner ⟨4152,by decide⟩) 126 (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) (⟨3427,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4152_0_0v (by simp) n4152_0_0t5
private theorem n4152_0_0j6 : SpanFeatureComponent (atomOwner ⟨4152,by decide⟩) 126 (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) (⟨3427,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4152_0_0v (fun _ => activeSpan126) n4152_0_0t6
private theorem n4152_0_0j7 : SpanFeatureComponent (atomOwner ⟨4152,by decide⟩) 126 (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) (⟨3427,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4152_0_0v (by simp) n4152_0_0t7
private theorem n4152_0_0j8 : SpanFeatureComponent (atomOwner ⟨4152,by decide⟩) 126 (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) (⟨3427,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4152_0_0v (by simp) n4152_0_0t8
private theorem n4152_0_0j9 : SpanFeatureComponent (atomOwner ⟨4152,by decide⟩) 126 (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) (⟨3427,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4152_0_0v (by simp) n4152_0_0t9
private theorem n4152_0_0j4 : SpanFeatureComponent (atomOwner ⟨4152,by decide⟩) 126 (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) (⟨3427,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4152_valid endpointValue4153_valid endpointPass4152_4
private theorem n4152_0_0j10 : SpanFeatureComponent (atomOwner ⟨4152,by decide⟩) 126 (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) (⟨3427,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4152_valid endpointValue4153_valid endpointPass4152_10
theorem atomReplay4152 : Numerics.SpanFeatureBounds (atomOwner ⟨4152,by decide⟩) (atomSpan ⟨4152,by decide⟩) (atomLeft ⟨4152,by decide⟩) (atomRight ⟨4152,by decide⟩) := by
  have hs : atomSpan ⟨4152,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4152,by decide⟩ = (⟨1064722707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4152,by decide⟩ = (⟨3427,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4152_0_0j0
  · exact n4152_0_0j1
  · exact n4152_0_0j2
  · exact n4152_0_0j3
  · exact n4152_0_0j4
  · exact n4152_0_0j5
  · exact n4152_0_0j6
  · exact n4152_0_0j7
  · exact n4152_0_0j8
  · exact n4152_0_0j9
  · exact n4152_0_0j10
private theorem n4153_0_0j0 : SpanFeatureComponent (atomOwner ⟨4153,by decide⟩) 126 (⟨3427,5400,by decide,by decide⟩ : ℚ) (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4153_0_0v (by simp) n4153_0_0t0
private theorem n4153_0_0j1 : SpanFeatureComponent (atomOwner ⟨4153,by decide⟩) 126 (⟨3427,5400,by decide,by decide⟩ : ℚ) (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4153_0_0v (by simp) n4153_0_0t1
private theorem n4153_0_0j2 : SpanFeatureComponent (atomOwner ⟨4153,by decide⟩) 126 (⟨3427,5400,by decide,by decide⟩ : ℚ) (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4153_0_0v (by simp) n4153_0_0t2
private theorem n4153_0_0j3 : SpanFeatureComponent (atomOwner ⟨4153,by decide⟩) 126 (⟨3427,5400,by decide,by decide⟩ : ℚ) (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4153_0_0v (by simp) n4153_0_0t3
private theorem n4153_0_0j5 : SpanFeatureComponent (atomOwner ⟨4153,by decide⟩) 126 (⟨3427,5400,by decide,by decide⟩ : ℚ) (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4153_0_0v (by simp) n4153_0_0t5
private theorem n4153_0_0j6 : SpanFeatureComponent (atomOwner ⟨4153,by decide⟩) 126 (⟨3427,5400,by decide,by decide⟩ : ℚ) (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4153_0_0v (fun _ => activeSpan126) n4153_0_0t6
private theorem n4153_0_0j7 : SpanFeatureComponent (atomOwner ⟨4153,by decide⟩) 126 (⟨3427,5400,by decide,by decide⟩ : ℚ) (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4153_0_0v (by simp) n4153_0_0t7
private theorem n4153_0_0j8 : SpanFeatureComponent (atomOwner ⟨4153,by decide⟩) 126 (⟨3427,5400,by decide,by decide⟩ : ℚ) (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4153_0_0v (by simp) n4153_0_0t8
private theorem n4153_0_0j9 : SpanFeatureComponent (atomOwner ⟨4153,by decide⟩) 126 (⟨3427,5400,by decide,by decide⟩ : ℚ) (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4153_0_0v (by simp) n4153_0_0t9
private theorem n4153_0_0j4 : SpanFeatureComponent (atomOwner ⟨4153,by decide⟩) 126 (⟨3427,5400,by decide,by decide⟩ : ℚ) (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4153_valid endpointValue4154_valid endpointPass4153_4
private theorem n4153_0_0j10 : SpanFeatureComponent (atomOwner ⟨4153,by decide⟩) 126 (⟨3427,5400,by decide,by decide⟩ : ℚ) (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4153_valid endpointValue4154_valid endpointPass4153_10
theorem atomReplay4153 : Numerics.SpanFeatureBounds (atomOwner ⟨4153,by decide⟩) (atomSpan ⟨4153,by decide⟩) (atomLeft ⟨4153,by decide⟩) (atomRight ⟨4153,by decide⟩) := by
  have hs : atomSpan ⟨4153,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4153,by decide⟩ = (⟨3427,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4153,by decide⟩ = (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4153_0_0j0
  · exact n4153_0_0j1
  · exact n4153_0_0j2
  · exact n4153_0_0j3
  · exact n4153_0_0j4
  · exact n4153_0_0j5
  · exact n4153_0_0j6
  · exact n4153_0_0j7
  · exact n4153_0_0j8
  · exact n4153_0_0j9
  · exact n4153_0_0j10
private theorem n4154_0_0j0 : SpanFeatureComponent (atomOwner ⟨4154,by decide⟩) 126 (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) (⟨133093741,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4154_0_0v (by simp) n4154_0_0t0
private theorem n4154_0_0j1 : SpanFeatureComponent (atomOwner ⟨4154,by decide⟩) 126 (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) (⟨133093741,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4154_0_0v (by simp) n4154_0_0t1
private theorem n4154_0_0j2 : SpanFeatureComponent (atomOwner ⟨4154,by decide⟩) 126 (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) (⟨133093741,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4154_0_0v (by simp) n4154_0_0t2
private theorem n4154_0_0j3 : SpanFeatureComponent (atomOwner ⟨4154,by decide⟩) 126 (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) (⟨133093741,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4154_0_0v (by simp) n4154_0_0t3
private theorem n4154_0_0j5 : SpanFeatureComponent (atomOwner ⟨4154,by decide⟩) 126 (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) (⟨133093741,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4154_0_0v (by simp) n4154_0_0t5
private theorem n4154_0_0j6 : SpanFeatureComponent (atomOwner ⟨4154,by decide⟩) 126 (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) (⟨133093741,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4154_0_0v (fun _ => activeSpan126) n4154_0_0t6
private theorem n4154_0_0j7 : SpanFeatureComponent (atomOwner ⟨4154,by decide⟩) 126 (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) (⟨133093741,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4154_0_0v (by simp) n4154_0_0t7
private theorem n4154_0_0j8 : SpanFeatureComponent (atomOwner ⟨4154,by decide⟩) 126 (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) (⟨133093741,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4154_0_0v (by simp) n4154_0_0t8
private theorem n4154_0_0j9 : SpanFeatureComponent (atomOwner ⟨4154,by decide⟩) 126 (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) (⟨133093741,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4154_0_0v (by simp) n4154_0_0t9
private theorem n4154_0_0j4 : SpanFeatureComponent (atomOwner ⟨4154,by decide⟩) 126 (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) (⟨133093741,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4154_valid endpointValue4155_valid endpointPass4154_4
private theorem n4154_0_0j10 : SpanFeatureComponent (atomOwner ⟨4154,by decide⟩) 126 (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) (⟨133093741,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4154_valid endpointValue4155_valid endpointPass4154_10
theorem atomReplay4154 : Numerics.SpanFeatureBounds (atomOwner ⟨4154,by decide⟩) (atomSpan ⟨4154,by decide⟩) (atomLeft ⟨4154,by decide⟩) (atomRight ⟨4154,by decide⟩) := by
  have hs : atomSpan ⟨4154,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4154,by decide⟩ = (⟨28748004607,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4154,by decide⟩ = (⟨133093741,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4154_0_0j0
  · exact n4154_0_0j1
  · exact n4154_0_0j2
  · exact n4154_0_0j3
  · exact n4154_0_0j4
  · exact n4154_0_0j5
  · exact n4154_0_0j6
  · exact n4154_0_0j7
  · exact n4154_0_0j8
  · exact n4154_0_0j9
  · exact n4154_0_0j10
private theorem n4155_0_0j0 : SpanFeatureComponent (atomOwner ⟨4155,by decide⟩) 126 (⟨133093741,209715200,by decide,by decide⟩ : ℚ) (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4155_0_0v (by simp) n4155_0_0t0
private theorem n4155_0_0j1 : SpanFeatureComponent (atomOwner ⟨4155,by decide⟩) 126 (⟨133093741,209715200,by decide,by decide⟩ : ℚ) (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4155_0_0v (by simp) n4155_0_0t1
private theorem n4155_0_0j2 : SpanFeatureComponent (atomOwner ⟨4155,by decide⟩) 126 (⟨133093741,209715200,by decide,by decide⟩ : ℚ) (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4155_0_0v (by simp) n4155_0_0t2
private theorem n4155_0_0j3 : SpanFeatureComponent (atomOwner ⟨4155,by decide⟩) 126 (⟨133093741,209715200,by decide,by decide⟩ : ℚ) (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4155_0_0v (by simp) n4155_0_0t3
private theorem n4155_0_0j5 : SpanFeatureComponent (atomOwner ⟨4155,by decide⟩) 126 (⟨133093741,209715200,by decide,by decide⟩ : ℚ) (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4155_0_0v (by simp) n4155_0_0t5
private theorem n4155_0_0j6 : SpanFeatureComponent (atomOwner ⟨4155,by decide⟩) 126 (⟨133093741,209715200,by decide,by decide⟩ : ℚ) (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4155_0_0v (fun _ => activeSpan126) n4155_0_0t6
private theorem n4155_0_0j7 : SpanFeatureComponent (atomOwner ⟨4155,by decide⟩) 126 (⟨133093741,209715200,by decide,by decide⟩ : ℚ) (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4155_0_0v (by simp) n4155_0_0t7
private theorem n4155_0_0j8 : SpanFeatureComponent (atomOwner ⟨4155,by decide⟩) 126 (⟨133093741,209715200,by decide,by decide⟩ : ℚ) (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4155_0_0v (by simp) n4155_0_0t8
private theorem n4155_0_0j9 : SpanFeatureComponent (atomOwner ⟨4155,by decide⟩) 126 (⟨133093741,209715200,by decide,by decide⟩ : ℚ) (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4155_0_0v (by simp) n4155_0_0t9
private theorem n4155_0_0j4 : SpanFeatureComponent (atomOwner ⟨4155,by decide⟩) 126 (⟨133093741,209715200,by decide,by decide⟩ : ℚ) (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4155_valid endpointValue4156_valid endpointPass4155_4
private theorem n4155_0_0j10 : SpanFeatureComponent (atomOwner ⟨4155,by decide⟩) 126 (⟨133093741,209715200,by decide,by decide⟩ : ℚ) (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4155_valid endpointValue4156_valid endpointPass4155_10
theorem atomReplay4155 : Numerics.SpanFeatureBounds (atomOwner ⟨4155,by decide⟩) (atomSpan ⟨4155,by decide⟩) (atomLeft ⟨4155,by decide⟩) (atomRight ⟨4155,by decide⟩) := by
  have hs : atomSpan ⟨4155,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4155,by decide⟩ = (⟨133093741,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4155,by decide⟩ = (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4155_0_0j0
  · exact n4155_0_0j1
  · exact n4155_0_0j2
  · exact n4155_0_0j3
  · exact n4155_0_0j4
  · exact n4155_0_0j5
  · exact n4155_0_0j6
  · exact n4155_0_0j7
  · exact n4155_0_0j8
  · exact n4155_0_0j9
  · exact n4155_0_0j10
private theorem n4156_0_0j0 : SpanFeatureComponent (atomOwner ⟨4156,by decide⟩) 126 (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) (⟨449198911,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4156_0_0v (by simp) n4156_0_0t0
private theorem n4156_0_0j1 : SpanFeatureComponent (atomOwner ⟨4156,by decide⟩) 126 (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) (⟨449198911,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4156_0_0v (by simp) n4156_0_0t1
private theorem n4156_0_0j2 : SpanFeatureComponent (atomOwner ⟨4156,by decide⟩) 126 (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) (⟨449198911,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4156_0_0v (by simp) n4156_0_0t2
private theorem n4156_0_0j3 : SpanFeatureComponent (atomOwner ⟨4156,by decide⟩) 126 (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) (⟨449198911,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4156_0_0v (by simp) n4156_0_0t3
private theorem n4156_0_0j5 : SpanFeatureComponent (atomOwner ⟨4156,by decide⟩) 126 (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) (⟨449198911,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4156_0_0v (by simp) n4156_0_0t5
private theorem n4156_0_0j6 : SpanFeatureComponent (atomOwner ⟨4156,by decide⟩) 126 (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) (⟨449198911,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4156_0_0v (fun _ => activeSpan126) n4156_0_0t6
private theorem n4156_0_0j7 : SpanFeatureComponent (atomOwner ⟨4156,by decide⟩) 126 (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) (⟨449198911,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4156_0_0v (by simp) n4156_0_0t7
private theorem n4156_0_0j8 : SpanFeatureComponent (atomOwner ⟨4156,by decide⟩) 126 (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) (⟨449198911,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4156_0_0v (by simp) n4156_0_0t8
private theorem n4156_0_0j9 : SpanFeatureComponent (atomOwner ⟨4156,by decide⟩) 126 (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) (⟨449198911,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4156_0_0v (by simp) n4156_0_0t9
private theorem n4156_0_0j4 : SpanFeatureComponent (atomOwner ⟨4156,by decide⟩) 126 (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) (⟨449198911,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4156_valid endpointValue4157_valid endpointPass4156_4
private theorem n4156_0_0j10 : SpanFeatureComponent (atomOwner ⟨4156,by decide⟩) 126 (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) (⟨449198911,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4156_valid endpointValue4157_valid endpointPass4156_10
theorem atomReplay4156 : Numerics.SpanFeatureBounds (atomOwner ⟨4156,by decide⟩) (atomSpan ⟨4156,by decide⟩) (atomLeft ⟨4156,by decide⟩) (atomRight ⟨4156,by decide⟩) := by
  have hs : atomSpan ⟨4156,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4156,by decide⟩ = (⟨28748489957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4156,by decide⟩ = (⟨449198911,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4156_0_0j0
  · exact n4156_0_0j1
  · exact n4156_0_0j2
  · exact n4156_0_0j3
  · exact n4156_0_0j4
  · exact n4156_0_0j5
  · exact n4156_0_0j6
  · exact n4156_0_0j7
  · exact n4156_0_0j8
  · exact n4156_0_0j9
  · exact n4156_0_0j10
private theorem n4157_0_0j0 : SpanFeatureComponent (atomOwner ⟨4157,by decide⟩) 126 (⟨449198911,707788800,by decide,by decide⟩ : ℚ) (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4157_0_0v (by simp) n4157_0_0t0
private theorem n4157_0_0j1 : SpanFeatureComponent (atomOwner ⟨4157,by decide⟩) 126 (⟨449198911,707788800,by decide,by decide⟩ : ℚ) (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4157_0_0v (by simp) n4157_0_0t1
private theorem n4157_0_0j2 : SpanFeatureComponent (atomOwner ⟨4157,by decide⟩) 126 (⟨449198911,707788800,by decide,by decide⟩ : ℚ) (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4157_0_0v (by simp) n4157_0_0t2
private theorem n4157_0_0j3 : SpanFeatureComponent (atomOwner ⟨4157,by decide⟩) 126 (⟨449198911,707788800,by decide,by decide⟩ : ℚ) (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4157_0_0v (by simp) n4157_0_0t3
private theorem n4157_0_0j5 : SpanFeatureComponent (atomOwner ⟨4157,by decide⟩) 126 (⟨449198911,707788800,by decide,by decide⟩ : ℚ) (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4157_0_0v (by simp) n4157_0_0t5
private theorem n4157_0_0j6 : SpanFeatureComponent (atomOwner ⟨4157,by decide⟩) 126 (⟨449198911,707788800,by decide,by decide⟩ : ℚ) (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4157_0_0v (fun _ => activeSpan126) n4157_0_0t6
private theorem n4157_0_0j7 : SpanFeatureComponent (atomOwner ⟨4157,by decide⟩) 126 (⟨449198911,707788800,by decide,by decide⟩ : ℚ) (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4157_0_0v (by simp) n4157_0_0t7
private theorem n4157_0_0j8 : SpanFeatureComponent (atomOwner ⟨4157,by decide⟩) 126 (⟨449198911,707788800,by decide,by decide⟩ : ℚ) (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4157_0_0v (by simp) n4157_0_0t8
private theorem n4157_0_0j9 : SpanFeatureComponent (atomOwner ⟨4157,by decide⟩) 126 (⟨449198911,707788800,by decide,by decide⟩ : ℚ) (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4157_0_0v (by simp) n4157_0_0t9
private theorem n4157_0_0j4 : SpanFeatureComponent (atomOwner ⟨4157,by decide⟩) 126 (⟨449198911,707788800,by decide,by decide⟩ : ℚ) (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4157_valid endpointValue4158_valid endpointPass4157_4
private theorem n4157_0_0j10 : SpanFeatureComponent (atomOwner ⟨4157,by decide⟩) 126 (⟨449198911,707788800,by decide,by decide⟩ : ℚ) (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4157_valid endpointValue4158_valid endpointPass4157_10
theorem atomReplay4157 : Numerics.SpanFeatureBounds (atomOwner ⟨4157,by decide⟩) (atomSpan ⟨4157,by decide⟩) (atomLeft ⟨4157,by decide⟩) (atomRight ⟨4157,by decide⟩) := by
  have hs : atomSpan ⟨4157,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4157,by decide⟩ = (⟨449198911,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4157,by decide⟩ = (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4157_0_0j0
  · exact n4157_0_0j1
  · exact n4157_0_0j2
  · exact n4157_0_0j3
  · exact n4157_0_0j4
  · exact n4157_0_0j5
  · exact n4157_0_0j6
  · exact n4157_0_0j7
  · exact n4157_0_0j8
  · exact n4157_0_0j9
  · exact n4157_0_0j10
private theorem n4158_0_0j0 : SpanFeatureComponent (atomOwner ⟨4158,by decide⟩) 126 (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4158_0_0v (by simp) n4158_0_0t0
private theorem n4158_0_0j1 : SpanFeatureComponent (atomOwner ⟨4158,by decide⟩) 126 (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4158_0_0v (by simp) n4158_0_0t1
private theorem n4158_0_0j2 : SpanFeatureComponent (atomOwner ⟨4158,by decide⟩) 126 (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4158_0_0v (by simp) n4158_0_0t2
private theorem n4158_0_0j3 : SpanFeatureComponent (atomOwner ⟨4158,by decide⟩) 126 (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4158_0_0v (by simp) n4158_0_0t3
private theorem n4158_0_0j5 : SpanFeatureComponent (atomOwner ⟨4158,by decide⟩) 126 (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4158_0_0v (by simp) n4158_0_0t5
private theorem n4158_0_0j6 : SpanFeatureComponent (atomOwner ⟨4158,by decide⟩) 126 (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4158_0_0v (fun _ => activeSpan126) n4158_0_0t6
private theorem n4158_0_0j7 : SpanFeatureComponent (atomOwner ⟨4158,by decide⟩) 126 (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4158_0_0v (by simp) n4158_0_0t7
private theorem n4158_0_0j8 : SpanFeatureComponent (atomOwner ⟨4158,by decide⟩) 126 (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4158_0_0v (by simp) n4158_0_0t8
private theorem n4158_0_0j9 : SpanFeatureComponent (atomOwner ⟨4158,by decide⟩) 126 (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4158_0_0v (by simp) n4158_0_0t9
private theorem n4158_0_0j4 : SpanFeatureComponent (atomOwner ⟨4158,by decide⟩) 126 (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4158_valid endpointValue4159_valid endpointPass4158_4
private theorem n4158_0_0j10 : SpanFeatureComponent (atomOwner ⟨4158,by decide⟩) 126 (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4158_valid endpointValue4159_valid endpointPass4158_10
theorem atomReplay4158 : Numerics.SpanFeatureBounds (atomOwner ⟨4158,by decide⟩) (atomSpan ⟨4158,by decide⟩) (atomLeft ⟨4158,by decide⟩) (atomRight ⟨4158,by decide⟩) := by
  have hs : atomSpan ⟨4158,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4158,by decide⟩ = (⟨1064776633,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4158,by decide⟩ = (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4158_0_0j0
  · exact n4158_0_0j1
  · exact n4158_0_0j2
  · exact n4158_0_0j3
  · exact n4158_0_0j4
  · exact n4158_0_0j5
  · exact n4158_0_0j6
  · exact n4158_0_0j7
  · exact n4158_0_0j8
  · exact n4158_0_0j9
  · exact n4158_0_0j10
private theorem n4159_0_0j0 : SpanFeatureComponent (atomOwner ⟨4159,by decide⟩) 126 (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4159_0_0v (by simp) n4159_0_0t0
private theorem n4159_0_0j1 : SpanFeatureComponent (atomOwner ⟨4159,by decide⟩) 126 (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4159_0_0v (by simp) n4159_0_0t1
private theorem n4159_0_0j2 : SpanFeatureComponent (atomOwner ⟨4159,by decide⟩) 126 (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4159_0_0v (by simp) n4159_0_0t2
private theorem n4159_0_0j3 : SpanFeatureComponent (atomOwner ⟨4159,by decide⟩) 126 (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4159_0_0v (by simp) n4159_0_0t3
private theorem n4159_0_0j5 : SpanFeatureComponent (atomOwner ⟨4159,by decide⟩) 126 (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4159_0_0v (by simp) n4159_0_0t5
private theorem n4159_0_0j6 : SpanFeatureComponent (atomOwner ⟨4159,by decide⟩) 126 (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4159_0_0v (fun _ => activeSpan126) n4159_0_0t6
private theorem n4159_0_0j7 : SpanFeatureComponent (atomOwner ⟨4159,by decide⟩) 126 (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4159_0_0v (by simp) n4159_0_0t7
private theorem n4159_0_0j8 : SpanFeatureComponent (atomOwner ⟨4159,by decide⟩) 126 (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4159_0_0v (by simp) n4159_0_0t8
private theorem n4159_0_0j9 : SpanFeatureComponent (atomOwner ⟨4159,by decide⟩) 126 (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4159_0_0v (by simp) n4159_0_0t9
private theorem n4159_0_0j4 : SpanFeatureComponent (atomOwner ⟨4159,by decide⟩) 126 (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4159_valid endpointValue4160_valid endpointPass4159_4
private theorem n4159_0_0j10 : SpanFeatureComponent (atomOwner ⟨4159,by decide⟩) 126 (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4159_valid endpointValue4160_valid endpointPass4159_10
theorem atomReplay4159 : Numerics.SpanFeatureBounds (atomOwner ⟨4159,by decide⟩) (atomSpan ⟨4159,by decide⟩) (atomLeft ⟨4159,by decide⟩) (atomRight ⟨4159,by decide⟩) := by
  have hs : atomSpan ⟨4159,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4159,by decide⟩ = (⟨3593650789,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4159,by decide⟩ = (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4159_0_0j0
  · exact n4159_0_0j1
  · exact n4159_0_0j2
  · exact n4159_0_0j3
  · exact n4159_0_0j4
  · exact n4159_0_0j5
  · exact n4159_0_0j6
  · exact n4159_0_0j7
  · exact n4159_0_0j8
  · exact n4159_0_0j9
  · exact n4159_0_0j10

theorem replayPart129 : CoversIndices AtomReplayed 4128 4160 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4128 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4128
  · intro h
    exact atomReplay4129
  · intro h
    exact atomReplay4130
  · intro h
    exact atomReplay4131
  · intro h
    exact atomReplay4132
  · intro h
    exact atomReplay4133
  · intro h
    exact atomReplay4134
  · intro h
    exact atomReplay4135
  · intro h
    exact atomReplay4136
  · intro h
    exact atomReplay4137
  · intro h
    exact atomReplay4138
  · intro h
    exact atomReplay4139
  · intro h
    exact atomReplay4140
  · intro h
    exact atomReplay4141
  · intro h
    exact atomReplay4142
  · intro h
    exact atomReplay4143
  · intro h
    exact atomReplay4144
  · intro h
    exact atomReplay4145
  · intro h
    exact atomReplay4146
  · intro h
    exact atomReplay4147
  · intro h
    exact atomReplay4148
  · intro h
    exact atomReplay4149
  · intro h
    exact atomReplay4150
  · intro h
    exact atomReplay4151
  · intro h
    exact atomReplay4152
  · intro h
    exact atomReplay4153
  · intro h
    exact atomReplay4154
  · intro h
    exact atomReplay4155
  · intro h
    exact atomReplay4156
  · intro h
    exact atomReplay4157
  · intro h
    exact atomReplay4158
  · intro h
    exact atomReplay4159
end Frankl.CertificateFeature
