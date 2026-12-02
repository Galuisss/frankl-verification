import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part302
import Frankl.CertificateFeatureReplay.Part300
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9664_0_0j0 : SpanFeatureComponent (atomOwner ⟨9664,by decide⟩) 135 (⟨60139909,88473600,by decide,by decide⟩ : ℚ) (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9664_0_0v (by simp) n9664_0_0t0
private theorem n9664_0_0j1 : SpanFeatureComponent (atomOwner ⟨9664,by decide⟩) 135 (⟨60139909,88473600,by decide,by decide⟩ : ℚ) (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9664_0_0v (by simp) n9664_0_0t1
private theorem n9664_0_0j2 : SpanFeatureComponent (atomOwner ⟨9664,by decide⟩) 135 (⟨60139909,88473600,by decide,by decide⟩ : ℚ) (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9664_0_0v (by simp) n9664_0_0t2
private theorem n9664_0_0j3 : SpanFeatureComponent (atomOwner ⟨9664,by decide⟩) 135 (⟨60139909,88473600,by decide,by decide⟩ : ℚ) (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9664_0_0v (by simp) n9664_0_0t3
private theorem n9664_0_0j5 : SpanFeatureComponent (atomOwner ⟨9664,by decide⟩) 135 (⟨60139909,88473600,by decide,by decide⟩ : ℚ) (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9664_0_0v (by simp) n9664_0_0t5
private theorem n9664_0_0j6 : SpanFeatureComponent (atomOwner ⟨9664,by decide⟩) 135 (⟨60139909,88473600,by decide,by decide⟩ : ℚ) (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9664_0_0v (fun _ => activeSpan135) n9664_0_0t6
private theorem n9664_0_0j7 : SpanFeatureComponent (atomOwner ⟨9664,by decide⟩) 135 (⟨60139909,88473600,by decide,by decide⟩ : ℚ) (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9664_0_0v (by simp) n9664_0_0t7
private theorem n9664_0_0j8 : SpanFeatureComponent (atomOwner ⟨9664,by decide⟩) 135 (⟨60139909,88473600,by decide,by decide⟩ : ℚ) (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9664_0_0v (by simp) n9664_0_0t8
private theorem n9664_0_0j9 : SpanFeatureComponent (atomOwner ⟨9664,by decide⟩) 135 (⟨60139909,88473600,by decide,by decide⟩ : ℚ) (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9664_0_0v (by simp) n9664_0_0t9
private theorem n9664_0_0j4 : SpanFeatureComponent (atomOwner ⟨9664,by decide⟩) 135 (⟨60139909,88473600,by decide,by decide⟩ : ℚ) (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9664_valid endpointValue9665_valid endpointPass9664_4
private theorem n9664_0_0j10 : SpanFeatureComponent (atomOwner ⟨9664,by decide⟩) 135 (⟨60139909,88473600,by decide,by decide⟩ : ℚ) (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9664_valid endpointValue9665_valid endpointPass9664_10
theorem atomReplay9664 : Numerics.SpanFeatureBounds (atomOwner ⟨9664,by decide⟩) (atomSpan ⟨9664,by decide⟩) (atomLeft ⟨9664,by decide⟩) (atomRight ⟨9664,by decide⟩) := by
  have hs : atomSpan ⟨9664,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9664,by decide⟩ = (⟨60139909,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9664,by decide⟩ = (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9664_0_0j0
  · exact n9664_0_0j1
  · exact n9664_0_0j2
  · exact n9664_0_0j3
  · exact n9664_0_0j4
  · exact n9664_0_0j5
  · exact n9664_0_0j6
  · exact n9664_0_0j7
  · exact n9664_0_0j8
  · exact n9664_0_0j9
  · exact n9664_0_0j10
private theorem n9665_0_0j0 : SpanFeatureComponent (atomOwner ⟨9665,by decide⟩) 135 (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) (⟨142555761,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9665_0_0v (by simp) n9665_0_0t0
private theorem n9665_0_0j1 : SpanFeatureComponent (atomOwner ⟨9665,by decide⟩) 135 (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) (⟨142555761,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9665_0_0v (by simp) n9665_0_0t1
private theorem n9665_0_0j2 : SpanFeatureComponent (atomOwner ⟨9665,by decide⟩) 135 (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) (⟨142555761,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9665_0_0v (by simp) n9665_0_0t2
private theorem n9665_0_0j3 : SpanFeatureComponent (atomOwner ⟨9665,by decide⟩) 135 (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) (⟨142555761,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9665_0_0v (by simp) n9665_0_0t3
private theorem n9665_0_0j5 : SpanFeatureComponent (atomOwner ⟨9665,by decide⟩) 135 (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) (⟨142555761,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9665_0_0v (by simp) n9665_0_0t5
private theorem n9665_0_0j6 : SpanFeatureComponent (atomOwner ⟨9665,by decide⟩) 135 (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) (⟨142555761,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9665_0_0v (fun _ => activeSpan135) n9665_0_0t6
private theorem n9665_0_0j7 : SpanFeatureComponent (atomOwner ⟨9665,by decide⟩) 135 (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) (⟨142555761,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9665_0_0v (by simp) n9665_0_0t7
private theorem n9665_0_0j8 : SpanFeatureComponent (atomOwner ⟨9665,by decide⟩) 135 (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) (⟨142555761,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9665_0_0v (by simp) n9665_0_0t8
private theorem n9665_0_0j9 : SpanFeatureComponent (atomOwner ⟨9665,by decide⟩) 135 (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) (⟨142555761,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9665_0_0v (by simp) n9665_0_0t9
private theorem n9665_0_0j4 : SpanFeatureComponent (atomOwner ⟨9665,by decide⟩) 135 (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) (⟨142555761,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9665_valid endpointValue9666_valid endpointPass9665_4
private theorem n9665_0_0j10 : SpanFeatureComponent (atomOwner ⟨9665,by decide⟩) 135 (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) (⟨142555761,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9665_valid endpointValue9666_valid endpointPass9665_10
theorem atomReplay9665 : Numerics.SpanFeatureBounds (atomOwner ⟨9665,by decide⟩) (atomSpan ⟨9665,by decide⟩) (atomLeft ⟨9665,by decide⟩) (atomRight ⟨9665,by decide⟩) := by
  have hs : atomSpan ⟨9665,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9665,by decide⟩ = (⟨6158367947,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9665,by decide⟩ = (⟨142555761,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9665_0_0j0
  · exact n9665_0_0j1
  · exact n9665_0_0j2
  · exact n9665_0_0j3
  · exact n9665_0_0j4
  · exact n9665_0_0j5
  · exact n9665_0_0j6
  · exact n9665_0_0j7
  · exact n9665_0_0j8
  · exact n9665_0_0j9
  · exact n9665_0_0j10
private theorem n9666_0_0j0 : SpanFeatureComponent (atomOwner ⟨9666,by decide⟩) 135 (⟨142555761,209715200,by decide,by decide⟩ : ℚ) (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9666_0_0v (by simp) n9666_0_0t0
private theorem n9666_0_0j1 : SpanFeatureComponent (atomOwner ⟨9666,by decide⟩) 135 (⟨142555761,209715200,by decide,by decide⟩ : ℚ) (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9666_0_0v (by simp) n9666_0_0t1
private theorem n9666_0_0j2 : SpanFeatureComponent (atomOwner ⟨9666,by decide⟩) 135 (⟨142555761,209715200,by decide,by decide⟩ : ℚ) (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9666_0_0v (by simp) n9666_0_0t2
private theorem n9666_0_0j3 : SpanFeatureComponent (atomOwner ⟨9666,by decide⟩) 135 (⟨142555761,209715200,by decide,by decide⟩ : ℚ) (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9666_0_0v (by simp) n9666_0_0t3
private theorem n9666_0_0j5 : SpanFeatureComponent (atomOwner ⟨9666,by decide⟩) 135 (⟨142555761,209715200,by decide,by decide⟩ : ℚ) (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9666_0_0v (by simp) n9666_0_0t5
private theorem n9666_0_0j6 : SpanFeatureComponent (atomOwner ⟨9666,by decide⟩) 135 (⟨142555761,209715200,by decide,by decide⟩ : ℚ) (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9666_0_0v (fun _ => activeSpan135) n9666_0_0t6
private theorem n9666_0_0j7 : SpanFeatureComponent (atomOwner ⟨9666,by decide⟩) 135 (⟨142555761,209715200,by decide,by decide⟩ : ℚ) (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9666_0_0v (by simp) n9666_0_0t7
private theorem n9666_0_0j8 : SpanFeatureComponent (atomOwner ⟨9666,by decide⟩) 135 (⟨142555761,209715200,by decide,by decide⟩ : ℚ) (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9666_0_0v (by simp) n9666_0_0t8
private theorem n9666_0_0j9 : SpanFeatureComponent (atomOwner ⟨9666,by decide⟩) 135 (⟨142555761,209715200,by decide,by decide⟩ : ℚ) (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9666_0_0v (by simp) n9666_0_0t9
private theorem n9666_0_0j4 : SpanFeatureComponent (atomOwner ⟨9666,by decide⟩) 135 (⟨142555761,209715200,by decide,by decide⟩ : ℚ) (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9666_valid endpointValue9667_valid endpointPass9666_4
private theorem n9666_0_0j10 : SpanFeatureComponent (atomOwner ⟨9666,by decide⟩) 135 (⟨142555761,209715200,by decide,by decide⟩ : ℚ) (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9666_valid endpointValue9667_valid endpointPass9666_10
theorem atomReplay9666 : Numerics.SpanFeatureBounds (atomOwner ⟨9666,by decide⟩) (atomSpan ⟨9666,by decide⟩) (atomLeft ⟨9666,by decide⟩) (atomRight ⟨9666,by decide⟩) := by
  have hs : atomSpan ⟨9666,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9666,by decide⟩ = (⟨142555761,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9666,by decide⟩ = (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9666_0_0j0
  · exact n9666_0_0j1
  · exact n9666_0_0j2
  · exact n9666_0_0j3
  · exact n9666_0_0j4
  · exact n9666_0_0j5
  · exact n9666_0_0j6
  · exact n9666_0_0j7
  · exact n9666_0_0j8
  · exact n9666_0_0j9
  · exact n9666_0_0j10
private theorem n9667_0_0j0 : SpanFeatureComponent (atomOwner ⟨9667,by decide⟩) 135 (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) (⟨481132009,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9667_0_0v (by simp) n9667_0_0t0
private theorem n9667_0_0j1 : SpanFeatureComponent (atomOwner ⟨9667,by decide⟩) 135 (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) (⟨481132009,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9667_0_0v (by simp) n9667_0_0t1
private theorem n9667_0_0j2 : SpanFeatureComponent (atomOwner ⟨9667,by decide⟩) 135 (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) (⟨481132009,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9667_0_0v (by simp) n9667_0_0t2
private theorem n9667_0_0j3 : SpanFeatureComponent (atomOwner ⟨9667,by decide⟩) 135 (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) (⟨481132009,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9667_0_0v (by simp) n9667_0_0t3
private theorem n9667_0_0j5 : SpanFeatureComponent (atomOwner ⟨9667,by decide⟩) 135 (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) (⟨481132009,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9667_0_0v (by simp) n9667_0_0t5
private theorem n9667_0_0j6 : SpanFeatureComponent (atomOwner ⟨9667,by decide⟩) 135 (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) (⟨481132009,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9667_0_0v (fun _ => activeSpan135) n9667_0_0t6
private theorem n9667_0_0j7 : SpanFeatureComponent (atomOwner ⟨9667,by decide⟩) 135 (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) (⟨481132009,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9667_0_0v (by simp) n9667_0_0t7
private theorem n9667_0_0j8 : SpanFeatureComponent (atomOwner ⟨9667,by decide⟩) 135 (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) (⟨481132009,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9667_0_0v (by simp) n9667_0_0t8
private theorem n9667_0_0j9 : SpanFeatureComponent (atomOwner ⟨9667,by decide⟩) 135 (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) (⟨481132009,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9667_0_0v (by simp) n9667_0_0t9
private theorem n9667_0_0j4 : SpanFeatureComponent (atomOwner ⟨9667,by decide⟩) 135 (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) (⟨481132009,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9667_valid endpointValue9668_valid endpointPass9667_4
private theorem n9667_0_0j10 : SpanFeatureComponent (atomOwner ⟨9667,by decide⟩) 135 (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) (⟨481132009,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9667_valid endpointValue9668_valid endpointPass9667_10
theorem atomReplay9667 : Numerics.SpanFeatureBounds (atomOwner ⟨9667,by decide⟩) (atomSpan ⟨9667,by decide⟩) (atomLeft ⟨9667,by decide⟩) (atomRight ⟨9667,by decide⟩) := by
  have hs : atomSpan ⟨9667,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9667,by decide⟩ = (⟨1231689893,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9667,by decide⟩ = (⟨481132009,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9667_0_0j0
  · exact n9667_0_0j1
  · exact n9667_0_0j2
  · exact n9667_0_0j3
  · exact n9667_0_0j4
  · exact n9667_0_0j5
  · exact n9667_0_0j6
  · exact n9667_0_0j7
  · exact n9667_0_0j8
  · exact n9667_0_0j9
  · exact n9667_0_0j10
private theorem n9668_0_0j0 : SpanFeatureComponent (atomOwner ⟨9668,by decide⟩) 135 (⟨481132009,707788800,by decide,by decide⟩ : ℚ) (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9668_0_0v (by simp) n9668_0_0t0
private theorem n9668_0_0j1 : SpanFeatureComponent (atomOwner ⟨9668,by decide⟩) 135 (⟨481132009,707788800,by decide,by decide⟩ : ℚ) (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9668_0_0v (by simp) n9668_0_0t1
private theorem n9668_0_0j2 : SpanFeatureComponent (atomOwner ⟨9668,by decide⟩) 135 (⟨481132009,707788800,by decide,by decide⟩ : ℚ) (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9668_0_0v (by simp) n9668_0_0t2
private theorem n9668_0_0j3 : SpanFeatureComponent (atomOwner ⟨9668,by decide⟩) 135 (⟨481132009,707788800,by decide,by decide⟩ : ℚ) (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9668_0_0v (by simp) n9668_0_0t3
private theorem n9668_0_0j5 : SpanFeatureComponent (atomOwner ⟨9668,by decide⟩) 135 (⟨481132009,707788800,by decide,by decide⟩ : ℚ) (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9668_0_0v (by simp) n9668_0_0t5
private theorem n9668_0_0j6 : SpanFeatureComponent (atomOwner ⟨9668,by decide⟩) 135 (⟨481132009,707788800,by decide,by decide⟩ : ℚ) (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9668_0_0v (fun _ => activeSpan135) n9668_0_0t6
private theorem n9668_0_0j7 : SpanFeatureComponent (atomOwner ⟨9668,by decide⟩) 135 (⟨481132009,707788800,by decide,by decide⟩ : ℚ) (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9668_0_0v (by simp) n9668_0_0t7
private theorem n9668_0_0j8 : SpanFeatureComponent (atomOwner ⟨9668,by decide⟩) 135 (⟨481132009,707788800,by decide,by decide⟩ : ℚ) (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9668_0_0v (by simp) n9668_0_0t8
private theorem n9668_0_0j9 : SpanFeatureComponent (atomOwner ⟨9668,by decide⟩) 135 (⟨481132009,707788800,by decide,by decide⟩ : ℚ) (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9668_0_0v (by simp) n9668_0_0t9
private theorem n9668_0_0j4 : SpanFeatureComponent (atomOwner ⟨9668,by decide⟩) 135 (⟨481132009,707788800,by decide,by decide⟩ : ℚ) (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9668_valid endpointValue9669_valid endpointPass9668_4
private theorem n9668_0_0j10 : SpanFeatureComponent (atomOwner ⟨9668,by decide⟩) 135 (⟨481132009,707788800,by decide,by decide⟩ : ℚ) (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9668_valid endpointValue9669_valid endpointPass9668_10
theorem atomReplay9668 : Numerics.SpanFeatureBounds (atomOwner ⟨9668,by decide⟩) (atomSpan ⟨9668,by decide⟩) (atomLeft ⟨9668,by decide⟩) (atomRight ⟨9668,by decide⟩) := by
  have hs : atomSpan ⟨9668,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9668,by decide⟩ = (⟨481132009,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9668,by decide⟩ = (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9668_0_0j0
  · exact n9668_0_0j1
  · exact n9668_0_0j2
  · exact n9668_0_0j3
  · exact n9668_0_0j4
  · exact n9668_0_0j5
  · exact n9668_0_0j6
  · exact n9668_0_0j7
  · exact n9668_0_0j8
  · exact n9668_0_0j9
  · exact n9668_0_0j10
private theorem n9669_0_0j0 : SpanFeatureComponent (atomOwner ⟨9669,by decide⟩) 135 (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9669_0_0v (by simp) n9669_0_0t0
private theorem n9669_0_0j1 : SpanFeatureComponent (atomOwner ⟨9669,by decide⟩) 135 (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9669_0_0v (by simp) n9669_0_0t1
private theorem n9669_0_0j2 : SpanFeatureComponent (atomOwner ⟨9669,by decide⟩) 135 (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9669_0_0v (by simp) n9669_0_0t2
private theorem n9669_0_0j3 : SpanFeatureComponent (atomOwner ⟨9669,by decide⟩) 135 (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9669_0_0v (by simp) n9669_0_0t3
private theorem n9669_0_0j5 : SpanFeatureComponent (atomOwner ⟨9669,by decide⟩) 135 (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9669_0_0v (by simp) n9669_0_0t5
private theorem n9669_0_0j6 : SpanFeatureComponent (atomOwner ⟨9669,by decide⟩) 135 (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9669_0_0v (fun _ => activeSpan135) n9669_0_0t6
private theorem n9669_0_0j7 : SpanFeatureComponent (atomOwner ⟨9669,by decide⟩) 135 (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9669_0_0v (by simp) n9669_0_0t7
private theorem n9669_0_0j8 : SpanFeatureComponent (atomOwner ⟨9669,by decide⟩) 135 (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9669_0_0v (by simp) n9669_0_0t8
private theorem n9669_0_0j9 : SpanFeatureComponent (atomOwner ⟨9669,by decide⟩) 135 (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9669_0_0v (by simp) n9669_0_0t9
private theorem n9669_0_0j4 : SpanFeatureComponent (atomOwner ⟨9669,by decide⟩) 135 (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9669_valid endpointValue9670_valid endpointPass9669_4
private theorem n9669_0_0j10 : SpanFeatureComponent (atomOwner ⟨9669,by decide⟩) 135 (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9669_valid endpointValue9670_valid endpointPass9669_10
theorem atomReplay9669 : Numerics.SpanFeatureBounds (atomOwner ⟨9669,by decide⟩) (atomSpan ⟨9669,by decide⟩) (atomLeft ⟨9669,by decide⟩) (atomRight ⟨9669,by decide⟩) := by
  have hs : atomSpan ⟨9669,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9669,by decide⟩ = (⟨1140468449,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9669,by decide⟩ = (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9669_0_0j0
  · exact n9669_0_0j1
  · exact n9669_0_0j2
  · exact n9669_0_0j3
  · exact n9669_0_0j4
  · exact n9669_0_0j5
  · exact n9669_0_0j6
  · exact n9669_0_0j7
  · exact n9669_0_0j8
  · exact n9669_0_0j9
  · exact n9669_0_0j10
private theorem n9670_0_0j0 : SpanFeatureComponent (atomOwner ⟨9670,by decide⟩) 135 (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) (⟨6961,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9670_0_0v (by simp) n9670_0_0t0
private theorem n9670_0_0j1 : SpanFeatureComponent (atomOwner ⟨9670,by decide⟩) 135 (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) (⟨6961,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9670_0_0v (by simp) n9670_0_0t1
private theorem n9670_0_0j2 : SpanFeatureComponent (atomOwner ⟨9670,by decide⟩) 135 (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) (⟨6961,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9670_0_0v (by simp) n9670_0_0t2
private theorem n9670_0_0j3 : SpanFeatureComponent (atomOwner ⟨9670,by decide⟩) 135 (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) (⟨6961,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9670_0_0v (by simp) n9670_0_0t3
private theorem n9670_0_0j5 : SpanFeatureComponent (atomOwner ⟨9670,by decide⟩) 135 (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) (⟨6961,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9670_0_0v (by simp) n9670_0_0t5
private theorem n9670_0_0j6 : SpanFeatureComponent (atomOwner ⟨9670,by decide⟩) 135 (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) (⟨6961,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9670_0_0v (fun _ => activeSpan135) n9670_0_0t6
private theorem n9670_0_0j7 : SpanFeatureComponent (atomOwner ⟨9670,by decide⟩) 135 (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) (⟨6961,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9670_0_0v (by simp) n9670_0_0t7
private theorem n9670_0_0j8 : SpanFeatureComponent (atomOwner ⟨9670,by decide⟩) 135 (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) (⟨6961,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9670_0_0v (by simp) n9670_0_0t8
private theorem n9670_0_0j9 : SpanFeatureComponent (atomOwner ⟨9670,by decide⟩) 135 (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) (⟨6961,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9670_0_0v (by simp) n9670_0_0t9
private theorem n9670_0_0j4 : SpanFeatureComponent (atomOwner ⟨9670,by decide⟩) 135 (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) (⟨6961,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9670_valid endpointValue9671_valid endpointPass9670_4
private theorem n9670_0_0j10 : SpanFeatureComponent (atomOwner ⟨9670,by decide⟩) 135 (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) (⟨6961,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9670_valid endpointValue9671_valid endpointPass9670_10
theorem atomReplay9670 : Numerics.SpanFeatureBounds (atomOwner ⟨9670,by decide⟩) (atomSpan ⟨9670,by decide⟩) (atomLeft ⟨9670,by decide⟩) (atomRight ⟨9670,by decide⟩) := by
  have hs : atomSpan ⟨9670,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9670,by decide⟩ = (⟨769821149,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9670,by decide⟩ = (⟨6961,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9670_0_0j0
  · exact n9670_0_0j1
  · exact n9670_0_0j2
  · exact n9670_0_0j3
  · exact n9670_0_0j4
  · exact n9670_0_0j5
  · exact n9670_0_0j6
  · exact n9670_0_0j7
  · exact n9670_0_0j8
  · exact n9670_0_0j9
  · exact n9670_0_0j10
private theorem n9671_0_0j0 : SpanFeatureComponent (atomOwner ⟨9671,by decide⟩) 135 (⟨6961,10240,by decide,by decide⟩ : ℚ) (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9671_0_0v (by simp) n9671_0_0t0
private theorem n9671_0_0j1 : SpanFeatureComponent (atomOwner ⟨9671,by decide⟩) 135 (⟨6961,10240,by decide,by decide⟩ : ℚ) (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9671_0_0v (by simp) n9671_0_0t1
private theorem n9671_0_0j2 : SpanFeatureComponent (atomOwner ⟨9671,by decide⟩) 135 (⟨6961,10240,by decide,by decide⟩ : ℚ) (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9671_0_0v (by simp) n9671_0_0t2
private theorem n9671_0_0j3 : SpanFeatureComponent (atomOwner ⟨9671,by decide⟩) 135 (⟨6961,10240,by decide,by decide⟩ : ℚ) (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9671_0_0v (by simp) n9671_0_0t3
private theorem n9671_0_0j5 : SpanFeatureComponent (atomOwner ⟨9671,by decide⟩) 135 (⟨6961,10240,by decide,by decide⟩ : ℚ) (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9671_0_0v (by simp) n9671_0_0t5
private theorem n9671_0_0j6 : SpanFeatureComponent (atomOwner ⟨9671,by decide⟩) 135 (⟨6961,10240,by decide,by decide⟩ : ℚ) (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9671_0_0v (fun _ => activeSpan135) n9671_0_0t6
private theorem n9671_0_0j7 : SpanFeatureComponent (atomOwner ⟨9671,by decide⟩) 135 (⟨6961,10240,by decide,by decide⟩ : ℚ) (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9671_0_0v (by simp) n9671_0_0t7
private theorem n9671_0_0j8 : SpanFeatureComponent (atomOwner ⟨9671,by decide⟩) 135 (⟨6961,10240,by decide,by decide⟩ : ℚ) (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9671_0_0v (by simp) n9671_0_0t8
private theorem n9671_0_0j9 : SpanFeatureComponent (atomOwner ⟨9671,by decide⟩) 135 (⟨6961,10240,by decide,by decide⟩ : ℚ) (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9671_0_0v (by simp) n9671_0_0t9
private theorem n9671_0_0j4 : SpanFeatureComponent (atomOwner ⟨9671,by decide⟩) 135 (⟨6961,10240,by decide,by decide⟩ : ℚ) (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9671_valid endpointValue9672_valid endpointPass9671_4
private theorem n9671_0_0j10 : SpanFeatureComponent (atomOwner ⟨9671,by decide⟩) 135 (⟨6961,10240,by decide,by decide⟩ : ℚ) (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9671_valid endpointValue9672_valid endpointPass9671_10
theorem atomReplay9671 : Numerics.SpanFeatureBounds (atomOwner ⟨9671,by decide⟩) (atomSpan ⟨9671,by decide⟩) (atomLeft ⟨9671,by decide⟩) (atomRight ⟨9671,by decide⟩) := by
  have hs : atomSpan ⟨9671,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9671,by decide⟩ = (⟨6961,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9671,by decide⟩ = (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9671_0_0j0
  · exact n9671_0_0j1
  · exact n9671_0_0j2
  · exact n9671_0_0j3
  · exact n9671_0_0j4
  · exact n9671_0_0j5
  · exact n9671_0_0j6
  · exact n9671_0_0j7
  · exact n9671_0_0j8
  · exact n9671_0_0j9
  · exact n9671_0_0j10
private theorem n9672_0_0j0 : SpanFeatureComponent (atomOwner ⟨9672,by decide⟩) 135 (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) (⟨481156199,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9672_0_0v (by simp) n9672_0_0t0
private theorem n9672_0_0j1 : SpanFeatureComponent (atomOwner ⟨9672,by decide⟩) 135 (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) (⟨481156199,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9672_0_0v (by simp) n9672_0_0t1
private theorem n9672_0_0j2 : SpanFeatureComponent (atomOwner ⟨9672,by decide⟩) 135 (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) (⟨481156199,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9672_0_0v (by simp) n9672_0_0t2
private theorem n9672_0_0j3 : SpanFeatureComponent (atomOwner ⟨9672,by decide⟩) 135 (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) (⟨481156199,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9672_0_0v (by simp) n9672_0_0t3
private theorem n9672_0_0j5 : SpanFeatureComponent (atomOwner ⟨9672,by decide⟩) 135 (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) (⟨481156199,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9672_0_0v (by simp) n9672_0_0t5
private theorem n9672_0_0j6 : SpanFeatureComponent (atomOwner ⟨9672,by decide⟩) 135 (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) (⟨481156199,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9672_0_0v (fun _ => activeSpan135) n9672_0_0t6
private theorem n9672_0_0j7 : SpanFeatureComponent (atomOwner ⟨9672,by decide⟩) 135 (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) (⟨481156199,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9672_0_0v (by simp) n9672_0_0t7
private theorem n9672_0_0j8 : SpanFeatureComponent (atomOwner ⟨9672,by decide⟩) 135 (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) (⟨481156199,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9672_0_0v (by simp) n9672_0_0t8
private theorem n9672_0_0j9 : SpanFeatureComponent (atomOwner ⟨9672,by decide⟩) 135 (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) (⟨481156199,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9672_0_0v (by simp) n9672_0_0t9
private theorem n9672_0_0j4 : SpanFeatureComponent (atomOwner ⟨9672,by decide⟩) 135 (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) (⟨481156199,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9672_valid endpointValue9673_valid endpointPass9672_4
private theorem n9672_0_0j10 : SpanFeatureComponent (atomOwner ⟨9672,by decide⟩) 135 (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) (⟨481156199,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9672_valid endpointValue9673_valid endpointPass9672_10
theorem atomReplay9672 : Numerics.SpanFeatureBounds (atomOwner ⟨9672,by decide⟩) (atomSpan ⟨9672,by decide⟩) (atomLeft ⟨9672,by decide⟩) (atomRight ⟨9672,by decide⟩) := by
  have hs : atomSpan ⟨9672,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9672,by decide⟩ = (⟨3849202511,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9672,by decide⟩ = (⟨481156199,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9672_0_0j0
  · exact n9672_0_0j1
  · exact n9672_0_0j2
  · exact n9672_0_0j3
  · exact n9672_0_0j4
  · exact n9672_0_0j5
  · exact n9672_0_0j6
  · exact n9672_0_0j7
  · exact n9672_0_0j8
  · exact n9672_0_0j9
  · exact n9672_0_0j10
private theorem n9673_0_0j0 : SpanFeatureComponent (atomOwner ⟨9673,by decide⟩) 135 (⟨481156199,707788800,by decide,by decide⟩ : ℚ) (⟨142566511,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9673_0_0v (by simp) n9673_0_0t0
private theorem n9673_0_0j1 : SpanFeatureComponent (atomOwner ⟨9673,by decide⟩) 135 (⟨481156199,707788800,by decide,by decide⟩ : ℚ) (⟨142566511,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9673_0_0v (by simp) n9673_0_0t1
private theorem n9673_0_0j2 : SpanFeatureComponent (atomOwner ⟨9673,by decide⟩) 135 (⟨481156199,707788800,by decide,by decide⟩ : ℚ) (⟨142566511,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9673_0_0v (by simp) n9673_0_0t2
private theorem n9673_0_0j3 : SpanFeatureComponent (atomOwner ⟨9673,by decide⟩) 135 (⟨481156199,707788800,by decide,by decide⟩ : ℚ) (⟨142566511,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9673_0_0v (by simp) n9673_0_0t3
private theorem n9673_0_0j5 : SpanFeatureComponent (atomOwner ⟨9673,by decide⟩) 135 (⟨481156199,707788800,by decide,by decide⟩ : ℚ) (⟨142566511,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9673_0_0v (by simp) n9673_0_0t5
private theorem n9673_0_0j6 : SpanFeatureComponent (atomOwner ⟨9673,by decide⟩) 135 (⟨481156199,707788800,by decide,by decide⟩ : ℚ) (⟨142566511,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9673_0_0v (fun _ => activeSpan135) n9673_0_0t6
private theorem n9673_0_0j7 : SpanFeatureComponent (atomOwner ⟨9673,by decide⟩) 135 (⟨481156199,707788800,by decide,by decide⟩ : ℚ) (⟨142566511,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9673_0_0v (by simp) n9673_0_0t7
private theorem n9673_0_0j8 : SpanFeatureComponent (atomOwner ⟨9673,by decide⟩) 135 (⟨481156199,707788800,by decide,by decide⟩ : ℚ) (⟨142566511,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9673_0_0v (by simp) n9673_0_0t8
private theorem n9673_0_0j9 : SpanFeatureComponent (atomOwner ⟨9673,by decide⟩) 135 (⟨481156199,707788800,by decide,by decide⟩ : ℚ) (⟨142566511,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9673_0_0v (by simp) n9673_0_0t9
private theorem n9673_0_0j4 : SpanFeatureComponent (atomOwner ⟨9673,by decide⟩) 135 (⟨481156199,707788800,by decide,by decide⟩ : ℚ) (⟨142566511,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9673_valid endpointValue9674_valid endpointPass9673_4
private theorem n9673_0_0j10 : SpanFeatureComponent (atomOwner ⟨9673,by decide⟩) 135 (⟨481156199,707788800,by decide,by decide⟩ : ℚ) (⟨142566511,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9673_valid endpointValue9674_valid endpointPass9673_10
theorem atomReplay9673 : Numerics.SpanFeatureBounds (atomOwner ⟨9673,by decide⟩) (atomSpan ⟨9673,by decide⟩) (atomLeft ⟨9673,by decide⟩) (atomRight ⟨9673,by decide⟩) := by
  have hs : atomSpan ⟨9673,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9673,by decide⟩ = (⟨481156199,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9673,by decide⟩ = (⟨142566511,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9673_0_0j0
  · exact n9673_0_0j1
  · exact n9673_0_0j2
  · exact n9673_0_0j3
  · exact n9673_0_0j4
  · exact n9673_0_0j5
  · exact n9673_0_0j6
  · exact n9673_0_0j7
  · exact n9673_0_0j8
  · exact n9673_0_0j9
  · exact n9673_0_0j10
private theorem n9674_0_0j0 : SpanFeatureComponent (atomOwner ⟨9674,by decide⟩) 135 (⟨142566511,209715200,by decide,by decide⟩ : ℚ) (⟨12029191,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9674_0_0v (by simp) n9674_0_0t0
private theorem n9674_0_0j1 : SpanFeatureComponent (atomOwner ⟨9674,by decide⟩) 135 (⟨142566511,209715200,by decide,by decide⟩ : ℚ) (⟨12029191,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9674_0_0v (by simp) n9674_0_0t1
private theorem n9674_0_0j2 : SpanFeatureComponent (atomOwner ⟨9674,by decide⟩) 135 (⟨142566511,209715200,by decide,by decide⟩ : ℚ) (⟨12029191,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9674_0_0v (by simp) n9674_0_0t2
private theorem n9674_0_0j3 : SpanFeatureComponent (atomOwner ⟨9674,by decide⟩) 135 (⟨142566511,209715200,by decide,by decide⟩ : ℚ) (⟨12029191,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9674_0_0v (by simp) n9674_0_0t3
private theorem n9674_0_0j5 : SpanFeatureComponent (atomOwner ⟨9674,by decide⟩) 135 (⟨142566511,209715200,by decide,by decide⟩ : ℚ) (⟨12029191,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9674_0_0v (by simp) n9674_0_0t5
private theorem n9674_0_0j6 : SpanFeatureComponent (atomOwner ⟨9674,by decide⟩) 135 (⟨142566511,209715200,by decide,by decide⟩ : ℚ) (⟨12029191,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9674_0_0v (fun _ => activeSpan135) n9674_0_0t6
private theorem n9674_0_0j7 : SpanFeatureComponent (atomOwner ⟨9674,by decide⟩) 135 (⟨142566511,209715200,by decide,by decide⟩ : ℚ) (⟨12029191,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9674_0_0v (by simp) n9674_0_0t7
private theorem n9674_0_0j8 : SpanFeatureComponent (atomOwner ⟨9674,by decide⟩) 135 (⟨142566511,209715200,by decide,by decide⟩ : ℚ) (⟨12029191,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9674_0_0v (by simp) n9674_0_0t8
private theorem n9674_0_0j9 : SpanFeatureComponent (atomOwner ⟨9674,by decide⟩) 135 (⟨142566511,209715200,by decide,by decide⟩ : ℚ) (⟨12029191,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9674_0_0v (by simp) n9674_0_0t9
private theorem n9674_0_0j4 : SpanFeatureComponent (atomOwner ⟨9674,by decide⟩) 135 (⟨142566511,209715200,by decide,by decide⟩ : ℚ) (⟨12029191,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9674_valid endpointValue9675_valid endpointPass9674_4
private theorem n9674_0_0j10 : SpanFeatureComponent (atomOwner ⟨9674,by decide⟩) 135 (⟨142566511,209715200,by decide,by decide⟩ : ℚ) (⟨12029191,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9674_valid endpointValue9675_valid endpointPass9674_10
theorem atomReplay9674 : Numerics.SpanFeatureBounds (atomOwner ⟨9674,by decide⟩) (atomSpan ⟨9674,by decide⟩) (atomLeft ⟨9674,by decide⟩) (atomRight ⟨9674,by decide⟩) := by
  have hs : atomSpan ⟨9674,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9674,by decide⟩ = (⟨142566511,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9674,by decide⟩ = (⟨12029191,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9674_0_0j0
  · exact n9674_0_0j1
  · exact n9674_0_0j2
  · exact n9674_0_0j3
  · exact n9674_0_0j4
  · exact n9674_0_0j5
  · exact n9674_0_0j6
  · exact n9674_0_0j7
  · exact n9674_0_0j8
  · exact n9674_0_0j9
  · exact n9674_0_0j10
private theorem n9675_0_0j0 : SpanFeatureComponent (atomOwner ⟨9675,by decide⟩) 135 (⟨12029191,17694720,by decide,by decide⟩ : ℚ) (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9675_0_0v (by simp) n9675_0_0t0
private theorem n9675_0_0j1 : SpanFeatureComponent (atomOwner ⟨9675,by decide⟩) 135 (⟨12029191,17694720,by decide,by decide⟩ : ℚ) (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9675_0_0v (by simp) n9675_0_0t1
private theorem n9675_0_0j2 : SpanFeatureComponent (atomOwner ⟨9675,by decide⟩) 135 (⟨12029191,17694720,by decide,by decide⟩ : ℚ) (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9675_0_0v (by simp) n9675_0_0t2
private theorem n9675_0_0j3 : SpanFeatureComponent (atomOwner ⟨9675,by decide⟩) 135 (⟨12029191,17694720,by decide,by decide⟩ : ℚ) (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9675_0_0v (by simp) n9675_0_0t3
private theorem n9675_0_0j5 : SpanFeatureComponent (atomOwner ⟨9675,by decide⟩) 135 (⟨12029191,17694720,by decide,by decide⟩ : ℚ) (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9675_0_0v (by simp) n9675_0_0t5
private theorem n9675_0_0j6 : SpanFeatureComponent (atomOwner ⟨9675,by decide⟩) 135 (⟨12029191,17694720,by decide,by decide⟩ : ℚ) (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9675_0_0v (fun _ => activeSpan135) n9675_0_0t6
private theorem n9675_0_0j7 : SpanFeatureComponent (atomOwner ⟨9675,by decide⟩) 135 (⟨12029191,17694720,by decide,by decide⟩ : ℚ) (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9675_0_0v (by simp) n9675_0_0t7
private theorem n9675_0_0j8 : SpanFeatureComponent (atomOwner ⟨9675,by decide⟩) 135 (⟨12029191,17694720,by decide,by decide⟩ : ℚ) (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9675_0_0v (by simp) n9675_0_0t8
private theorem n9675_0_0j9 : SpanFeatureComponent (atomOwner ⟨9675,by decide⟩) 135 (⟨12029191,17694720,by decide,by decide⟩ : ℚ) (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9675_0_0v (by simp) n9675_0_0t9
private theorem n9675_0_0j4 : SpanFeatureComponent (atomOwner ⟨9675,by decide⟩) 135 (⟨12029191,17694720,by decide,by decide⟩ : ℚ) (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9675_valid endpointValue9676_valid endpointPass9675_4
private theorem n9675_0_0j10 : SpanFeatureComponent (atomOwner ⟨9675,by decide⟩) 135 (⟨12029191,17694720,by decide,by decide⟩ : ℚ) (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9675_valid endpointValue9676_valid endpointPass9675_10
theorem atomReplay9675 : Numerics.SpanFeatureBounds (atomOwner ⟨9675,by decide⟩) (atomSpan ⟨9675,by decide⟩) (atomLeft ⟨9675,by decide⟩) (atomRight ⟨9675,by decide⟩) := by
  have hs : atomSpan ⟨9675,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9675,by decide⟩ = (⟨12029191,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9675,by decide⟩ = (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9675_0_0j0
  · exact n9675_0_0j1
  · exact n9675_0_0j2
  · exact n9675_0_0j3
  · exact n9675_0_0j4
  · exact n9675_0_0j5
  · exact n9675_0_0j6
  · exact n9675_0_0j7
  · exact n9675_0_0j8
  · exact n9675_0_0j9
  · exact n9675_0_0j10
private theorem n9676_0_0j0 : SpanFeatureComponent (atomOwner ⟨9676,by decide⟩) 135 (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) (⟨17821431,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9676_0_0v (by simp) n9676_0_0t0
private theorem n9676_0_0j1 : SpanFeatureComponent (atomOwner ⟨9676,by decide⟩) 135 (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) (⟨17821431,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9676_0_0v (by simp) n9676_0_0t1
private theorem n9676_0_0j2 : SpanFeatureComponent (atomOwner ⟨9676,by decide⟩) 135 (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) (⟨17821431,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9676_0_0v (by simp) n9676_0_0t2
private theorem n9676_0_0j3 : SpanFeatureComponent (atomOwner ⟨9676,by decide⟩) 135 (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) (⟨17821431,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9676_0_0v (by simp) n9676_0_0t3
private theorem n9676_0_0j5 : SpanFeatureComponent (atomOwner ⟨9676,by decide⟩) 135 (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) (⟨17821431,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9676_0_0v (by simp) n9676_0_0t5
private theorem n9676_0_0j6 : SpanFeatureComponent (atomOwner ⟨9676,by decide⟩) 135 (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) (⟨17821431,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9676_0_0v (fun _ => activeSpan135) n9676_0_0t6
private theorem n9676_0_0j7 : SpanFeatureComponent (atomOwner ⟨9676,by decide⟩) 135 (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) (⟨17821431,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9676_0_0v (by simp) n9676_0_0t7
private theorem n9676_0_0j8 : SpanFeatureComponent (atomOwner ⟨9676,by decide⟩) 135 (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) (⟨17821431,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9676_0_0v (by simp) n9676_0_0t8
private theorem n9676_0_0j9 : SpanFeatureComponent (atomOwner ⟨9676,by decide⟩) 135 (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) (⟨17821431,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9676_0_0v (by simp) n9676_0_0t9
private theorem n9676_0_0j4 : SpanFeatureComponent (atomOwner ⟨9676,by decide⟩) 135 (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) (⟨17821431,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9676_valid endpointValue9677_valid endpointPass9676_4
private theorem n9676_0_0j10 : SpanFeatureComponent (atomOwner ⟨9676,by decide⟩) 135 (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) (⟨17821431,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9676_valid endpointValue9677_valid endpointPass9676_10
theorem atomReplay9676 : Numerics.SpanFeatureBounds (atomOwner ⟨9676,by decide⟩) (atomSpan ⟨9676,by decide⟩) (atomLeft ⟨9676,by decide⟩) (atomRight ⟨9676,by decide⟩) := by
  have hs : atomSpan ⟨9676,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9676,by decide⟩ = (⟨769877111,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9676,by decide⟩ = (⟨17821431,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9676_0_0j0
  · exact n9676_0_0j1
  · exact n9676_0_0j2
  · exact n9676_0_0j3
  · exact n9676_0_0j4
  · exact n9676_0_0j5
  · exact n9676_0_0j6
  · exact n9676_0_0j7
  · exact n9676_0_0j8
  · exact n9676_0_0j9
  · exact n9676_0_0j10
private theorem n9677_0_0j0 : SpanFeatureComponent (atomOwner ⟨9677,by decide⟩) 135 (⟨17821431,26214400,by decide,by decide⟩ : ℚ) (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9677_0_0v (by simp) n9677_0_0t0
private theorem n9677_0_0j1 : SpanFeatureComponent (atomOwner ⟨9677,by decide⟩) 135 (⟨17821431,26214400,by decide,by decide⟩ : ℚ) (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9677_0_0v (by simp) n9677_0_0t1
private theorem n9677_0_0j2 : SpanFeatureComponent (atomOwner ⟨9677,by decide⟩) 135 (⟨17821431,26214400,by decide,by decide⟩ : ℚ) (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9677_0_0v (by simp) n9677_0_0t2
private theorem n9677_0_0j3 : SpanFeatureComponent (atomOwner ⟨9677,by decide⟩) 135 (⟨17821431,26214400,by decide,by decide⟩ : ℚ) (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9677_0_0v (by simp) n9677_0_0t3
private theorem n9677_0_0j5 : SpanFeatureComponent (atomOwner ⟨9677,by decide⟩) 135 (⟨17821431,26214400,by decide,by decide⟩ : ℚ) (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9677_0_0v (by simp) n9677_0_0t5
private theorem n9677_0_0j6 : SpanFeatureComponent (atomOwner ⟨9677,by decide⟩) 135 (⟨17821431,26214400,by decide,by decide⟩ : ℚ) (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9677_0_0v (fun _ => activeSpan135) n9677_0_0t6
private theorem n9677_0_0j7 : SpanFeatureComponent (atomOwner ⟨9677,by decide⟩) 135 (⟨17821431,26214400,by decide,by decide⟩ : ℚ) (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9677_0_0v (by simp) n9677_0_0t7
private theorem n9677_0_0j8 : SpanFeatureComponent (atomOwner ⟨9677,by decide⟩) 135 (⟨17821431,26214400,by decide,by decide⟩ : ℚ) (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9677_0_0v (by simp) n9677_0_0t8
private theorem n9677_0_0j9 : SpanFeatureComponent (atomOwner ⟨9677,by decide⟩) 135 (⟨17821431,26214400,by decide,by decide⟩ : ℚ) (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9677_0_0v (by simp) n9677_0_0t9
private theorem n9677_0_0j4 : SpanFeatureComponent (atomOwner ⟨9677,by decide⟩) 135 (⟨17821431,26214400,by decide,by decide⟩ : ℚ) (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9677_valid endpointValue9678_valid endpointPass9677_4
private theorem n9677_0_0j10 : SpanFeatureComponent (atomOwner ⟨9677,by decide⟩) 135 (⟨17821431,26214400,by decide,by decide⟩ : ℚ) (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9677_valid endpointValue9678_valid endpointPass9677_10
theorem atomReplay9677 : Numerics.SpanFeatureBounds (atomOwner ⟨9677,by decide⟩) (atomSpan ⟨9677,by decide⟩) (atomLeft ⟨9677,by decide⟩) (atomRight ⟨9677,by decide⟩) := by
  have hs : atomSpan ⟨9677,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9677,by decide⟩ = (⟨17821431,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9677,by decide⟩ = (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9677_0_0j0
  · exact n9677_0_0j1
  · exact n9677_0_0j2
  · exact n9677_0_0j3
  · exact n9677_0_0j4
  · exact n9677_0_0j5
  · exact n9677_0_0j6
  · exact n9677_0_0j7
  · exact n9677_0_0j8
  · exact n9677_0_0j9
  · exact n9677_0_0j10
private theorem n9678_0_0j0 : SpanFeatureComponent (atomOwner ⟨9678,by decide⟩) 135 (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) (⟨7518581,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9678_0_0v (by simp) n9678_0_0t0
private theorem n9678_0_0j1 : SpanFeatureComponent (atomOwner ⟨9678,by decide⟩) 135 (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) (⟨7518581,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9678_0_0v (by simp) n9678_0_0t1
private theorem n9678_0_0j2 : SpanFeatureComponent (atomOwner ⟨9678,by decide⟩) 135 (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) (⟨7518581,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9678_0_0v (by simp) n9678_0_0t2
private theorem n9678_0_0j3 : SpanFeatureComponent (atomOwner ⟨9678,by decide⟩) 135 (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) (⟨7518581,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9678_0_0v (by simp) n9678_0_0t3
private theorem n9678_0_0j5 : SpanFeatureComponent (atomOwner ⟨9678,by decide⟩) 135 (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) (⟨7518581,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9678_0_0v (by simp) n9678_0_0t5
private theorem n9678_0_0j6 : SpanFeatureComponent (atomOwner ⟨9678,by decide⟩) 135 (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) (⟨7518581,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9678_0_0v (fun _ => activeSpan135) n9678_0_0t6
private theorem n9678_0_0j7 : SpanFeatureComponent (atomOwner ⟨9678,by decide⟩) 135 (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) (⟨7518581,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9678_0_0v (by simp) n9678_0_0t7
private theorem n9678_0_0j8 : SpanFeatureComponent (atomOwner ⟨9678,by decide⟩) 135 (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) (⟨7518581,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9678_0_0v (by simp) n9678_0_0t8
private theorem n9678_0_0j9 : SpanFeatureComponent (atomOwner ⟨9678,by decide⟩) 135 (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) (⟨7518581,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9678_0_0v (by simp) n9678_0_0t9
private theorem n9678_0_0j4 : SpanFeatureComponent (atomOwner ⟨9678,by decide⟩) 135 (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) (⟨7518581,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9678_valid endpointValue9679_valid endpointPass9678_4
private theorem n9678_0_0j10 : SpanFeatureComponent (atomOwner ⟨9678,by decide⟩) 135 (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) (⟨7518581,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9678_valid endpointValue9679_valid endpointPass9678_10
theorem atomReplay9678 : Numerics.SpanFeatureBounds (atomOwner ⟨9678,by decide⟩) (atomSpan ⟨9678,by decide⟩) (atomLeft ⟨9678,by decide⟩) (atomRight ⟨9678,by decide⟩) := by
  have hs : atomSpan ⟨9678,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9678,by decide⟩ = (⟨3849471737,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9678,by decide⟩ = (⟨7518581,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9678_0_0j0
  · exact n9678_0_0j1
  · exact n9678_0_0j2
  · exact n9678_0_0j3
  · exact n9678_0_0j4
  · exact n9678_0_0j5
  · exact n9678_0_0j6
  · exact n9678_0_0j7
  · exact n9678_0_0j8
  · exact n9678_0_0j9
  · exact n9678_0_0j10
private theorem n9679_0_0j0 : SpanFeatureComponent (atomOwner ⟨9679,by decide⟩) 135 (⟨7518581,11059200,by decide,by decide⟩ : ℚ) (⟨28515217,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9679_0_0v (by simp) n9679_0_0t0
private theorem n9679_0_0j1 : SpanFeatureComponent (atomOwner ⟨9679,by decide⟩) 135 (⟨7518581,11059200,by decide,by decide⟩ : ℚ) (⟨28515217,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9679_0_0v (by simp) n9679_0_0t1
private theorem n9679_0_0j2 : SpanFeatureComponent (atomOwner ⟨9679,by decide⟩) 135 (⟨7518581,11059200,by decide,by decide⟩ : ℚ) (⟨28515217,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9679_0_0v (by simp) n9679_0_0t2
private theorem n9679_0_0j3 : SpanFeatureComponent (atomOwner ⟨9679,by decide⟩) 135 (⟨7518581,11059200,by decide,by decide⟩ : ℚ) (⟨28515217,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9679_0_0v (by simp) n9679_0_0t3
private theorem n9679_0_0j5 : SpanFeatureComponent (atomOwner ⟨9679,by decide⟩) 135 (⟨7518581,11059200,by decide,by decide⟩ : ℚ) (⟨28515217,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9679_0_0v (by simp) n9679_0_0t5
private theorem n9679_0_0j6 : SpanFeatureComponent (atomOwner ⟨9679,by decide⟩) 135 (⟨7518581,11059200,by decide,by decide⟩ : ℚ) (⟨28515217,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9679_0_0v (fun _ => activeSpan135) n9679_0_0t6
private theorem n9679_0_0j7 : SpanFeatureComponent (atomOwner ⟨9679,by decide⟩) 135 (⟨7518581,11059200,by decide,by decide⟩ : ℚ) (⟨28515217,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9679_0_0v (by simp) n9679_0_0t7
private theorem n9679_0_0j8 : SpanFeatureComponent (atomOwner ⟨9679,by decide⟩) 135 (⟨7518581,11059200,by decide,by decide⟩ : ℚ) (⟨28515217,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9679_0_0v (by simp) n9679_0_0t8
private theorem n9679_0_0j9 : SpanFeatureComponent (atomOwner ⟨9679,by decide⟩) 135 (⟨7518581,11059200,by decide,by decide⟩ : ℚ) (⟨28515217,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9679_0_0v (by simp) n9679_0_0t9
private theorem n9679_0_0j4 : SpanFeatureComponent (atomOwner ⟨9679,by decide⟩) 135 (⟨7518581,11059200,by decide,by decide⟩ : ℚ) (⟨28515217,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9679_valid endpointValue9680_valid endpointPass9679_4
private theorem n9679_0_0j10 : SpanFeatureComponent (atomOwner ⟨9679,by decide⟩) 135 (⟨7518581,11059200,by decide,by decide⟩ : ℚ) (⟨28515217,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9679_valid endpointValue9680_valid endpointPass9679_10
theorem atomReplay9679 : Numerics.SpanFeatureBounds (atomOwner ⟨9679,by decide⟩) (atomSpan ⟨9679,by decide⟩) (atomLeft ⟨9679,by decide⟩) (atomRight ⟨9679,by decide⟩) := by
  have hs : atomSpan ⟨9679,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9679,by decide⟩ = (⟨7518581,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9679,by decide⟩ = (⟨28515217,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9679_0_0j0
  · exact n9679_0_0j1
  · exact n9679_0_0j2
  · exact n9679_0_0j3
  · exact n9679_0_0j4
  · exact n9679_0_0j5
  · exact n9679_0_0j6
  · exact n9679_0_0j7
  · exact n9679_0_0j8
  · exact n9679_0_0j9
  · exact n9679_0_0j10
private theorem n9680_0_0j0 : SpanFeatureComponent (atomOwner ⟨9680,by decide⟩) 135 (⟨28515217,41943040,by decide,by decide⟩ : ℚ) (⟨19247971,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9680_0_0v (by simp) n9680_0_0t0
private theorem n9680_0_0j1 : SpanFeatureComponent (atomOwner ⟨9680,by decide⟩) 135 (⟨28515217,41943040,by decide,by decide⟩ : ℚ) (⟨19247971,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9680_0_0v (by simp) n9680_0_0t1
private theorem n9680_0_0j2 : SpanFeatureComponent (atomOwner ⟨9680,by decide⟩) 135 (⟨28515217,41943040,by decide,by decide⟩ : ℚ) (⟨19247971,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9680_0_0v (by simp) n9680_0_0t2
private theorem n9680_0_0j3 : SpanFeatureComponent (atomOwner ⟨9680,by decide⟩) 135 (⟨28515217,41943040,by decide,by decide⟩ : ℚ) (⟨19247971,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9680_0_0v (by simp) n9680_0_0t3
private theorem n9680_0_0j5 : SpanFeatureComponent (atomOwner ⟨9680,by decide⟩) 135 (⟨28515217,41943040,by decide,by decide⟩ : ℚ) (⟨19247971,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9680_0_0v (by simp) n9680_0_0t5
private theorem n9680_0_0j6 : SpanFeatureComponent (atomOwner ⟨9680,by decide⟩) 135 (⟨28515217,41943040,by decide,by decide⟩ : ℚ) (⟨19247971,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9680_0_0v (fun _ => activeSpan135) n9680_0_0t6
private theorem n9680_0_0j7 : SpanFeatureComponent (atomOwner ⟨9680,by decide⟩) 135 (⟨28515217,41943040,by decide,by decide⟩ : ℚ) (⟨19247971,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9680_0_0v (by simp) n9680_0_0t7
private theorem n9680_0_0j8 : SpanFeatureComponent (atomOwner ⟨9680,by decide⟩) 135 (⟨28515217,41943040,by decide,by decide⟩ : ℚ) (⟨19247971,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9680_0_0v (by simp) n9680_0_0t8
private theorem n9680_0_0j9 : SpanFeatureComponent (atomOwner ⟨9680,by decide⟩) 135 (⟨28515217,41943040,by decide,by decide⟩ : ℚ) (⟨19247971,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9680_0_0v (by simp) n9680_0_0t9
private theorem n9680_0_0j4 : SpanFeatureComponent (atomOwner ⟨9680,by decide⟩) 135 (⟨28515217,41943040,by decide,by decide⟩ : ℚ) (⟨19247971,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9680_valid endpointValue9681_valid endpointPass9680_4
private theorem n9680_0_0j10 : SpanFeatureComponent (atomOwner ⟨9680,by decide⟩) 135 (⟨28515217,41943040,by decide,by decide⟩ : ℚ) (⟨19247971,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9680_valid endpointValue9681_valid endpointPass9680_10
theorem atomReplay9680 : Numerics.SpanFeatureBounds (atomOwner ⟨9680,by decide⟩) (atomSpan ⟨9680,by decide⟩) (atomLeft ⟨9680,by decide⟩) (atomRight ⟨9680,by decide⟩) := by
  have hs : atomSpan ⟨9680,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9680,by decide⟩ = (⟨28515217,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9680,by decide⟩ = (⟨19247971,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9680_0_0j0
  · exact n9680_0_0j1
  · exact n9680_0_0j2
  · exact n9680_0_0j3
  · exact n9680_0_0j4
  · exact n9680_0_0j5
  · exact n9680_0_0j6
  · exact n9680_0_0j7
  · exact n9680_0_0j8
  · exact n9680_0_0j9
  · exact n9680_0_0j10
private theorem n9681_0_0j0 : SpanFeatureComponent (atomOwner ⟨9681,by decide⟩) 135 (⟨19247971,28311552,by decide,by decide⟩ : ℚ) (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9681_0_0v (by simp) n9681_0_0t0
private theorem n9681_0_0j1 : SpanFeatureComponent (atomOwner ⟨9681,by decide⟩) 135 (⟨19247971,28311552,by decide,by decide⟩ : ℚ) (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9681_0_0v (by simp) n9681_0_0t1
private theorem n9681_0_0j2 : SpanFeatureComponent (atomOwner ⟨9681,by decide⟩) 135 (⟨19247971,28311552,by decide,by decide⟩ : ℚ) (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9681_0_0v (by simp) n9681_0_0t2
private theorem n9681_0_0j3 : SpanFeatureComponent (atomOwner ⟨9681,by decide⟩) 135 (⟨19247971,28311552,by decide,by decide⟩ : ℚ) (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9681_0_0v (by simp) n9681_0_0t3
private theorem n9681_0_0j5 : SpanFeatureComponent (atomOwner ⟨9681,by decide⟩) 135 (⟨19247971,28311552,by decide,by decide⟩ : ℚ) (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9681_0_0v (by simp) n9681_0_0t5
private theorem n9681_0_0j6 : SpanFeatureComponent (atomOwner ⟨9681,by decide⟩) 135 (⟨19247971,28311552,by decide,by decide⟩ : ℚ) (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9681_0_0v (fun _ => activeSpan135) n9681_0_0t6
private theorem n9681_0_0j7 : SpanFeatureComponent (atomOwner ⟨9681,by decide⟩) 135 (⟨19247971,28311552,by decide,by decide⟩ : ℚ) (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9681_0_0v (by simp) n9681_0_0t7
private theorem n9681_0_0j8 : SpanFeatureComponent (atomOwner ⟨9681,by decide⟩) 135 (⟨19247971,28311552,by decide,by decide⟩ : ℚ) (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9681_0_0v (by simp) n9681_0_0t8
private theorem n9681_0_0j9 : SpanFeatureComponent (atomOwner ⟨9681,by decide⟩) 135 (⟨19247971,28311552,by decide,by decide⟩ : ℚ) (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9681_0_0v (by simp) n9681_0_0t9
private theorem n9681_0_0j4 : SpanFeatureComponent (atomOwner ⟨9681,by decide⟩) 135 (⟨19247971,28311552,by decide,by decide⟩ : ℚ) (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9681_valid endpointValue9682_valid endpointPass9681_4
private theorem n9681_0_0j10 : SpanFeatureComponent (atomOwner ⟨9681,by decide⟩) 135 (⟨19247971,28311552,by decide,by decide⟩ : ℚ) (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9681_valid endpointValue9682_valid endpointPass9681_10
theorem atomReplay9681 : Numerics.SpanFeatureBounds (atomOwner ⟨9681,by decide⟩) (atomSpan ⟨9681,by decide⟩) (atomLeft ⟨9681,by decide⟩) (atomRight ⟨9681,by decide⟩) := by
  have hs : atomSpan ⟨9681,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9681,by decide⟩ = (⟨19247971,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9681,by decide⟩ = (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9681_0_0j0
  · exact n9681_0_0j1
  · exact n9681_0_0j2
  · exact n9681_0_0j3
  · exact n9681_0_0j4
  · exact n9681_0_0j5
  · exact n9681_0_0j6
  · exact n9681_0_0j7
  · exact n9681_0_0j8
  · exact n9681_0_0j9
  · exact n9681_0_0j10
private theorem n9682_0_0j0 : SpanFeatureComponent (atomOwner ⟨9682,by decide⟩) 135 (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) (⟨2227819,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9682_0_0v (by simp) n9682_0_0t0
private theorem n9682_0_0j1 : SpanFeatureComponent (atomOwner ⟨9682,by decide⟩) 135 (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) (⟨2227819,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9682_0_0v (by simp) n9682_0_0t1
private theorem n9682_0_0j2 : SpanFeatureComponent (atomOwner ⟨9682,by decide⟩) 135 (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) (⟨2227819,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9682_0_0v (by simp) n9682_0_0t2
private theorem n9682_0_0j3 : SpanFeatureComponent (atomOwner ⟨9682,by decide⟩) 135 (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) (⟨2227819,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9682_0_0v (by simp) n9682_0_0t3
private theorem n9682_0_0j5 : SpanFeatureComponent (atomOwner ⟨9682,by decide⟩) 135 (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) (⟨2227819,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9682_0_0v (by simp) n9682_0_0t5
private theorem n9682_0_0j6 : SpanFeatureComponent (atomOwner ⟨9682,by decide⟩) 135 (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) (⟨2227819,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9682_0_0v (fun _ => activeSpan135) n9682_0_0t6
private theorem n9682_0_0j7 : SpanFeatureComponent (atomOwner ⟨9682,by decide⟩) 135 (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) (⟨2227819,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9682_0_0v (by simp) n9682_0_0t7
private theorem n9682_0_0j8 : SpanFeatureComponent (atomOwner ⟨9682,by decide⟩) 135 (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) (⟨2227819,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9682_0_0v (by simp) n9682_0_0t8
private theorem n9682_0_0j9 : SpanFeatureComponent (atomOwner ⟨9682,by decide⟩) 135 (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) (⟨2227819,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9682_0_0v (by simp) n9682_0_0t9
private theorem n9682_0_0j4 : SpanFeatureComponent (atomOwner ⟨9682,by decide⟩) 135 (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) (⟨2227819,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9682_valid endpointValue9683_valid endpointPass9682_4
private theorem n9682_0_0j10 : SpanFeatureComponent (atomOwner ⟨9682,by decide⟩) 135 (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) (⟨2227819,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9682_valid endpointValue9683_valid endpointPass9682_10
theorem atomReplay9682 : Numerics.SpanFeatureBounds (atomOwner ⟨9682,by decide⟩) (atomSpan ⟨9682,by decide⟩) (atomLeft ⟨9682,by decide⟩) (atomRight ⟨9682,by decide⟩) := by
  have hs : atomSpan ⟨9682,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9682,by decide⟩ = (⟨3849633181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9682,by decide⟩ = (⟨2227819,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9682_0_0j0
  · exact n9682_0_0j1
  · exact n9682_0_0j2
  · exact n9682_0_0j3
  · exact n9682_0_0j4
  · exact n9682_0_0j5
  · exact n9682_0_0j6
  · exact n9682_0_0j7
  · exact n9682_0_0j8
  · exact n9682_0_0j9
  · exact n9682_0_0j10
private theorem n9683_0_0j0 : SpanFeatureComponent (atomOwner ⟨9683,by decide⟩) 135 (⟨2227819,3276800,by decide,by decide⟩ : ℚ) (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9683_0_0v (by simp) n9683_0_0t0
private theorem n9683_0_0j1 : SpanFeatureComponent (atomOwner ⟨9683,by decide⟩) 135 (⟨2227819,3276800,by decide,by decide⟩ : ℚ) (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9683_0_0v (by simp) n9683_0_0t1
private theorem n9683_0_0j2 : SpanFeatureComponent (atomOwner ⟨9683,by decide⟩) 135 (⟨2227819,3276800,by decide,by decide⟩ : ℚ) (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9683_0_0v (by simp) n9683_0_0t2
private theorem n9683_0_0j3 : SpanFeatureComponent (atomOwner ⟨9683,by decide⟩) 135 (⟨2227819,3276800,by decide,by decide⟩ : ℚ) (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9683_0_0v (by simp) n9683_0_0t3
private theorem n9683_0_0j5 : SpanFeatureComponent (atomOwner ⟨9683,by decide⟩) 135 (⟨2227819,3276800,by decide,by decide⟩ : ℚ) (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9683_0_0v (by simp) n9683_0_0t5
private theorem n9683_0_0j6 : SpanFeatureComponent (atomOwner ⟨9683,by decide⟩) 135 (⟨2227819,3276800,by decide,by decide⟩ : ℚ) (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9683_0_0v (fun _ => activeSpan135) n9683_0_0t6
private theorem n9683_0_0j7 : SpanFeatureComponent (atomOwner ⟨9683,by decide⟩) 135 (⟨2227819,3276800,by decide,by decide⟩ : ℚ) (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9683_0_0v (by simp) n9683_0_0t7
private theorem n9683_0_0j8 : SpanFeatureComponent (atomOwner ⟨9683,by decide⟩) 135 (⟨2227819,3276800,by decide,by decide⟩ : ℚ) (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9683_0_0v (by simp) n9683_0_0t8
private theorem n9683_0_0j9 : SpanFeatureComponent (atomOwner ⟨9683,by decide⟩) 135 (⟨2227819,3276800,by decide,by decide⟩ : ℚ) (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9683_0_0v (by simp) n9683_0_0t9
private theorem n9683_0_0j4 : SpanFeatureComponent (atomOwner ⟨9683,by decide⟩) 135 (⟨2227819,3276800,by decide,by decide⟩ : ℚ) (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9683_valid endpointValue9684_valid endpointPass9683_4
private theorem n9683_0_0j10 : SpanFeatureComponent (atomOwner ⟨9683,by decide⟩) 135 (⟨2227819,3276800,by decide,by decide⟩ : ℚ) (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9683_valid endpointValue9684_valid endpointPass9683_10
theorem atomReplay9683 : Numerics.SpanFeatureBounds (atomOwner ⟨9683,by decide⟩) (atomSpan ⟨9683,by decide⟩) (atomLeft ⟨9683,by decide⟩) (atomRight ⟨9683,by decide⟩) := by
  have hs : atomSpan ⟨9683,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9683,by decide⟩ = (⟨2227819,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9683,by decide⟩ = (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9683_0_0j0
  · exact n9683_0_0j1
  · exact n9683_0_0j2
  · exact n9683_0_0j3
  · exact n9683_0_0j4
  · exact n9683_0_0j5
  · exact n9683_0_0j6
  · exact n9683_0_0j7
  · exact n9683_0_0j8
  · exact n9683_0_0j9
  · exact n9683_0_0j10
private theorem n9684_0_0j0 : SpanFeatureComponent (atomOwner ⟨9684,by decide⟩) 135 (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) (⟨96243613,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9684_0_0v (by simp) n9684_0_0t0
private theorem n9684_0_0j1 : SpanFeatureComponent (atomOwner ⟨9684,by decide⟩) 135 (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) (⟨96243613,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9684_0_0v (by simp) n9684_0_0t1
private theorem n9684_0_0j2 : SpanFeatureComponent (atomOwner ⟨9684,by decide⟩) 135 (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) (⟨96243613,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9684_0_0v (by simp) n9684_0_0t2
private theorem n9684_0_0j3 : SpanFeatureComponent (atomOwner ⟨9684,by decide⟩) 135 (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) (⟨96243613,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9684_0_0v (by simp) n9684_0_0t3
private theorem n9684_0_0j5 : SpanFeatureComponent (atomOwner ⟨9684,by decide⟩) 135 (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) (⟨96243613,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9684_0_0v (by simp) n9684_0_0t5
private theorem n9684_0_0j6 : SpanFeatureComponent (atomOwner ⟨9684,by decide⟩) 135 (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) (⟨96243613,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9684_0_0v (fun _ => activeSpan135) n9684_0_0t6
private theorem n9684_0_0j7 : SpanFeatureComponent (atomOwner ⟨9684,by decide⟩) 135 (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) (⟨96243613,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9684_0_0v (by simp) n9684_0_0t7
private theorem n9684_0_0j8 : SpanFeatureComponent (atomOwner ⟨9684,by decide⟩) 135 (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) (⟨96243613,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9684_0_0v (by simp) n9684_0_0t8
private theorem n9684_0_0j9 : SpanFeatureComponent (atomOwner ⟨9684,by decide⟩) 135 (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) (⟨96243613,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9684_0_0v (by simp) n9684_0_0t9
private theorem n9684_0_0j4 : SpanFeatureComponent (atomOwner ⟨9684,by decide⟩) 135 (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) (⟨96243613,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9684_valid endpointValue9685_valid endpointPass9684_4
private theorem n9684_0_0j10 : SpanFeatureComponent (atomOwner ⟨9684,by decide⟩) 135 (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) (⟨96243613,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9684_valid endpointValue9685_valid endpointPass9684_10
theorem atomReplay9684 : Numerics.SpanFeatureBounds (atomOwner ⟨9684,by decide⟩) (atomSpan ⟨9684,by decide⟩) (atomLeft ⟨9684,by decide⟩) (atomRight ⟨9684,by decide⟩) := by
  have hs : atomSpan ⟨9684,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9684,by decide⟩ = (⟨3849708347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9684,by decide⟩ = (⟨96243613,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9684_0_0j0
  · exact n9684_0_0j1
  · exact n9684_0_0j2
  · exact n9684_0_0j3
  · exact n9684_0_0j4
  · exact n9684_0_0j5
  · exact n9684_0_0j6
  · exact n9684_0_0j7
  · exact n9684_0_0j8
  · exact n9684_0_0j9
  · exact n9684_0_0j10
private theorem n9685_0_0j0 : SpanFeatureComponent (atomOwner ⟨9685,by decide⟩) 135 (⟨96243613,141557760,by decide,by decide⟩ : ℚ) (⟨28516887,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9685_0_0v (by simp) n9685_0_0t0
private theorem n9685_0_0j1 : SpanFeatureComponent (atomOwner ⟨9685,by decide⟩) 135 (⟨96243613,141557760,by decide,by decide⟩ : ℚ) (⟨28516887,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9685_0_0v (by simp) n9685_0_0t1
private theorem n9685_0_0j2 : SpanFeatureComponent (atomOwner ⟨9685,by decide⟩) 135 (⟨96243613,141557760,by decide,by decide⟩ : ℚ) (⟨28516887,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9685_0_0v (by simp) n9685_0_0t2
private theorem n9685_0_0j3 : SpanFeatureComponent (atomOwner ⟨9685,by decide⟩) 135 (⟨96243613,141557760,by decide,by decide⟩ : ℚ) (⟨28516887,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9685_0_0v (by simp) n9685_0_0t3
private theorem n9685_0_0j5 : SpanFeatureComponent (atomOwner ⟨9685,by decide⟩) 135 (⟨96243613,141557760,by decide,by decide⟩ : ℚ) (⟨28516887,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9685_0_0v (by simp) n9685_0_0t5
private theorem n9685_0_0j6 : SpanFeatureComponent (atomOwner ⟨9685,by decide⟩) 135 (⟨96243613,141557760,by decide,by decide⟩ : ℚ) (⟨28516887,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9685_0_0v (fun _ => activeSpan135) n9685_0_0t6
private theorem n9685_0_0j7 : SpanFeatureComponent (atomOwner ⟨9685,by decide⟩) 135 (⟨96243613,141557760,by decide,by decide⟩ : ℚ) (⟨28516887,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9685_0_0v (by simp) n9685_0_0t7
private theorem n9685_0_0j8 : SpanFeatureComponent (atomOwner ⟨9685,by decide⟩) 135 (⟨96243613,141557760,by decide,by decide⟩ : ℚ) (⟨28516887,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9685_0_0v (by simp) n9685_0_0t8
private theorem n9685_0_0j9 : SpanFeatureComponent (atomOwner ⟨9685,by decide⟩) 135 (⟨96243613,141557760,by decide,by decide⟩ : ℚ) (⟨28516887,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9685_0_0v (by simp) n9685_0_0t9
private theorem n9685_0_0j4 : SpanFeatureComponent (atomOwner ⟨9685,by decide⟩) 135 (⟨96243613,141557760,by decide,by decide⟩ : ℚ) (⟨28516887,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9685_valid endpointValue9686_valid endpointPass9685_4
private theorem n9685_0_0j10 : SpanFeatureComponent (atomOwner ⟨9685,by decide⟩) 135 (⟨96243613,141557760,by decide,by decide⟩ : ℚ) (⟨28516887,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9685_valid endpointValue9686_valid endpointPass9685_10
theorem atomReplay9685 : Numerics.SpanFeatureBounds (atomOwner ⟨9685,by decide⟩) (atomSpan ⟨9685,by decide⟩) (atomLeft ⟨9685,by decide⟩) (atomRight ⟨9685,by decide⟩) := by
  have hs : atomSpan ⟨9685,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9685,by decide⟩ = (⟨96243613,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9685,by decide⟩ = (⟨28516887,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9685_0_0j0
  · exact n9685_0_0j1
  · exact n9685_0_0j2
  · exact n9685_0_0j3
  · exact n9685_0_0j4
  · exact n9685_0_0j5
  · exact n9685_0_0j6
  · exact n9685_0_0j7
  · exact n9685_0_0j8
  · exact n9685_0_0j9
  · exact n9685_0_0j10
private theorem n9686_0_0j0 : SpanFeatureComponent (atomOwner ⟨9686,by decide⟩) 135 (⟨28516887,41943040,by decide,by decide⟩ : ℚ) (⟨117487,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9686_0_0v (by simp) n9686_0_0t0
private theorem n9686_0_0j1 : SpanFeatureComponent (atomOwner ⟨9686,by decide⟩) 135 (⟨28516887,41943040,by decide,by decide⟩ : ℚ) (⟨117487,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9686_0_0v (by simp) n9686_0_0t1
private theorem n9686_0_0j2 : SpanFeatureComponent (atomOwner ⟨9686,by decide⟩) 135 (⟨28516887,41943040,by decide,by decide⟩ : ℚ) (⟨117487,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9686_0_0v (by simp) n9686_0_0t2
private theorem n9686_0_0j3 : SpanFeatureComponent (atomOwner ⟨9686,by decide⟩) 135 (⟨28516887,41943040,by decide,by decide⟩ : ℚ) (⟨117487,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9686_0_0v (by simp) n9686_0_0t3
private theorem n9686_0_0j5 : SpanFeatureComponent (atomOwner ⟨9686,by decide⟩) 135 (⟨28516887,41943040,by decide,by decide⟩ : ℚ) (⟨117487,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9686_0_0v (by simp) n9686_0_0t5
private theorem n9686_0_0j6 : SpanFeatureComponent (atomOwner ⟨9686,by decide⟩) 135 (⟨28516887,41943040,by decide,by decide⟩ : ℚ) (⟨117487,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9686_0_0v (fun _ => activeSpan135) n9686_0_0t6
private theorem n9686_0_0j7 : SpanFeatureComponent (atomOwner ⟨9686,by decide⟩) 135 (⟨28516887,41943040,by decide,by decide⟩ : ℚ) (⟨117487,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9686_0_0v (by simp) n9686_0_0t7
private theorem n9686_0_0j8 : SpanFeatureComponent (atomOwner ⟨9686,by decide⟩) 135 (⟨28516887,41943040,by decide,by decide⟩ : ℚ) (⟨117487,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9686_0_0v (by simp) n9686_0_0t8
private theorem n9686_0_0j9 : SpanFeatureComponent (atomOwner ⟨9686,by decide⟩) 135 (⟨28516887,41943040,by decide,by decide⟩ : ℚ) (⟨117487,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9686_0_0v (by simp) n9686_0_0t9
private theorem n9686_0_0j4 : SpanFeatureComponent (atomOwner ⟨9686,by decide⟩) 135 (⟨28516887,41943040,by decide,by decide⟩ : ℚ) (⟨117487,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9686_valid endpointValue9687_valid endpointPass9686_4
private theorem n9686_0_0j10 : SpanFeatureComponent (atomOwner ⟨9686,by decide⟩) 135 (⟨28516887,41943040,by decide,by decide⟩ : ℚ) (⟨117487,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9686_valid endpointValue9687_valid endpointPass9686_10
theorem atomReplay9686 : Numerics.SpanFeatureBounds (atomOwner ⟨9686,by decide⟩) (atomSpan ⟨9686,by decide⟩) (atomLeft ⟨9686,by decide⟩) (atomRight ⟨9686,by decide⟩) := by
  have hs : atomSpan ⟨9686,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9686,by decide⟩ = (⟨28516887,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9686,by decide⟩ = (⟨117487,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9686_0_0j0
  · exact n9686_0_0j1
  · exact n9686_0_0j2
  · exact n9686_0_0j3
  · exact n9686_0_0j4
  · exact n9686_0_0j5
  · exact n9686_0_0j6
  · exact n9686_0_0j7
  · exact n9686_0_0j8
  · exact n9686_0_0j9
  · exact n9686_0_0j10
private theorem n9687_0_0j0 : SpanFeatureComponent (atomOwner ⟨9687,by decide⟩) 135 (⟨117487,172800,by decide,by decide⟩ : ℚ) (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9687_0_0v (by simp) n9687_0_0t0
private theorem n9687_0_0j1 : SpanFeatureComponent (atomOwner ⟨9687,by decide⟩) 135 (⟨117487,172800,by decide,by decide⟩ : ℚ) (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9687_0_0v (by simp) n9687_0_0t1
private theorem n9687_0_0j2 : SpanFeatureComponent (atomOwner ⟨9687,by decide⟩) 135 (⟨117487,172800,by decide,by decide⟩ : ℚ) (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9687_0_0v (by simp) n9687_0_0t2
private theorem n9687_0_0j3 : SpanFeatureComponent (atomOwner ⟨9687,by decide⟩) 135 (⟨117487,172800,by decide,by decide⟩ : ℚ) (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9687_0_0v (by simp) n9687_0_0t3
private theorem n9687_0_0j5 : SpanFeatureComponent (atomOwner ⟨9687,by decide⟩) 135 (⟨117487,172800,by decide,by decide⟩ : ℚ) (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9687_0_0v (by simp) n9687_0_0t5
private theorem n9687_0_0j6 : SpanFeatureComponent (atomOwner ⟨9687,by decide⟩) 135 (⟨117487,172800,by decide,by decide⟩ : ℚ) (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9687_0_0v (fun _ => activeSpan135) n9687_0_0t6
private theorem n9687_0_0j7 : SpanFeatureComponent (atomOwner ⟨9687,by decide⟩) 135 (⟨117487,172800,by decide,by decide⟩ : ℚ) (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9687_0_0v (by simp) n9687_0_0t7
private theorem n9687_0_0j8 : SpanFeatureComponent (atomOwner ⟨9687,by decide⟩) 135 (⟨117487,172800,by decide,by decide⟩ : ℚ) (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9687_0_0v (by simp) n9687_0_0t8
private theorem n9687_0_0j9 : SpanFeatureComponent (atomOwner ⟨9687,by decide⟩) 135 (⟨117487,172800,by decide,by decide⟩ : ℚ) (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9687_0_0v (by simp) n9687_0_0t9
private theorem n9687_0_0j4 : SpanFeatureComponent (atomOwner ⟨9687,by decide⟩) 135 (⟨117487,172800,by decide,by decide⟩ : ℚ) (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9687_valid endpointValue9688_valid endpointPass9687_4
private theorem n9687_0_0j10 : SpanFeatureComponent (atomOwner ⟨9687,by decide⟩) 135 (⟨117487,172800,by decide,by decide⟩ : ℚ) (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9687_valid endpointValue9688_valid endpointPass9687_10
theorem atomReplay9687 : Numerics.SpanFeatureBounds (atomOwner ⟨9687,by decide⟩) (atomSpan ⟨9687,by decide⟩) (atomLeft ⟨9687,by decide⟩) (atomRight ⟨9687,by decide⟩) := by
  have hs : atomSpan ⟨9687,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9687,by decide⟩ = (⟨117487,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9687,by decide⟩ = (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9687_0_0j0
  · exact n9687_0_0j1
  · exact n9687_0_0j2
  · exact n9687_0_0j3
  · exact n9687_0_0j4
  · exact n9687_0_0j5
  · exact n9687_0_0j6
  · exact n9687_0_0j7
  · exact n9687_0_0j8
  · exact n9687_0_0j9
  · exact n9687_0_0j10
private theorem n9688_0_0j0 : SpanFeatureComponent (atomOwner ⟨9688,by decide⟩) 135 (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) (⟨17823517,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9688_0_0v (by simp) n9688_0_0t0
private theorem n9688_0_0j1 : SpanFeatureComponent (atomOwner ⟨9688,by decide⟩) 135 (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) (⟨17823517,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9688_0_0v (by simp) n9688_0_0t1
private theorem n9688_0_0j2 : SpanFeatureComponent (atomOwner ⟨9688,by decide⟩) 135 (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) (⟨17823517,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9688_0_0v (by simp) n9688_0_0t2
private theorem n9688_0_0j3 : SpanFeatureComponent (atomOwner ⟨9688,by decide⟩) 135 (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) (⟨17823517,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9688_0_0v (by simp) n9688_0_0t3
private theorem n9688_0_0j5 : SpanFeatureComponent (atomOwner ⟨9688,by decide⟩) 135 (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) (⟨17823517,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9688_0_0v (by simp) n9688_0_0t5
private theorem n9688_0_0j6 : SpanFeatureComponent (atomOwner ⟨9688,by decide⟩) 135 (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) (⟨17823517,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9688_0_0v (fun _ => activeSpan135) n9688_0_0t6
private theorem n9688_0_0j7 : SpanFeatureComponent (atomOwner ⟨9688,by decide⟩) 135 (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) (⟨17823517,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9688_0_0v (by simp) n9688_0_0t7
private theorem n9688_0_0j8 : SpanFeatureComponent (atomOwner ⟨9688,by decide⟩) 135 (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) (⟨17823517,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9688_0_0v (by simp) n9688_0_0t8
private theorem n9688_0_0j9 : SpanFeatureComponent (atomOwner ⟨9688,by decide⟩) 135 (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) (⟨17823517,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9688_0_0v (by simp) n9688_0_0t9
private theorem n9688_0_0j4 : SpanFeatureComponent (atomOwner ⟨9688,by decide⟩) 135 (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) (⟨17823517,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9688_valid endpointValue9689_valid endpointPass9688_4
private theorem n9688_0_0j10 : SpanFeatureComponent (atomOwner ⟨9688,by decide⟩) 135 (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) (⟨17823517,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9688_valid endpointValue9689_valid endpointPass9688_10
theorem atomReplay9688 : Numerics.SpanFeatureBounds (atomOwner ⟨9688,by decide⟩) (atomSpan ⟨9688,by decide⟩) (atomLeft ⟨9688,by decide⟩) (atomRight ⟨9688,by decide⟩) := by
  have hs : atomSpan ⟨9688,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9688,by decide⟩ = (⟨3849847327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9688,by decide⟩ = (⟨17823517,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9688_0_0j0
  · exact n9688_0_0j1
  · exact n9688_0_0j2
  · exact n9688_0_0j3
  · exact n9688_0_0j4
  · exact n9688_0_0j5
  · exact n9688_0_0j6
  · exact n9688_0_0j7
  · exact n9688_0_0j8
  · exact n9688_0_0j9
  · exact n9688_0_0j10
private theorem n9689_0_0j0 : SpanFeatureComponent (atomOwner ⟨9689,by decide⟩) 135 (⟨17823517,26214400,by decide,by decide⟩ : ℚ) (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9689_0_0v (by simp) n9689_0_0t0
private theorem n9689_0_0j1 : SpanFeatureComponent (atomOwner ⟨9689,by decide⟩) 135 (⟨17823517,26214400,by decide,by decide⟩ : ℚ) (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9689_0_0v (by simp) n9689_0_0t1
private theorem n9689_0_0j2 : SpanFeatureComponent (atomOwner ⟨9689,by decide⟩) 135 (⟨17823517,26214400,by decide,by decide⟩ : ℚ) (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9689_0_0v (by simp) n9689_0_0t2
private theorem n9689_0_0j3 : SpanFeatureComponent (atomOwner ⟨9689,by decide⟩) 135 (⟨17823517,26214400,by decide,by decide⟩ : ℚ) (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9689_0_0v (by simp) n9689_0_0t3
private theorem n9689_0_0j5 : SpanFeatureComponent (atomOwner ⟨9689,by decide⟩) 135 (⟨17823517,26214400,by decide,by decide⟩ : ℚ) (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9689_0_0v (by simp) n9689_0_0t5
private theorem n9689_0_0j6 : SpanFeatureComponent (atomOwner ⟨9689,by decide⟩) 135 (⟨17823517,26214400,by decide,by decide⟩ : ℚ) (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9689_0_0v (fun _ => activeSpan135) n9689_0_0t6
private theorem n9689_0_0j7 : SpanFeatureComponent (atomOwner ⟨9689,by decide⟩) 135 (⟨17823517,26214400,by decide,by decide⟩ : ℚ) (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9689_0_0v (by simp) n9689_0_0t7
private theorem n9689_0_0j8 : SpanFeatureComponent (atomOwner ⟨9689,by decide⟩) 135 (⟨17823517,26214400,by decide,by decide⟩ : ℚ) (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9689_0_0v (by simp) n9689_0_0t8
private theorem n9689_0_0j9 : SpanFeatureComponent (atomOwner ⟨9689,by decide⟩) 135 (⟨17823517,26214400,by decide,by decide⟩ : ℚ) (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9689_0_0v (by simp) n9689_0_0t9
private theorem n9689_0_0j4 : SpanFeatureComponent (atomOwner ⟨9689,by decide⟩) 135 (⟨17823517,26214400,by decide,by decide⟩ : ℚ) (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9689_valid endpointValue9690_valid endpointPass9689_4
private theorem n9689_0_0j10 : SpanFeatureComponent (atomOwner ⟨9689,by decide⟩) 135 (⟨17823517,26214400,by decide,by decide⟩ : ℚ) (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9689_valid endpointValue9690_valid endpointPass9689_10
theorem atomReplay9689 : Numerics.SpanFeatureBounds (atomOwner ⟨9689,by decide⟩) (atomSpan ⟨9689,by decide⟩) (atomLeft ⟨9689,by decide⟩) (atomRight ⟨9689,by decide⟩) := by
  have hs : atomSpan ⟨9689,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9689,by decide⟩ = (⟨17823517,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9689,by decide⟩ = (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9689_0_0j0
  · exact n9689_0_0j1
  · exact n9689_0_0j2
  · exact n9689_0_0j3
  · exact n9689_0_0j4
  · exact n9689_0_0j5
  · exact n9689_0_0j6
  · exact n9689_0_0j7
  · exact n9689_0_0j8
  · exact n9689_0_0j9
  · exact n9689_0_0j10
private theorem n9690_0_0j0 : SpanFeatureComponent (atomOwner ⟨9690,by decide⟩) 135 (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) (⟨12031067,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9690_0_0v (by simp) n9690_0_0t0
private theorem n9690_0_0j1 : SpanFeatureComponent (atomOwner ⟨9690,by decide⟩) 135 (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) (⟨12031067,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9690_0_0v (by simp) n9690_0_0t1
private theorem n9690_0_0j2 : SpanFeatureComponent (atomOwner ⟨9690,by decide⟩) 135 (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) (⟨12031067,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9690_0_0v (by simp) n9690_0_0t2
private theorem n9690_0_0j3 : SpanFeatureComponent (atomOwner ⟨9690,by decide⟩) 135 (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) (⟨12031067,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9690_0_0v (by simp) n9690_0_0t3
private theorem n9690_0_0j5 : SpanFeatureComponent (atomOwner ⟨9690,by decide⟩) 135 (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) (⟨12031067,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9690_0_0v (by simp) n9690_0_0t5
private theorem n9690_0_0j6 : SpanFeatureComponent (atomOwner ⟨9690,by decide⟩) 135 (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) (⟨12031067,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9690_0_0v (fun _ => activeSpan135) n9690_0_0t6
private theorem n9690_0_0j7 : SpanFeatureComponent (atomOwner ⟨9690,by decide⟩) 135 (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) (⟨12031067,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9690_0_0v (by simp) n9690_0_0t7
private theorem n9690_0_0j8 : SpanFeatureComponent (atomOwner ⟨9690,by decide⟩) 135 (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) (⟨12031067,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9690_0_0v (by simp) n9690_0_0t8
private theorem n9690_0_0j9 : SpanFeatureComponent (atomOwner ⟨9690,by decide⟩) 135 (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) (⟨12031067,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9690_0_0v (by simp) n9690_0_0t9
private theorem n9690_0_0j4 : SpanFeatureComponent (atomOwner ⟨9690,by decide⟩) 135 (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) (⟨12031067,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9690_valid endpointValue9691_valid endpointPass9690_4
private theorem n9690_0_0j10 : SpanFeatureComponent (atomOwner ⟨9690,by decide⟩) 135 (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) (⟨12031067,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9690_valid endpointValue9691_valid endpointPass9690_10
theorem atomReplay9690 : Numerics.SpanFeatureBounds (atomOwner ⟨9690,by decide⟩) (atomSpan ⟨9690,by decide⟩) (atomLeft ⟨9690,by decide⟩) (atomRight ⟨9690,by decide⟩) := by
  have hs : atomSpan ⟨9690,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9690,by decide⟩ = (⟨769982209,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9690,by decide⟩ = (⟨12031067,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9690_0_0j0
  · exact n9690_0_0j1
  · exact n9690_0_0j2
  · exact n9690_0_0j3
  · exact n9690_0_0j4
  · exact n9690_0_0j5
  · exact n9690_0_0j6
  · exact n9690_0_0j7
  · exact n9690_0_0j8
  · exact n9690_0_0j9
  · exact n9690_0_0j10
private theorem n9691_0_0j0 : SpanFeatureComponent (atomOwner ⟨9691,by decide⟩) 135 (⟨12031067,17694720,by decide,by decide⟩ : ℚ) (⟨142591513,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9691_0_0v (by simp) n9691_0_0t0
private theorem n9691_0_0j1 : SpanFeatureComponent (atomOwner ⟨9691,by decide⟩) 135 (⟨12031067,17694720,by decide,by decide⟩ : ℚ) (⟨142591513,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9691_0_0v (by simp) n9691_0_0t1
private theorem n9691_0_0j2 : SpanFeatureComponent (atomOwner ⟨9691,by decide⟩) 135 (⟨12031067,17694720,by decide,by decide⟩ : ℚ) (⟨142591513,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9691_0_0v (by simp) n9691_0_0t2
private theorem n9691_0_0j3 : SpanFeatureComponent (atomOwner ⟨9691,by decide⟩) 135 (⟨12031067,17694720,by decide,by decide⟩ : ℚ) (⟨142591513,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9691_0_0v (by simp) n9691_0_0t3
private theorem n9691_0_0j5 : SpanFeatureComponent (atomOwner ⟨9691,by decide⟩) 135 (⟨12031067,17694720,by decide,by decide⟩ : ℚ) (⟨142591513,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9691_0_0v (by simp) n9691_0_0t5
private theorem n9691_0_0j6 : SpanFeatureComponent (atomOwner ⟨9691,by decide⟩) 135 (⟨12031067,17694720,by decide,by decide⟩ : ℚ) (⟨142591513,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9691_0_0v (fun _ => activeSpan135) n9691_0_0t6
private theorem n9691_0_0j7 : SpanFeatureComponent (atomOwner ⟨9691,by decide⟩) 135 (⟨12031067,17694720,by decide,by decide⟩ : ℚ) (⟨142591513,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9691_0_0v (by simp) n9691_0_0t7
private theorem n9691_0_0j8 : SpanFeatureComponent (atomOwner ⟨9691,by decide⟩) 135 (⟨12031067,17694720,by decide,by decide⟩ : ℚ) (⟨142591513,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9691_0_0v (by simp) n9691_0_0t8
private theorem n9691_0_0j9 : SpanFeatureComponent (atomOwner ⟨9691,by decide⟩) 135 (⟨12031067,17694720,by decide,by decide⟩ : ℚ) (⟨142591513,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9691_0_0v (by simp) n9691_0_0t9
private theorem n9691_0_0j4 : SpanFeatureComponent (atomOwner ⟨9691,by decide⟩) 135 (⟨12031067,17694720,by decide,by decide⟩ : ℚ) (⟨142591513,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9691_valid endpointValue9692_valid endpointPass9691_4
private theorem n9691_0_0j10 : SpanFeatureComponent (atomOwner ⟨9691,by decide⟩) 135 (⟨12031067,17694720,by decide,by decide⟩ : ℚ) (⟨142591513,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9691_valid endpointValue9692_valid endpointPass9691_10
theorem atomReplay9691 : Numerics.SpanFeatureBounds (atomOwner ⟨9691,by decide⟩) (atomSpan ⟨9691,by decide⟩) (atomLeft ⟨9691,by decide⟩) (atomRight ⟨9691,by decide⟩) := by
  have hs : atomSpan ⟨9691,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9691,by decide⟩ = (⟨12031067,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9691,by decide⟩ = (⟨142591513,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9691_0_0j0
  · exact n9691_0_0j1
  · exact n9691_0_0j2
  · exact n9691_0_0j3
  · exact n9691_0_0j4
  · exact n9691_0_0j5
  · exact n9691_0_0j6
  · exact n9691_0_0j7
  · exact n9691_0_0j8
  · exact n9691_0_0j9
  · exact n9691_0_0j10
private theorem n9692_0_0j0 : SpanFeatureComponent (atomOwner ⟨9692,by decide⟩) 135 (⟨142591513,209715200,by decide,by decide⟩ : ℚ) (⟨481249909,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9692_0_0v (by simp) n9692_0_0t0
private theorem n9692_0_0j1 : SpanFeatureComponent (atomOwner ⟨9692,by decide⟩) 135 (⟨142591513,209715200,by decide,by decide⟩ : ℚ) (⟨481249909,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9692_0_0v (by simp) n9692_0_0t1
private theorem n9692_0_0j2 : SpanFeatureComponent (atomOwner ⟨9692,by decide⟩) 135 (⟨142591513,209715200,by decide,by decide⟩ : ℚ) (⟨481249909,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9692_0_0v (by simp) n9692_0_0t2
private theorem n9692_0_0j3 : SpanFeatureComponent (atomOwner ⟨9692,by decide⟩) 135 (⟨142591513,209715200,by decide,by decide⟩ : ℚ) (⟨481249909,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9692_0_0v (by simp) n9692_0_0t3
private theorem n9692_0_0j5 : SpanFeatureComponent (atomOwner ⟨9692,by decide⟩) 135 (⟨142591513,209715200,by decide,by decide⟩ : ℚ) (⟨481249909,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9692_0_0v (by simp) n9692_0_0t5
private theorem n9692_0_0j6 : SpanFeatureComponent (atomOwner ⟨9692,by decide⟩) 135 (⟨142591513,209715200,by decide,by decide⟩ : ℚ) (⟨481249909,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9692_0_0v (fun _ => activeSpan135) n9692_0_0t6
private theorem n9692_0_0j7 : SpanFeatureComponent (atomOwner ⟨9692,by decide⟩) 135 (⟨142591513,209715200,by decide,by decide⟩ : ℚ) (⟨481249909,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9692_0_0v (by simp) n9692_0_0t7
private theorem n9692_0_0j8 : SpanFeatureComponent (atomOwner ⟨9692,by decide⟩) 135 (⟨142591513,209715200,by decide,by decide⟩ : ℚ) (⟨481249909,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9692_0_0v (by simp) n9692_0_0t8
private theorem n9692_0_0j9 : SpanFeatureComponent (atomOwner ⟨9692,by decide⟩) 135 (⟨142591513,209715200,by decide,by decide⟩ : ℚ) (⟨481249909,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9692_0_0v (by simp) n9692_0_0t9
private theorem n9692_0_0j4 : SpanFeatureComponent (atomOwner ⟨9692,by decide⟩) 135 (⟨142591513,209715200,by decide,by decide⟩ : ℚ) (⟨481249909,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9692_valid endpointValue9693_valid endpointPass9692_4
private theorem n9692_0_0j10 : SpanFeatureComponent (atomOwner ⟨9692,by decide⟩) 135 (⟨142591513,209715200,by decide,by decide⟩ : ℚ) (⟨481249909,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9692_valid endpointValue9693_valid endpointPass9692_10
theorem atomReplay9692 : Numerics.SpanFeatureBounds (atomOwner ⟨9692,by decide⟩) (atomSpan ⟨9692,by decide⟩) (atomLeft ⟨9692,by decide⟩) (atomRight ⟨9692,by decide⟩) := by
  have hs : atomSpan ⟨9692,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9692,by decide⟩ = (⟨142591513,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9692,by decide⟩ = (⟨481249909,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9692_0_0j0
  · exact n9692_0_0j1
  · exact n9692_0_0j2
  · exact n9692_0_0j3
  · exact n9692_0_0j4
  · exact n9692_0_0j5
  · exact n9692_0_0j6
  · exact n9692_0_0j7
  · exact n9692_0_0j8
  · exact n9692_0_0j9
  · exact n9692_0_0j10
private theorem n9693_0_0j0 : SpanFeatureComponent (atomOwner ⟨9693,by decide⟩) 135 (⟨481249909,707788800,by decide,by decide⟩ : ℚ) (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9693_0_0v (by simp) n9693_0_0t0
private theorem n9693_0_0j1 : SpanFeatureComponent (atomOwner ⟨9693,by decide⟩) 135 (⟨481249909,707788800,by decide,by decide⟩ : ℚ) (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9693_0_0v (by simp) n9693_0_0t1
private theorem n9693_0_0j2 : SpanFeatureComponent (atomOwner ⟨9693,by decide⟩) 135 (⟨481249909,707788800,by decide,by decide⟩ : ℚ) (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9693_0_0v (by simp) n9693_0_0t2
private theorem n9693_0_0j3 : SpanFeatureComponent (atomOwner ⟨9693,by decide⟩) 135 (⟨481249909,707788800,by decide,by decide⟩ : ℚ) (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9693_0_0v (by simp) n9693_0_0t3
private theorem n9693_0_0j5 : SpanFeatureComponent (atomOwner ⟨9693,by decide⟩) 135 (⟨481249909,707788800,by decide,by decide⟩ : ℚ) (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9693_0_0v (by simp) n9693_0_0t5
private theorem n9693_0_0j6 : SpanFeatureComponent (atomOwner ⟨9693,by decide⟩) 135 (⟨481249909,707788800,by decide,by decide⟩ : ℚ) (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9693_0_0v (fun _ => activeSpan135) n9693_0_0t6
private theorem n9693_0_0j7 : SpanFeatureComponent (atomOwner ⟨9693,by decide⟩) 135 (⟨481249909,707788800,by decide,by decide⟩ : ℚ) (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9693_0_0v (by simp) n9693_0_0t7
private theorem n9693_0_0j8 : SpanFeatureComponent (atomOwner ⟨9693,by decide⟩) 135 (⟨481249909,707788800,by decide,by decide⟩ : ℚ) (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9693_0_0v (by simp) n9693_0_0t8
private theorem n9693_0_0j9 : SpanFeatureComponent (atomOwner ⟨9693,by decide⟩) 135 (⟨481249909,707788800,by decide,by decide⟩ : ℚ) (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9693_0_0v (by simp) n9693_0_0t9
private theorem n9693_0_0j4 : SpanFeatureComponent (atomOwner ⟨9693,by decide⟩) 135 (⟨481249909,707788800,by decide,by decide⟩ : ℚ) (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9693_valid endpointValue9694_valid endpointPass9693_4
private theorem n9693_0_0j10 : SpanFeatureComponent (atomOwner ⟨9693,by decide⟩) 135 (⟨481249909,707788800,by decide,by decide⟩ : ℚ) (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9693_valid endpointValue9694_valid endpointPass9693_10
theorem atomReplay9693 : Numerics.SpanFeatureBounds (atomOwner ⟨9693,by decide⟩) (atomSpan ⟨9693,by decide⟩) (atomLeft ⟨9693,by decide⟩) (atomRight ⟨9693,by decide⟩) := by
  have hs : atomSpan ⟨9693,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9693,by decide⟩ = (⟨481249909,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9693,by decide⟩ = (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9693_0_0j0
  · exact n9693_0_0j1
  · exact n9693_0_0j2
  · exact n9693_0_0j3
  · exact n9693_0_0j4
  · exact n9693_0_0j5
  · exact n9693_0_0j6
  · exact n9693_0_0j7
  · exact n9693_0_0j8
  · exact n9693_0_0j9
  · exact n9693_0_0j10
private theorem n9694_0_0j0 : SpanFeatureComponent (atomOwner ⟨9694,by decide⟩) 135 (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) (⟨55701,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9694_0_0v (by simp) n9694_0_0t0
private theorem n9694_0_0j1 : SpanFeatureComponent (atomOwner ⟨9694,by decide⟩) 135 (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) (⟨55701,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9694_0_0v (by simp) n9694_0_0t1
private theorem n9694_0_0j2 : SpanFeatureComponent (atomOwner ⟨9694,by decide⟩) 135 (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) (⟨55701,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9694_0_0v (by simp) n9694_0_0t2
private theorem n9694_0_0j3 : SpanFeatureComponent (atomOwner ⟨9694,by decide⟩) 135 (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) (⟨55701,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9694_0_0v (by simp) n9694_0_0t3
private theorem n9694_0_0j5 : SpanFeatureComponent (atomOwner ⟨9694,by decide⟩) 135 (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) (⟨55701,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9694_0_0v (by simp) n9694_0_0t5
private theorem n9694_0_0j6 : SpanFeatureComponent (atomOwner ⟨9694,by decide⟩) 135 (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) (⟨55701,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9694_0_0v (fun _ => activeSpan135) n9694_0_0t6
private theorem n9694_0_0j7 : SpanFeatureComponent (atomOwner ⟨9694,by decide⟩) 135 (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) (⟨55701,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9694_0_0v (by simp) n9694_0_0t7
private theorem n9694_0_0j8 : SpanFeatureComponent (atomOwner ⟨9694,by decide⟩) 135 (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) (⟨55701,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9694_0_0v (by simp) n9694_0_0t8
private theorem n9694_0_0j9 : SpanFeatureComponent (atomOwner ⟨9694,by decide⟩) 135 (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) (⟨55701,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9694_0_0v (by simp) n9694_0_0t9
private theorem n9694_0_0j4 : SpanFeatureComponent (atomOwner ⟨9694,by decide⟩) 135 (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) (⟨55701,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9694_valid endpointValue9695_valid endpointPass9694_4
private theorem n9694_0_0j10 : SpanFeatureComponent (atomOwner ⟨9694,by decide⟩) 135 (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) (⟨55701,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9694_valid endpointValue9695_valid endpointPass9694_10
theorem atomReplay9694 : Numerics.SpanFeatureBounds (atomOwner ⟨9694,by decide⟩) (atomSpan ⟨9694,by decide⟩) (atomLeft ⟨9694,by decide⟩) (atomRight ⟨9694,by decide⟩) := by
  have hs : atomSpan ⟨9694,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9694,by decide⟩ = (⟨3850026697,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9694,by decide⟩ = (⟨55701,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9694_0_0j0
  · exact n9694_0_0j1
  · exact n9694_0_0j2
  · exact n9694_0_0j3
  · exact n9694_0_0j4
  · exact n9694_0_0j5
  · exact n9694_0_0j6
  · exact n9694_0_0j7
  · exact n9694_0_0j8
  · exact n9694_0_0j9
  · exact n9694_0_0j10
private theorem n9695_0_0j0 : SpanFeatureComponent (atomOwner ⟨9695,by decide⟩) 135 (⟨55701,81920,by decide,by decide⟩ : ℚ) (⟨481262867,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9695_0_0v (by simp) n9695_0_0t0
private theorem n9695_0_0j1 : SpanFeatureComponent (atomOwner ⟨9695,by decide⟩) 135 (⟨55701,81920,by decide,by decide⟩ : ℚ) (⟨481262867,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9695_0_0v (by simp) n9695_0_0t1
private theorem n9695_0_0j2 : SpanFeatureComponent (atomOwner ⟨9695,by decide⟩) 135 (⟨55701,81920,by decide,by decide⟩ : ℚ) (⟨481262867,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9695_0_0v (by simp) n9695_0_0t2
private theorem n9695_0_0j3 : SpanFeatureComponent (atomOwner ⟨9695,by decide⟩) 135 (⟨55701,81920,by decide,by decide⟩ : ℚ) (⟨481262867,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9695_0_0v (by simp) n9695_0_0t3
private theorem n9695_0_0j5 : SpanFeatureComponent (atomOwner ⟨9695,by decide⟩) 135 (⟨55701,81920,by decide,by decide⟩ : ℚ) (⟨481262867,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9695_0_0v (by simp) n9695_0_0t5
private theorem n9695_0_0j6 : SpanFeatureComponent (atomOwner ⟨9695,by decide⟩) 135 (⟨55701,81920,by decide,by decide⟩ : ℚ) (⟨481262867,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9695_0_0v (fun _ => activeSpan135) n9695_0_0t6
private theorem n9695_0_0j7 : SpanFeatureComponent (atomOwner ⟨9695,by decide⟩) 135 (⟨55701,81920,by decide,by decide⟩ : ℚ) (⟨481262867,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9695_0_0v (by simp) n9695_0_0t7
private theorem n9695_0_0j8 : SpanFeatureComponent (atomOwner ⟨9695,by decide⟩) 135 (⟨55701,81920,by decide,by decide⟩ : ℚ) (⟨481262867,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9695_0_0v (by simp) n9695_0_0t8
private theorem n9695_0_0j9 : SpanFeatureComponent (atomOwner ⟨9695,by decide⟩) 135 (⟨55701,81920,by decide,by decide⟩ : ℚ) (⟨481262867,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9695_0_0v (by simp) n9695_0_0t9
private theorem n9695_0_0j4 : SpanFeatureComponent (atomOwner ⟨9695,by decide⟩) 135 (⟨55701,81920,by decide,by decide⟩ : ℚ) (⟨481262867,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9695_valid endpointValue9696_valid endpointPass9695_4
private theorem n9695_0_0j10 : SpanFeatureComponent (atomOwner ⟨9695,by decide⟩) 135 (⟨55701,81920,by decide,by decide⟩ : ℚ) (⟨481262867,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9695_valid endpointValue9696_valid endpointPass9695_10
theorem atomReplay9695 : Numerics.SpanFeatureBounds (atomOwner ⟨9695,by decide⟩) (atomSpan ⟨9695,by decide⟩) (atomLeft ⟨9695,by decide⟩) (atomRight ⟨9695,by decide⟩) := by
  have hs : atomSpan ⟨9695,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9695,by decide⟩ = (⟨55701,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9695,by decide⟩ = (⟨481262867,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9695_0_0j0
  · exact n9695_0_0j1
  · exact n9695_0_0j2
  · exact n9695_0_0j3
  · exact n9695_0_0j4
  · exact n9695_0_0j5
  · exact n9695_0_0j6
  · exact n9695_0_0j7
  · exact n9695_0_0j8
  · exact n9695_0_0j9
  · exact n9695_0_0j10

theorem replayPart302 : CoversIndices AtomReplayed 9664 9696 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9664 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9664
  · intro h
    exact atomReplay9665
  · intro h
    exact atomReplay9666
  · intro h
    exact atomReplay9667
  · intro h
    exact atomReplay9668
  · intro h
    exact atomReplay9669
  · intro h
    exact atomReplay9670
  · intro h
    exact atomReplay9671
  · intro h
    exact atomReplay9672
  · intro h
    exact atomReplay9673
  · intro h
    exact atomReplay9674
  · intro h
    exact atomReplay9675
  · intro h
    exact atomReplay9676
  · intro h
    exact atomReplay9677
  · intro h
    exact atomReplay9678
  · intro h
    exact atomReplay9679
  · intro h
    exact atomReplay9680
  · intro h
    exact atomReplay9681
  · intro h
    exact atomReplay9682
  · intro h
    exact atomReplay9683
  · intro h
    exact atomReplay9684
  · intro h
    exact atomReplay9685
  · intro h
    exact atomReplay9686
  · intro h
    exact atomReplay9687
  · intro h
    exact atomReplay9688
  · intro h
    exact atomReplay9689
  · intro h
    exact atomReplay9690
  · intro h
    exact atomReplay9691
  · intro h
    exact atomReplay9692
  · intro h
    exact atomReplay9693
  · intro h
    exact atomReplay9694
  · intro h
    exact atomReplay9695
end Frankl.CertificateFeature
