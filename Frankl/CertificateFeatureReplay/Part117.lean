import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part117
import Frankl.CertificateFeatureReplay.Part115
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3744_0_0j0 : SpanFeatureComponent (atomOwner ⟨3744,by decide⟩) 126 (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) (⟨55835083,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3744_0_0v (by simp) n3744_0_0t0
private theorem n3744_0_0j1 : SpanFeatureComponent (atomOwner ⟨3744,by decide⟩) 126 (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) (⟨55835083,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3744_0_0v (by simp) n3744_0_0t1
private theorem n3744_0_0j2 : SpanFeatureComponent (atomOwner ⟨3744,by decide⟩) 126 (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) (⟨55835083,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3744_0_0v (by simp) n3744_0_0t2
private theorem n3744_0_0j3 : SpanFeatureComponent (atomOwner ⟨3744,by decide⟩) 126 (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) (⟨55835083,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3744_0_0v (by simp) n3744_0_0t3
private theorem n3744_0_0j5 : SpanFeatureComponent (atomOwner ⟨3744,by decide⟩) 126 (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) (⟨55835083,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3744_0_0v (by simp) n3744_0_0t5
private theorem n3744_0_0j6 : SpanFeatureComponent (atomOwner ⟨3744,by decide⟩) 126 (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) (⟨55835083,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3744_0_0v (fun _ => activeSpan126) n3744_0_0t6
private theorem n3744_0_0j7 : SpanFeatureComponent (atomOwner ⟨3744,by decide⟩) 126 (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) (⟨55835083,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3744_0_0v (by simp) n3744_0_0t7
private theorem n3744_0_0j8 : SpanFeatureComponent (atomOwner ⟨3744,by decide⟩) 126 (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) (⟨55835083,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3744_0_0v (by simp) n3744_0_0t8
private theorem n3744_0_0j9 : SpanFeatureComponent (atomOwner ⟨3744,by decide⟩) 126 (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) (⟨55835083,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3744_0_0v (by simp) n3744_0_0t9
private theorem n3744_0_0j4 : SpanFeatureComponent (atomOwner ⟨3744,by decide⟩) 126 (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) (⟨55835083,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3744_valid endpointValue3745_valid endpointPass3744_4
private theorem n3744_0_0j10 : SpanFeatureComponent (atomOwner ⟨3744,by decide⟩) 126 (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) (⟨55835083,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3744_valid endpointValue3745_valid endpointPass3744_10
theorem atomReplay3744 : Numerics.SpanFeatureBounds (atomOwner ⟨3744,by decide⟩) (atomSpan ⟨3744,by decide⟩) (atomLeft ⟨3744,by decide⟩) (atomRight ⟨3744,by decide⟩) := by
  have hs : atomSpan ⟨3744,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3744,by decide⟩ = (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3744,by decide⟩ = (⟨55835083,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3744_0_0j0
  · exact n3744_0_0j1
  · exact n3744_0_0j2
  · exact n3744_0_0j3
  · exact n3744_0_0j4
  · exact n3744_0_0j5
  · exact n3744_0_0j6
  · exact n3744_0_0j7
  · exact n3744_0_0j8
  · exact n3744_0_0j9
  · exact n3744_0_0j10
private theorem n3745_0_0j0 : SpanFeatureComponent (atomOwner ⟨3745,by decide⟩) 126 (⟨55835083,88473600,by decide,by decide⟩ : ℚ) (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3745_0_0v (by simp) n3745_0_0t0
private theorem n3745_0_0j1 : SpanFeatureComponent (atomOwner ⟨3745,by decide⟩) 126 (⟨55835083,88473600,by decide,by decide⟩ : ℚ) (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3745_0_0v (by simp) n3745_0_0t1
private theorem n3745_0_0j2 : SpanFeatureComponent (atomOwner ⟨3745,by decide⟩) 126 (⟨55835083,88473600,by decide,by decide⟩ : ℚ) (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3745_0_0v (by simp) n3745_0_0t2
private theorem n3745_0_0j3 : SpanFeatureComponent (atomOwner ⟨3745,by decide⟩) 126 (⟨55835083,88473600,by decide,by decide⟩ : ℚ) (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3745_0_0v (by simp) n3745_0_0t3
private theorem n3745_0_0j5 : SpanFeatureComponent (atomOwner ⟨3745,by decide⟩) 126 (⟨55835083,88473600,by decide,by decide⟩ : ℚ) (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3745_0_0v (by simp) n3745_0_0t5
private theorem n3745_0_0j6 : SpanFeatureComponent (atomOwner ⟨3745,by decide⟩) 126 (⟨55835083,88473600,by decide,by decide⟩ : ℚ) (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3745_0_0v (fun _ => activeSpan126) n3745_0_0t6
private theorem n3745_0_0j7 : SpanFeatureComponent (atomOwner ⟨3745,by decide⟩) 126 (⟨55835083,88473600,by decide,by decide⟩ : ℚ) (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3745_0_0v (by simp) n3745_0_0t7
private theorem n3745_0_0j8 : SpanFeatureComponent (atomOwner ⟨3745,by decide⟩) 126 (⟨55835083,88473600,by decide,by decide⟩ : ℚ) (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3745_0_0v (by simp) n3745_0_0t8
private theorem n3745_0_0j9 : SpanFeatureComponent (atomOwner ⟨3745,by decide⟩) 126 (⟨55835083,88473600,by decide,by decide⟩ : ℚ) (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3745_0_0v (by simp) n3745_0_0t9
private theorem n3745_0_0j4 : SpanFeatureComponent (atomOwner ⟨3745,by decide⟩) 126 (⟨55835083,88473600,by decide,by decide⟩ : ℚ) (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3745_valid endpointValue3746_valid endpointPass3745_4
private theorem n3745_0_0j10 : SpanFeatureComponent (atomOwner ⟨3745,by decide⟩) 126 (⟨55835083,88473600,by decide,by decide⟩ : ℚ) (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3745_valid endpointValue3746_valid endpointPass3745_10
theorem atomReplay3745 : Numerics.SpanFeatureBounds (atomOwner ⟨3745,by decide⟩) (atomSpan ⟨3745,by decide⟩) (atomLeft ⟨3745,by decide⟩) (atomRight ⟨3745,by decide⟩) := by
  have hs : atomSpan ⟨3745,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3745,by decide⟩ = (⟨55835083,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3745,by decide⟩ = (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3745_0_0j0
  · exact n3745_0_0j1
  · exact n3745_0_0j2
  · exact n3745_0_0j3
  · exact n3745_0_0j4
  · exact n3745_0_0j5
  · exact n3745_0_0j6
  · exact n3745_0_0j7
  · exact n3745_0_0j8
  · exact n3745_0_0j9
  · exact n3745_0_0j10
private theorem n3746_0_0j0 : SpanFeatureComponent (atomOwner ⟨3746,by decide⟩) 126 (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) (⟨132353289,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3746_0_0v (by simp) n3746_0_0t0
private theorem n3746_0_0j1 : SpanFeatureComponent (atomOwner ⟨3746,by decide⟩) 126 (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) (⟨132353289,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3746_0_0v (by simp) n3746_0_0t1
private theorem n3746_0_0j2 : SpanFeatureComponent (atomOwner ⟨3746,by decide⟩) 126 (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) (⟨132353289,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3746_0_0v (by simp) n3746_0_0t2
private theorem n3746_0_0j3 : SpanFeatureComponent (atomOwner ⟨3746,by decide⟩) 126 (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) (⟨132353289,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3746_0_0v (by simp) n3746_0_0t3
private theorem n3746_0_0j5 : SpanFeatureComponent (atomOwner ⟨3746,by decide⟩) 126 (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) (⟨132353289,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3746_0_0v (by simp) n3746_0_0t5
private theorem n3746_0_0j6 : SpanFeatureComponent (atomOwner ⟨3746,by decide⟩) 126 (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) (⟨132353289,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3746_0_0v (fun _ => activeSpan126) n3746_0_0t6
private theorem n3746_0_0j7 : SpanFeatureComponent (atomOwner ⟨3746,by decide⟩) 126 (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) (⟨132353289,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3746_0_0v (by simp) n3746_0_0t7
private theorem n3746_0_0j8 : SpanFeatureComponent (atomOwner ⟨3746,by decide⟩) 126 (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) (⟨132353289,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3746_0_0v (by simp) n3746_0_0t8
private theorem n3746_0_0j9 : SpanFeatureComponent (atomOwner ⟨3746,by decide⟩) 126 (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) (⟨132353289,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3746_0_0v (by simp) n3746_0_0t9
private theorem n3746_0_0j4 : SpanFeatureComponent (atomOwner ⟨3746,by decide⟩) 126 (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) (⟨132353289,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3746_valid endpointValue3747_valid endpointPass3746_4
private theorem n3746_0_0j10 : SpanFeatureComponent (atomOwner ⟨3746,by decide⟩) 126 (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) (⟨132353289,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3746_valid endpointValue3747_valid endpointPass3746_10
theorem atomReplay3746 : Numerics.SpanFeatureBounds (atomOwner ⟨3746,by decide⟩) (atomSpan ⟨3746,by decide⟩) (atomLeft ⟨3746,by decide⟩) (atomRight ⟨3746,by decide⟩) := by
  have hs : atomSpan ⟨3746,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3746,by decide⟩ = (⟨28587936007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3746,by decide⟩ = (⟨132353289,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3746_0_0j0
  · exact n3746_0_0j1
  · exact n3746_0_0j2
  · exact n3746_0_0j3
  · exact n3746_0_0j4
  · exact n3746_0_0j5
  · exact n3746_0_0j6
  · exact n3746_0_0j7
  · exact n3746_0_0j8
  · exact n3746_0_0j9
  · exact n3746_0_0j10
private theorem n3747_0_0j0 : SpanFeatureComponent (atomOwner ⟨3747,by decide⟩) 126 (⟨132353289,209715200,by decide,by decide⟩ : ℚ) (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3747_0_0v (by simp) n3747_0_0t0
private theorem n3747_0_0j1 : SpanFeatureComponent (atomOwner ⟨3747,by decide⟩) 126 (⟨132353289,209715200,by decide,by decide⟩ : ℚ) (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3747_0_0v (by simp) n3747_0_0t1
private theorem n3747_0_0j2 : SpanFeatureComponent (atomOwner ⟨3747,by decide⟩) 126 (⟨132353289,209715200,by decide,by decide⟩ : ℚ) (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3747_0_0v (by simp) n3747_0_0t2
private theorem n3747_0_0j3 : SpanFeatureComponent (atomOwner ⟨3747,by decide⟩) 126 (⟨132353289,209715200,by decide,by decide⟩ : ℚ) (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3747_0_0v (by simp) n3747_0_0t3
private theorem n3747_0_0j5 : SpanFeatureComponent (atomOwner ⟨3747,by decide⟩) 126 (⟨132353289,209715200,by decide,by decide⟩ : ℚ) (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3747_0_0v (by simp) n3747_0_0t5
private theorem n3747_0_0j6 : SpanFeatureComponent (atomOwner ⟨3747,by decide⟩) 126 (⟨132353289,209715200,by decide,by decide⟩ : ℚ) (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3747_0_0v (fun _ => activeSpan126) n3747_0_0t6
private theorem n3747_0_0j7 : SpanFeatureComponent (atomOwner ⟨3747,by decide⟩) 126 (⟨132353289,209715200,by decide,by decide⟩ : ℚ) (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3747_0_0v (by simp) n3747_0_0t7
private theorem n3747_0_0j8 : SpanFeatureComponent (atomOwner ⟨3747,by decide⟩) 126 (⟨132353289,209715200,by decide,by decide⟩ : ℚ) (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3747_0_0v (by simp) n3747_0_0t8
private theorem n3747_0_0j9 : SpanFeatureComponent (atomOwner ⟨3747,by decide⟩) 126 (⟨132353289,209715200,by decide,by decide⟩ : ℚ) (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3747_0_0v (by simp) n3747_0_0t9
private theorem n3747_0_0j4 : SpanFeatureComponent (atomOwner ⟨3747,by decide⟩) 126 (⟨132353289,209715200,by decide,by decide⟩ : ℚ) (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3747_valid endpointValue3748_valid endpointPass3747_4
private theorem n3747_0_0j10 : SpanFeatureComponent (atomOwner ⟨3747,by decide⟩) 126 (⟨132353289,209715200,by decide,by decide⟩ : ℚ) (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3747_valid endpointValue3748_valid endpointPass3747_10
theorem atomReplay3747 : Numerics.SpanFeatureBounds (atomOwner ⟨3747,by decide⟩) (atomSpan ⟨3747,by decide⟩) (atomLeft ⟨3747,by decide⟩) (atomRight ⟨3747,by decide⟩) := by
  have hs : atomSpan ⟨3747,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3747,by decide⟩ = (⟨132353289,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3747,by decide⟩ = (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3747_0_0j0
  · exact n3747_0_0j1
  · exact n3747_0_0j2
  · exact n3747_0_0j3
  · exact n3747_0_0j4
  · exact n3747_0_0j5
  · exact n3747_0_0j6
  · exact n3747_0_0j7
  · exact n3747_0_0j8
  · exact n3747_0_0j9
  · exact n3747_0_0j10
private theorem n3748_0_0j0 : SpanFeatureComponent (atomOwner ⟨3748,by decide⟩) 126 (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) (⟨446704093,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3748_0_0v (by simp) n3748_0_0t0
private theorem n3748_0_0j1 : SpanFeatureComponent (atomOwner ⟨3748,by decide⟩) 126 (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) (⟨446704093,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3748_0_0v (by simp) n3748_0_0t1
private theorem n3748_0_0j2 : SpanFeatureComponent (atomOwner ⟨3748,by decide⟩) 126 (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) (⟨446704093,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3748_0_0v (by simp) n3748_0_0t2
private theorem n3748_0_0j3 : SpanFeatureComponent (atomOwner ⟨3748,by decide⟩) 126 (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) (⟨446704093,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3748_0_0v (by simp) n3748_0_0t3
private theorem n3748_0_0j5 : SpanFeatureComponent (atomOwner ⟨3748,by decide⟩) 126 (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) (⟨446704093,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3748_0_0v (by simp) n3748_0_0t5
private theorem n3748_0_0j6 : SpanFeatureComponent (atomOwner ⟨3748,by decide⟩) 126 (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) (⟨446704093,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3748_0_0v (fun _ => activeSpan126) n3748_0_0t6
private theorem n3748_0_0j7 : SpanFeatureComponent (atomOwner ⟨3748,by decide⟩) 126 (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) (⟨446704093,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3748_0_0v (by simp) n3748_0_0t7
private theorem n3748_0_0j8 : SpanFeatureComponent (atomOwner ⟨3748,by decide⟩) 126 (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) (⟨446704093,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3748_0_0v (by simp) n3748_0_0t8
private theorem n3748_0_0j9 : SpanFeatureComponent (atomOwner ⟨3748,by decide⟩) 126 (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) (⟨446704093,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3748_0_0v (by simp) n3748_0_0t9
private theorem n3748_0_0j4 : SpanFeatureComponent (atomOwner ⟨3748,by decide⟩) 126 (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) (⟨446704093,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3748_valid endpointValue3749_valid endpointPass3748_4
private theorem n3748_0_0j10 : SpanFeatureComponent (atomOwner ⟨3748,by decide⟩) 126 (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) (⟨446704093,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3748_valid endpointValue3749_valid endpointPass3748_10
theorem atomReplay3748 : Numerics.SpanFeatureBounds (atomOwner ⟨3748,by decide⟩) (atomSpan ⟨3748,by decide⟩) (atomLeft ⟨3748,by decide⟩) (atomRight ⟨3748,by decide⟩) := by
  have hs : atomSpan ⟨3748,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3748,by decide⟩ = (⟨28588685741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3748,by decide⟩ = (⟨446704093,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3748_0_0j0
  · exact n3748_0_0j1
  · exact n3748_0_0j2
  · exact n3748_0_0j3
  · exact n3748_0_0j4
  · exact n3748_0_0j5
  · exact n3748_0_0j6
  · exact n3748_0_0j7
  · exact n3748_0_0j8
  · exact n3748_0_0j9
  · exact n3748_0_0j10
private theorem n3749_0_0j0 : SpanFeatureComponent (atomOwner ⟨3749,by decide⟩) 126 (⟨446704093,707788800,by decide,by decide⟩ : ℚ) (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3749_0_0v (by simp) n3749_0_0t0
private theorem n3749_0_0j1 : SpanFeatureComponent (atomOwner ⟨3749,by decide⟩) 126 (⟨446704093,707788800,by decide,by decide⟩ : ℚ) (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3749_0_0v (by simp) n3749_0_0t1
private theorem n3749_0_0j2 : SpanFeatureComponent (atomOwner ⟨3749,by decide⟩) 126 (⟨446704093,707788800,by decide,by decide⟩ : ℚ) (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3749_0_0v (by simp) n3749_0_0t2
private theorem n3749_0_0j3 : SpanFeatureComponent (atomOwner ⟨3749,by decide⟩) 126 (⟨446704093,707788800,by decide,by decide⟩ : ℚ) (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3749_0_0v (by simp) n3749_0_0t3
private theorem n3749_0_0j5 : SpanFeatureComponent (atomOwner ⟨3749,by decide⟩) 126 (⟨446704093,707788800,by decide,by decide⟩ : ℚ) (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3749_0_0v (by simp) n3749_0_0t5
private theorem n3749_0_0j6 : SpanFeatureComponent (atomOwner ⟨3749,by decide⟩) 126 (⟨446704093,707788800,by decide,by decide⟩ : ℚ) (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3749_0_0v (fun _ => activeSpan126) n3749_0_0t6
private theorem n3749_0_0j7 : SpanFeatureComponent (atomOwner ⟨3749,by decide⟩) 126 (⟨446704093,707788800,by decide,by decide⟩ : ℚ) (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3749_0_0v (by simp) n3749_0_0t7
private theorem n3749_0_0j8 : SpanFeatureComponent (atomOwner ⟨3749,by decide⟩) 126 (⟨446704093,707788800,by decide,by decide⟩ : ℚ) (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3749_0_0v (by simp) n3749_0_0t8
private theorem n3749_0_0j9 : SpanFeatureComponent (atomOwner ⟨3749,by decide⟩) 126 (⟨446704093,707788800,by decide,by decide⟩ : ℚ) (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3749_0_0v (by simp) n3749_0_0t9
private theorem n3749_0_0j4 : SpanFeatureComponent (atomOwner ⟨3749,by decide⟩) 126 (⟨446704093,707788800,by decide,by decide⟩ : ℚ) (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3749_valid endpointValue3750_valid endpointPass3749_4
private theorem n3749_0_0j10 : SpanFeatureComponent (atomOwner ⟨3749,by decide⟩) 126 (⟨446704093,707788800,by decide,by decide⟩ : ℚ) (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3749_valid endpointValue3750_valid endpointPass3749_10
theorem atomReplay3749 : Numerics.SpanFeatureBounds (atomOwner ⟨3749,by decide⟩) (atomSpan ⟨3749,by decide⟩) (atomLeft ⟨3749,by decide⟩) (atomRight ⟨3749,by decide⟩) := by
  have hs : atomSpan ⟨3749,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3749,by decide⟩ = (⟨446704093,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3749,by decide⟩ = (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3749_0_0j0
  · exact n3749_0_0j1
  · exact n3749_0_0j2
  · exact n3749_0_0j3
  · exact n3749_0_0j4
  · exact n3749_0_0j5
  · exact n3749_0_0j6
  · exact n3749_0_0j7
  · exact n3749_0_0j8
  · exact n3749_0_0j9
  · exact n3749_0_0j10
private theorem n3750_0_0j0 : SpanFeatureComponent (atomOwner ⟨3750,by decide⟩) 126 (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3750_0_0v (by simp) n3750_0_0t0
private theorem n3750_0_0j1 : SpanFeatureComponent (atomOwner ⟨3750,by decide⟩) 126 (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3750_0_0v (by simp) n3750_0_0t1
private theorem n3750_0_0j2 : SpanFeatureComponent (atomOwner ⟨3750,by decide⟩) 126 (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3750_0_0v (by simp) n3750_0_0t2
private theorem n3750_0_0j3 : SpanFeatureComponent (atomOwner ⟨3750,by decide⟩) 126 (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3750_0_0v (by simp) n3750_0_0t3
private theorem n3750_0_0j5 : SpanFeatureComponent (atomOwner ⟨3750,by decide⟩) 126 (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3750_0_0v (by simp) n3750_0_0t5
private theorem n3750_0_0j6 : SpanFeatureComponent (atomOwner ⟨3750,by decide⟩) 126 (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3750_0_0v (fun _ => activeSpan126) n3750_0_0t6
private theorem n3750_0_0j7 : SpanFeatureComponent (atomOwner ⟨3750,by decide⟩) 126 (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3750_0_0v (by simp) n3750_0_0t7
private theorem n3750_0_0j8 : SpanFeatureComponent (atomOwner ⟨3750,by decide⟩) 126 (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3750_0_0v (by simp) n3750_0_0t8
private theorem n3750_0_0j9 : SpanFeatureComponent (atomOwner ⟨3750,by decide⟩) 126 (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3750_0_0v (by simp) n3750_0_0t9
private theorem n3750_0_0j4 : SpanFeatureComponent (atomOwner ⟨3750,by decide⟩) 126 (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3750_valid endpointValue3751_valid endpointPass3750_4
private theorem n3750_0_0j10 : SpanFeatureComponent (atomOwner ⟨3750,by decide⟩) 126 (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3750_valid endpointValue3751_valid endpointPass3750_10
theorem atomReplay3750 : Numerics.SpanFeatureBounds (atomOwner ⟨3750,by decide⟩) (atomSpan ⟨3750,by decide⟩) (atomLeft ⟨3750,by decide⟩) (atomRight ⟨3750,by decide⟩) := by
  have hs : atomSpan ⟨3750,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3750,by decide⟩ = (⟨1058868113,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3750,by decide⟩ = (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3750_0_0j0
  · exact n3750_0_0j1
  · exact n3750_0_0j2
  · exact n3750_0_0j3
  · exact n3750_0_0j4
  · exact n3750_0_0j5
  · exact n3750_0_0j6
  · exact n3750_0_0j7
  · exact n3750_0_0j8
  · exact n3750_0_0j9
  · exact n3750_0_0j10
private theorem n3751_0_0j0 : SpanFeatureComponent (atomOwner ⟨3751,by decide⟩) 126 (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3751_0_0v (by simp) n3751_0_0t0
private theorem n3751_0_0j1 : SpanFeatureComponent (atomOwner ⟨3751,by decide⟩) 126 (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3751_0_0v (by simp) n3751_0_0t1
private theorem n3751_0_0j2 : SpanFeatureComponent (atomOwner ⟨3751,by decide⟩) 126 (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3751_0_0v (by simp) n3751_0_0t2
private theorem n3751_0_0j3 : SpanFeatureComponent (atomOwner ⟨3751,by decide⟩) 126 (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3751_0_0v (by simp) n3751_0_0t3
private theorem n3751_0_0j5 : SpanFeatureComponent (atomOwner ⟨3751,by decide⟩) 126 (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3751_0_0v (by simp) n3751_0_0t5
private theorem n3751_0_0j6 : SpanFeatureComponent (atomOwner ⟨3751,by decide⟩) 126 (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3751_0_0v (fun _ => activeSpan126) n3751_0_0t6
private theorem n3751_0_0j7 : SpanFeatureComponent (atomOwner ⟨3751,by decide⟩) 126 (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3751_0_0v (by simp) n3751_0_0t7
private theorem n3751_0_0j8 : SpanFeatureComponent (atomOwner ⟨3751,by decide⟩) 126 (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3751_0_0v (by simp) n3751_0_0t8
private theorem n3751_0_0j9 : SpanFeatureComponent (atomOwner ⟨3751,by decide⟩) 126 (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3751_0_0v (by simp) n3751_0_0t9
private theorem n3751_0_0j4 : SpanFeatureComponent (atomOwner ⟨3751,by decide⟩) 126 (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3751_valid endpointValue3752_valid endpointPass3751_4
private theorem n3751_0_0j10 : SpanFeatureComponent (atomOwner ⟨3751,by decide⟩) 126 (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3751_valid endpointValue3752_valid endpointPass3751_10
theorem atomReplay3751 : Numerics.SpanFeatureBounds (atomOwner ⟨3751,by decide⟩) (atomSpan ⟨3751,by decide⟩) (atomLeft ⟨3751,by decide⟩) (atomRight ⟨3751,by decide⟩) := by
  have hs : atomSpan ⟨3751,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3751,by decide⟩ = (⟨3573727129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3751,by decide⟩ = (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3751_0_0j0
  · exact n3751_0_0j1
  · exact n3751_0_0j2
  · exact n3751_0_0j3
  · exact n3751_0_0j4
  · exact n3751_0_0j5
  · exact n3751_0_0j6
  · exact n3751_0_0j7
  · exact n3751_0_0j8
  · exact n3751_0_0j9
  · exact n3751_0_0j10
private theorem n3752_0_0j0 : SpanFeatureComponent (atomOwner ⟨3752,by decide⟩) 126 (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) (⟨258523,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3752_0_0v (by simp) n3752_0_0t0
private theorem n3752_0_0j1 : SpanFeatureComponent (atomOwner ⟨3752,by decide⟩) 126 (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) (⟨258523,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3752_0_0v (by simp) n3752_0_0t1
private theorem n3752_0_0j2 : SpanFeatureComponent (atomOwner ⟨3752,by decide⟩) 126 (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) (⟨258523,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3752_0_0v (by simp) n3752_0_0t2
private theorem n3752_0_0j3 : SpanFeatureComponent (atomOwner ⟨3752,by decide⟩) 126 (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) (⟨258523,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3752_0_0v (by simp) n3752_0_0t3
private theorem n3752_0_0j5 : SpanFeatureComponent (atomOwner ⟨3752,by decide⟩) 126 (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) (⟨258523,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3752_0_0v (by simp) n3752_0_0t5
private theorem n3752_0_0j6 : SpanFeatureComponent (atomOwner ⟨3752,by decide⟩) 126 (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) (⟨258523,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3752_0_0v (fun _ => activeSpan126) n3752_0_0t6
private theorem n3752_0_0j7 : SpanFeatureComponent (atomOwner ⟨3752,by decide⟩) 126 (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) (⟨258523,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3752_0_0v (by simp) n3752_0_0t7
private theorem n3752_0_0j8 : SpanFeatureComponent (atomOwner ⟨3752,by decide⟩) 126 (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) (⟨258523,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3752_0_0v (by simp) n3752_0_0t8
private theorem n3752_0_0j9 : SpanFeatureComponent (atomOwner ⟨3752,by decide⟩) 126 (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) (⟨258523,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3752_0_0v (by simp) n3752_0_0t9
private theorem n3752_0_0j4 : SpanFeatureComponent (atomOwner ⟨3752,by decide⟩) 126 (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) (⟨258523,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3752_valid endpointValue3753_valid endpointPass3752_4
private theorem n3752_0_0j10 : SpanFeatureComponent (atomOwner ⟨3752,by decide⟩) 126 (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) (⟨258523,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3752_valid endpointValue3753_valid endpointPass3752_10
theorem atomReplay3752 : Numerics.SpanFeatureBounds (atomOwner ⟨3752,by decide⟩) (atomSpan ⟨3752,by decide⟩) (atomLeft ⟨3752,by decide⟩) (atomRight ⟨3752,by decide⟩) := by
  have hs : atomSpan ⟨3752,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3752,by decide⟩ = (⟨28590195889,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3752,by decide⟩ = (⟨258523,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3752_0_0j0
  · exact n3752_0_0j1
  · exact n3752_0_0j2
  · exact n3752_0_0j3
  · exact n3752_0_0j4
  · exact n3752_0_0j5
  · exact n3752_0_0j6
  · exact n3752_0_0j7
  · exact n3752_0_0j8
  · exact n3752_0_0j9
  · exact n3752_0_0j10
private theorem n3753_0_0j0 : SpanFeatureComponent (atomOwner ⟨3753,by decide⟩) 126 (⟨258523,409600,by decide,by decide⟩ : ℚ) (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3753_0_0v (by simp) n3753_0_0t0
private theorem n3753_0_0j1 : SpanFeatureComponent (atomOwner ⟨3753,by decide⟩) 126 (⟨258523,409600,by decide,by decide⟩ : ℚ) (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3753_0_0v (by simp) n3753_0_0t1
private theorem n3753_0_0j2 : SpanFeatureComponent (atomOwner ⟨3753,by decide⟩) 126 (⟨258523,409600,by decide,by decide⟩ : ℚ) (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3753_0_0v (by simp) n3753_0_0t2
private theorem n3753_0_0j3 : SpanFeatureComponent (atomOwner ⟨3753,by decide⟩) 126 (⟨258523,409600,by decide,by decide⟩ : ℚ) (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3753_0_0v (by simp) n3753_0_0t3
private theorem n3753_0_0j5 : SpanFeatureComponent (atomOwner ⟨3753,by decide⟩) 126 (⟨258523,409600,by decide,by decide⟩ : ℚ) (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3753_0_0v (by simp) n3753_0_0t5
private theorem n3753_0_0j6 : SpanFeatureComponent (atomOwner ⟨3753,by decide⟩) 126 (⟨258523,409600,by decide,by decide⟩ : ℚ) (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3753_0_0v (fun _ => activeSpan126) n3753_0_0t6
private theorem n3753_0_0j7 : SpanFeatureComponent (atomOwner ⟨3753,by decide⟩) 126 (⟨258523,409600,by decide,by decide⟩ : ℚ) (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3753_0_0v (by simp) n3753_0_0t7
private theorem n3753_0_0j8 : SpanFeatureComponent (atomOwner ⟨3753,by decide⟩) 126 (⟨258523,409600,by decide,by decide⟩ : ℚ) (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3753_0_0v (by simp) n3753_0_0t8
private theorem n3753_0_0j9 : SpanFeatureComponent (atomOwner ⟨3753,by decide⟩) 126 (⟨258523,409600,by decide,by decide⟩ : ℚ) (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3753_0_0v (by simp) n3753_0_0t9
private theorem n3753_0_0j4 : SpanFeatureComponent (atomOwner ⟨3753,by decide⟩) 126 (⟨258523,409600,by decide,by decide⟩ : ℚ) (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3753_valid endpointValue3754_valid endpointPass3753_4
private theorem n3753_0_0j10 : SpanFeatureComponent (atomOwner ⟨3753,by decide⟩) 126 (⟨258523,409600,by decide,by decide⟩ : ℚ) (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3753_valid endpointValue3754_valid endpointPass3753_10
theorem atomReplay3753 : Numerics.SpanFeatureBounds (atomOwner ⟨3753,by decide⟩) (atomSpan ⟨3753,by decide⟩) (atomLeft ⟨3753,by decide⟩) (atomRight ⟨3753,by decide⟩) := by
  have hs : atomSpan ⟨3753,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3753,by decide⟩ = (⟨258523,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3753,by decide⟩ = (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3753_0_0j0
  · exact n3753_0_0j1
  · exact n3753_0_0j2
  · exact n3753_0_0j3
  · exact n3753_0_0j4
  · exact n3753_0_0j5
  · exact n3753_0_0j6
  · exact n3753_0_0j7
  · exact n3753_0_0j8
  · exact n3753_0_0j9
  · exact n3753_0_0j10
private theorem n3754_0_0j0 : SpanFeatureComponent (atomOwner ⟨3754,by decide⟩) 126 (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3754_0_0v (by simp) n3754_0_0t0
private theorem n3754_0_0j1 : SpanFeatureComponent (atomOwner ⟨3754,by decide⟩) 126 (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3754_0_0v (by simp) n3754_0_0t1
private theorem n3754_0_0j2 : SpanFeatureComponent (atomOwner ⟨3754,by decide⟩) 126 (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3754_0_0v (by simp) n3754_0_0t2
private theorem n3754_0_0j3 : SpanFeatureComponent (atomOwner ⟨3754,by decide⟩) 126 (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3754_0_0v (by simp) n3754_0_0t3
private theorem n3754_0_0j5 : SpanFeatureComponent (atomOwner ⟨3754,by decide⟩) 126 (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3754_0_0v (by simp) n3754_0_0t5
private theorem n3754_0_0j6 : SpanFeatureComponent (atomOwner ⟨3754,by decide⟩) 126 (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3754_0_0v (fun _ => activeSpan126) n3754_0_0t6
private theorem n3754_0_0j7 : SpanFeatureComponent (atomOwner ⟨3754,by decide⟩) 126 (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3754_0_0v (by simp) n3754_0_0t7
private theorem n3754_0_0j8 : SpanFeatureComponent (atomOwner ⟨3754,by decide⟩) 126 (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3754_0_0v (by simp) n3754_0_0t8
private theorem n3754_0_0j9 : SpanFeatureComponent (atomOwner ⟨3754,by decide⟩) 126 (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3754_0_0v (by simp) n3754_0_0t9
private theorem n3754_0_0j4 : SpanFeatureComponent (atomOwner ⟨3754,by decide⟩) 126 (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3754_valid endpointValue3755_valid endpointPass3754_4
private theorem n3754_0_0j10 : SpanFeatureComponent (atomOwner ⟨3754,by decide⟩) 126 (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3754_valid endpointValue3755_valid endpointPass3754_10
theorem atomReplay3754 : Numerics.SpanFeatureBounds (atomOwner ⟨3754,by decide⟩) (atomSpan ⟨3754,by decide⟩) (atomLeft ⟨3754,by decide⟩) (atomRight ⟨3754,by decide⟩) := by
  have hs : atomSpan ⟨3754,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3754,by decide⟩ = (⟨28590956207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3754,by decide⟩ = (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3754_0_0j0
  · exact n3754_0_0j1
  · exact n3754_0_0j2
  · exact n3754_0_0j3
  · exact n3754_0_0j4
  · exact n3754_0_0j5
  · exact n3754_0_0j6
  · exact n3754_0_0j7
  · exact n3754_0_0j8
  · exact n3754_0_0j9
  · exact n3754_0_0j10
private theorem n3755_0_0j0 : SpanFeatureComponent (atomOwner ⟨3755,by decide⟩) 126 (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3755_0_0v (by simp) n3755_0_0t0
private theorem n3755_0_0j1 : SpanFeatureComponent (atomOwner ⟨3755,by decide⟩) 126 (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3755_0_0v (by simp) n3755_0_0t1
private theorem n3755_0_0j2 : SpanFeatureComponent (atomOwner ⟨3755,by decide⟩) 126 (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3755_0_0v (by simp) n3755_0_0t2
private theorem n3755_0_0j3 : SpanFeatureComponent (atomOwner ⟨3755,by decide⟩) 126 (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3755_0_0v (by simp) n3755_0_0t3
private theorem n3755_0_0j5 : SpanFeatureComponent (atomOwner ⟨3755,by decide⟩) 126 (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3755_0_0v (by simp) n3755_0_0t5
private theorem n3755_0_0j6 : SpanFeatureComponent (atomOwner ⟨3755,by decide⟩) 126 (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3755_0_0v (fun _ => activeSpan126) n3755_0_0t6
private theorem n3755_0_0j7 : SpanFeatureComponent (atomOwner ⟨3755,by decide⟩) 126 (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3755_0_0v (by simp) n3755_0_0t7
private theorem n3755_0_0j8 : SpanFeatureComponent (atomOwner ⟨3755,by decide⟩) 126 (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3755_0_0v (by simp) n3755_0_0t8
private theorem n3755_0_0j9 : SpanFeatureComponent (atomOwner ⟨3755,by decide⟩) 126 (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3755_0_0v (by simp) n3755_0_0t9
private theorem n3755_0_0j4 : SpanFeatureComponent (atomOwner ⟨3755,by decide⟩) 126 (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3755_valid endpointValue3756_valid endpointPass3755_4
private theorem n3755_0_0j10 : SpanFeatureComponent (atomOwner ⟨3755,by decide⟩) 126 (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3755_valid endpointValue3756_valid endpointPass3755_10
theorem atomReplay3755 : Numerics.SpanFeatureBounds (atomOwner ⟨3755,by decide⟩) (atomSpan ⟨3755,by decide⟩) (atomLeft ⟨3755,by decide⟩) (atomRight ⟨3755,by decide⟩) := by
  have hs : atomSpan ⟨3755,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3755,by decide⟩ = (⟨3573917207,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3755,by decide⟩ = (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3755_0_0j0
  · exact n3755_0_0j1
  · exact n3755_0_0j2
  · exact n3755_0_0j3
  · exact n3755_0_0j4
  · exact n3755_0_0j5
  · exact n3755_0_0j6
  · exact n3755_0_0j7
  · exact n3755_0_0j8
  · exact n3755_0_0j9
  · exact n3755_0_0j10
private theorem n3756_0_0j0 : SpanFeatureComponent (atomOwner ⟨3756,by decide⟩) 126 (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) (⟨446751611,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3756_0_0v (by simp) n3756_0_0t0
private theorem n3756_0_0j1 : SpanFeatureComponent (atomOwner ⟨3756,by decide⟩) 126 (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) (⟨446751611,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3756_0_0v (by simp) n3756_0_0t1
private theorem n3756_0_0j2 : SpanFeatureComponent (atomOwner ⟨3756,by decide⟩) 126 (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) (⟨446751611,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3756_0_0v (by simp) n3756_0_0t2
private theorem n3756_0_0j3 : SpanFeatureComponent (atomOwner ⟨3756,by decide⟩) 126 (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) (⟨446751611,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3756_0_0v (by simp) n3756_0_0t3
private theorem n3756_0_0j5 : SpanFeatureComponent (atomOwner ⟨3756,by decide⟩) 126 (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) (⟨446751611,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3756_0_0v (by simp) n3756_0_0t5
private theorem n3756_0_0j6 : SpanFeatureComponent (atomOwner ⟨3756,by decide⟩) 126 (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) (⟨446751611,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3756_0_0v (fun _ => activeSpan126) n3756_0_0t6
private theorem n3756_0_0j7 : SpanFeatureComponent (atomOwner ⟨3756,by decide⟩) 126 (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) (⟨446751611,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3756_0_0v (by simp) n3756_0_0t7
private theorem n3756_0_0j8 : SpanFeatureComponent (atomOwner ⟨3756,by decide⟩) 126 (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) (⟨446751611,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3756_0_0v (by simp) n3756_0_0t8
private theorem n3756_0_0j9 : SpanFeatureComponent (atomOwner ⟨3756,by decide⟩) 126 (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) (⟨446751611,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3756_0_0v (by simp) n3756_0_0t9
private theorem n3756_0_0j4 : SpanFeatureComponent (atomOwner ⟨3756,by decide⟩) 126 (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) (⟨446751611,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3756_valid endpointValue3757_valid endpointPass3756_4
private theorem n3756_0_0j10 : SpanFeatureComponent (atomOwner ⟨3756,by decide⟩) 126 (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) (⟨446751611,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3756_valid endpointValue3757_valid endpointPass3756_10
theorem atomReplay3756 : Numerics.SpanFeatureBounds (atomOwner ⟨3756,by decide⟩) (atomSpan ⟨3756,by decide⟩) (atomLeft ⟨3756,by decide⟩) (atomRight ⟨3756,by decide⟩) := by
  have hs : atomSpan ⟨3756,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3756,by decide⟩ = (⟨1058952591,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3756,by decide⟩ = (⟨446751611,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3756_0_0j0
  · exact n3756_0_0j1
  · exact n3756_0_0j2
  · exact n3756_0_0j3
  · exact n3756_0_0j4
  · exact n3756_0_0j5
  · exact n3756_0_0j6
  · exact n3756_0_0j7
  · exact n3756_0_0j8
  · exact n3756_0_0j9
  · exact n3756_0_0j10
private theorem n3757_0_0j0 : SpanFeatureComponent (atomOwner ⟨3757,by decide⟩) 126 (⟨446751611,707788800,by decide,by decide⟩ : ℚ) (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3757_0_0v (by simp) n3757_0_0t0
private theorem n3757_0_0j1 : SpanFeatureComponent (atomOwner ⟨3757,by decide⟩) 126 (⟨446751611,707788800,by decide,by decide⟩ : ℚ) (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3757_0_0v (by simp) n3757_0_0t1
private theorem n3757_0_0j2 : SpanFeatureComponent (atomOwner ⟨3757,by decide⟩) 126 (⟨446751611,707788800,by decide,by decide⟩ : ℚ) (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3757_0_0v (by simp) n3757_0_0t2
private theorem n3757_0_0j3 : SpanFeatureComponent (atomOwner ⟨3757,by decide⟩) 126 (⟨446751611,707788800,by decide,by decide⟩ : ℚ) (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3757_0_0v (by simp) n3757_0_0t3
private theorem n3757_0_0j5 : SpanFeatureComponent (atomOwner ⟨3757,by decide⟩) 126 (⟨446751611,707788800,by decide,by decide⟩ : ℚ) (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3757_0_0v (by simp) n3757_0_0t5
private theorem n3757_0_0j6 : SpanFeatureComponent (atomOwner ⟨3757,by decide⟩) 126 (⟨446751611,707788800,by decide,by decide⟩ : ℚ) (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3757_0_0v (fun _ => activeSpan126) n3757_0_0t6
private theorem n3757_0_0j7 : SpanFeatureComponent (atomOwner ⟨3757,by decide⟩) 126 (⟨446751611,707788800,by decide,by decide⟩ : ℚ) (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3757_0_0v (by simp) n3757_0_0t7
private theorem n3757_0_0j8 : SpanFeatureComponent (atomOwner ⟨3757,by decide⟩) 126 (⟨446751611,707788800,by decide,by decide⟩ : ℚ) (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3757_0_0v (by simp) n3757_0_0t8
private theorem n3757_0_0j9 : SpanFeatureComponent (atomOwner ⟨3757,by decide⟩) 126 (⟨446751611,707788800,by decide,by decide⟩ : ℚ) (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3757_0_0v (by simp) n3757_0_0t9
private theorem n3757_0_0j4 : SpanFeatureComponent (atomOwner ⟨3757,by decide⟩) 126 (⟨446751611,707788800,by decide,by decide⟩ : ℚ) (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3757_valid endpointValue3758_valid endpointPass3757_4
private theorem n3757_0_0j10 : SpanFeatureComponent (atomOwner ⟨3757,by decide⟩) 126 (⟨446751611,707788800,by decide,by decide⟩ : ℚ) (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3757_valid endpointValue3758_valid endpointPass3757_10
theorem atomReplay3757 : Numerics.SpanFeatureBounds (atomOwner ⟨3757,by decide⟩) (atomSpan ⟨3757,by decide⟩) (atomLeft ⟨3757,by decide⟩) (atomRight ⟨3757,by decide⟩) := by
  have hs : atomSpan ⟨3757,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3757,by decide⟩ = (⟨446751611,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3757,by decide⟩ = (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3757_0_0j0
  · exact n3757_0_0j1
  · exact n3757_0_0j2
  · exact n3757_0_0j3
  · exact n3757_0_0j4
  · exact n3757_0_0j5
  · exact n3757_0_0j6
  · exact n3757_0_0j7
  · exact n3757_0_0j8
  · exact n3757_0_0j9
  · exact n3757_0_0j10
private theorem n3758_0_0j0 : SpanFeatureComponent (atomOwner ⟨3758,by decide⟩) 126 (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) (⟨132374407,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3758_0_0v (by simp) n3758_0_0t0
private theorem n3758_0_0j1 : SpanFeatureComponent (atomOwner ⟨3758,by decide⟩) 126 (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) (⟨132374407,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3758_0_0v (by simp) n3758_0_0t1
private theorem n3758_0_0j2 : SpanFeatureComponent (atomOwner ⟨3758,by decide⟩) 126 (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) (⟨132374407,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3758_0_0v (by simp) n3758_0_0t2
private theorem n3758_0_0j3 : SpanFeatureComponent (atomOwner ⟨3758,by decide⟩) 126 (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) (⟨132374407,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3758_0_0v (by simp) n3758_0_0t3
private theorem n3758_0_0j5 : SpanFeatureComponent (atomOwner ⟨3758,by decide⟩) 126 (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) (⟨132374407,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3758_0_0v (by simp) n3758_0_0t5
private theorem n3758_0_0j6 : SpanFeatureComponent (atomOwner ⟨3758,by decide⟩) 126 (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) (⟨132374407,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3758_0_0v (fun _ => activeSpan126) n3758_0_0t6
private theorem n3758_0_0j7 : SpanFeatureComponent (atomOwner ⟨3758,by decide⟩) 126 (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) (⟨132374407,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3758_0_0v (by simp) n3758_0_0t7
private theorem n3758_0_0j8 : SpanFeatureComponent (atomOwner ⟨3758,by decide⟩) 126 (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) (⟨132374407,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3758_0_0v (by simp) n3758_0_0t8
private theorem n3758_0_0j9 : SpanFeatureComponent (atomOwner ⟨3758,by decide⟩) 126 (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) (⟨132374407,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3758_0_0v (by simp) n3758_0_0t9
private theorem n3758_0_0j4 : SpanFeatureComponent (atomOwner ⟨3758,by decide⟩) 126 (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) (⟨132374407,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3758_valid endpointValue3759_valid endpointPass3758_4
private theorem n3758_0_0j10 : SpanFeatureComponent (atomOwner ⟨3758,by decide⟩) 126 (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) (⟨132374407,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3758_valid endpointValue3759_valid endpointPass3758_10
theorem atomReplay3758 : Numerics.SpanFeatureBounds (atomOwner ⟨3758,by decide⟩) (atomSpan ⟨3758,by decide⟩) (atomLeft ⟨3758,by decide⟩) (atomRight ⟨3758,by decide⟩) := by
  have hs : atomSpan ⟨3758,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3758,by decide⟩ = (⟨28592487091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3758,by decide⟩ = (⟨132374407,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3758_0_0j0
  · exact n3758_0_0j1
  · exact n3758_0_0j2
  · exact n3758_0_0j3
  · exact n3758_0_0j4
  · exact n3758_0_0j5
  · exact n3758_0_0j6
  · exact n3758_0_0j7
  · exact n3758_0_0j8
  · exact n3758_0_0j9
  · exact n3758_0_0j10
private theorem n3759_0_0j0 : SpanFeatureComponent (atomOwner ⟨3759,by decide⟩) 126 (⟨132374407,209715200,by decide,by decide⟩ : ℚ) (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3759_0_0v (by simp) n3759_0_0t0
private theorem n3759_0_0j1 : SpanFeatureComponent (atomOwner ⟨3759,by decide⟩) 126 (⟨132374407,209715200,by decide,by decide⟩ : ℚ) (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3759_0_0v (by simp) n3759_0_0t1
private theorem n3759_0_0j2 : SpanFeatureComponent (atomOwner ⟨3759,by decide⟩) 126 (⟨132374407,209715200,by decide,by decide⟩ : ℚ) (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3759_0_0v (by simp) n3759_0_0t2
private theorem n3759_0_0j3 : SpanFeatureComponent (atomOwner ⟨3759,by decide⟩) 126 (⟨132374407,209715200,by decide,by decide⟩ : ℚ) (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3759_0_0v (by simp) n3759_0_0t3
private theorem n3759_0_0j5 : SpanFeatureComponent (atomOwner ⟨3759,by decide⟩) 126 (⟨132374407,209715200,by decide,by decide⟩ : ℚ) (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3759_0_0v (by simp) n3759_0_0t5
private theorem n3759_0_0j6 : SpanFeatureComponent (atomOwner ⟨3759,by decide⟩) 126 (⟨132374407,209715200,by decide,by decide⟩ : ℚ) (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3759_0_0v (fun _ => activeSpan126) n3759_0_0t6
private theorem n3759_0_0j7 : SpanFeatureComponent (atomOwner ⟨3759,by decide⟩) 126 (⟨132374407,209715200,by decide,by decide⟩ : ℚ) (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3759_0_0v (by simp) n3759_0_0t7
private theorem n3759_0_0j8 : SpanFeatureComponent (atomOwner ⟨3759,by decide⟩) 126 (⟨132374407,209715200,by decide,by decide⟩ : ℚ) (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3759_0_0v (by simp) n3759_0_0t8
private theorem n3759_0_0j9 : SpanFeatureComponent (atomOwner ⟨3759,by decide⟩) 126 (⟨132374407,209715200,by decide,by decide⟩ : ℚ) (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3759_0_0v (by simp) n3759_0_0t9
private theorem n3759_0_0j4 : SpanFeatureComponent (atomOwner ⟨3759,by decide⟩) 126 (⟨132374407,209715200,by decide,by decide⟩ : ℚ) (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3759_valid endpointValue3760_valid endpointPass3759_4
private theorem n3759_0_0j10 : SpanFeatureComponent (atomOwner ⟨3759,by decide⟩) 126 (⟨132374407,209715200,by decide,by decide⟩ : ℚ) (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3759_valid endpointValue3760_valid endpointPass3759_10
theorem atomReplay3759 : Numerics.SpanFeatureBounds (atomOwner ⟨3759,by decide⟩) (atomSpan ⟨3759,by decide⟩) (atomLeft ⟨3759,by decide⟩) (atomRight ⟨3759,by decide⟩) := by
  have hs : atomSpan ⟨3759,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3759,by decide⟩ = (⟨132374407,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3759,by decide⟩ = (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3759_0_0j0
  · exact n3759_0_0j1
  · exact n3759_0_0j2
  · exact n3759_0_0j3
  · exact n3759_0_0j4
  · exact n3759_0_0j5
  · exact n3759_0_0j6
  · exact n3759_0_0j7
  · exact n3759_0_0j8
  · exact n3759_0_0j9
  · exact n3759_0_0j10
private theorem n3760_0_0j0 : SpanFeatureComponent (atomOwner ⟨3760,by decide⟩) 126 (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) (⟨55846961,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3760_0_0v (by simp) n3760_0_0t0
private theorem n3760_0_0j1 : SpanFeatureComponent (atomOwner ⟨3760,by decide⟩) 126 (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) (⟨55846961,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3760_0_0v (by simp) n3760_0_0t1
private theorem n3760_0_0j2 : SpanFeatureComponent (atomOwner ⟨3760,by decide⟩) 126 (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) (⟨55846961,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3760_0_0v (by simp) n3760_0_0t2
private theorem n3760_0_0j3 : SpanFeatureComponent (atomOwner ⟨3760,by decide⟩) 126 (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) (⟨55846961,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3760_0_0v (by simp) n3760_0_0t3
private theorem n3760_0_0j5 : SpanFeatureComponent (atomOwner ⟨3760,by decide⟩) 126 (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) (⟨55846961,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3760_0_0v (by simp) n3760_0_0t5
private theorem n3760_0_0j6 : SpanFeatureComponent (atomOwner ⟨3760,by decide⟩) 126 (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) (⟨55846961,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3760_0_0v (fun _ => activeSpan126) n3760_0_0t6
private theorem n3760_0_0j7 : SpanFeatureComponent (atomOwner ⟨3760,by decide⟩) 126 (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) (⟨55846961,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3760_0_0v (by simp) n3760_0_0t7
private theorem n3760_0_0j8 : SpanFeatureComponent (atomOwner ⟨3760,by decide⟩) 126 (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) (⟨55846961,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3760_0_0v (by simp) n3760_0_0t8
private theorem n3760_0_0j9 : SpanFeatureComponent (atomOwner ⟨3760,by decide⟩) 126 (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) (⟨55846961,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3760_0_0v (by simp) n3760_0_0t9
private theorem n3760_0_0j4 : SpanFeatureComponent (atomOwner ⟨3760,by decide⟩) 126 (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) (⟨55846961,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3760_valid endpointValue3761_valid endpointPass3760_4
private theorem n3760_0_0j10 : SpanFeatureComponent (atomOwner ⟨3760,by decide⟩) 126 (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) (⟨55846961,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3760_valid endpointValue3761_valid endpointPass3760_10
theorem atomReplay3760 : Numerics.SpanFeatureBounds (atomOwner ⟨3760,by decide⟩) (atomSpan ⟨3760,by decide⟩) (atomLeft ⟨3760,by decide⟩) (atomRight ⟨3760,by decide⟩) := by
  have hs : atomSpan ⟨3760,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3760,by decide⟩ = (⟨28593257561,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3760,by decide⟩ = (⟨55846961,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3760_0_0j0
  · exact n3760_0_0j1
  · exact n3760_0_0j2
  · exact n3760_0_0j3
  · exact n3760_0_0j4
  · exact n3760_0_0j5
  · exact n3760_0_0j6
  · exact n3760_0_0j7
  · exact n3760_0_0j8
  · exact n3760_0_0j9
  · exact n3760_0_0j10
private theorem n3761_0_0j0 : SpanFeatureComponent (atomOwner ⟨3761,by decide⟩) 126 (⟨55846961,88473600,by decide,by decide⟩ : ℚ) (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3761_0_0v (by simp) n3761_0_0t0
private theorem n3761_0_0j1 : SpanFeatureComponent (atomOwner ⟨3761,by decide⟩) 126 (⟨55846961,88473600,by decide,by decide⟩ : ℚ) (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3761_0_0v (by simp) n3761_0_0t1
private theorem n3761_0_0j2 : SpanFeatureComponent (atomOwner ⟨3761,by decide⟩) 126 (⟨55846961,88473600,by decide,by decide⟩ : ℚ) (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3761_0_0v (by simp) n3761_0_0t2
private theorem n3761_0_0j3 : SpanFeatureComponent (atomOwner ⟨3761,by decide⟩) 126 (⟨55846961,88473600,by decide,by decide⟩ : ℚ) (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3761_0_0v (by simp) n3761_0_0t3
private theorem n3761_0_0j5 : SpanFeatureComponent (atomOwner ⟨3761,by decide⟩) 126 (⟨55846961,88473600,by decide,by decide⟩ : ℚ) (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3761_0_0v (by simp) n3761_0_0t5
private theorem n3761_0_0j6 : SpanFeatureComponent (atomOwner ⟨3761,by decide⟩) 126 (⟨55846961,88473600,by decide,by decide⟩ : ℚ) (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3761_0_0v (fun _ => activeSpan126) n3761_0_0t6
private theorem n3761_0_0j7 : SpanFeatureComponent (atomOwner ⟨3761,by decide⟩) 126 (⟨55846961,88473600,by decide,by decide⟩ : ℚ) (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3761_0_0v (by simp) n3761_0_0t7
private theorem n3761_0_0j8 : SpanFeatureComponent (atomOwner ⟨3761,by decide⟩) 126 (⟨55846961,88473600,by decide,by decide⟩ : ℚ) (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3761_0_0v (by simp) n3761_0_0t8
private theorem n3761_0_0j9 : SpanFeatureComponent (atomOwner ⟨3761,by decide⟩) 126 (⟨55846961,88473600,by decide,by decide⟩ : ℚ) (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3761_0_0v (by simp) n3761_0_0t9
private theorem n3761_0_0j4 : SpanFeatureComponent (atomOwner ⟨3761,by decide⟩) 126 (⟨55846961,88473600,by decide,by decide⟩ : ℚ) (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3761_valid endpointValue3762_valid endpointPass3761_4
private theorem n3761_0_0j10 : SpanFeatureComponent (atomOwner ⟨3761,by decide⟩) 126 (⟨55846961,88473600,by decide,by decide⟩ : ℚ) (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3761_valid endpointValue3762_valid endpointPass3761_10
theorem atomReplay3761 : Numerics.SpanFeatureBounds (atomOwner ⟨3761,by decide⟩) (atomSpan ⟨3761,by decide⟩) (atomLeft ⟨3761,by decide⟩) (atomRight ⟨3761,by decide⟩) := by
  have hs : atomSpan ⟨3761,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3761,by decide⟩ = (⟨55846961,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3761,by decide⟩ = (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3761_0_0j0
  · exact n3761_0_0j1
  · exact n3761_0_0j2
  · exact n3761_0_0j3
  · exact n3761_0_0j4
  · exact n3761_0_0j5
  · exact n3761_0_0j6
  · exact n3761_0_0j7
  · exact n3761_0_0j8
  · exact n3761_0_0j9
  · exact n3761_0_0j10
private theorem n3762_0_0j0 : SpanFeatureComponent (atomOwner ⟨3762,by decide⟩) 126 (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3762_0_0v (by simp) n3762_0_0t0
private theorem n3762_0_0j1 : SpanFeatureComponent (atomOwner ⟨3762,by decide⟩) 126 (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3762_0_0v (by simp) n3762_0_0t1
private theorem n3762_0_0j2 : SpanFeatureComponent (atomOwner ⟨3762,by decide⟩) 126 (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3762_0_0v (by simp) n3762_0_0t2
private theorem n3762_0_0j3 : SpanFeatureComponent (atomOwner ⟨3762,by decide⟩) 126 (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3762_0_0v (by simp) n3762_0_0t3
private theorem n3762_0_0j5 : SpanFeatureComponent (atomOwner ⟨3762,by decide⟩) 126 (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3762_0_0v (by simp) n3762_0_0t5
private theorem n3762_0_0j6 : SpanFeatureComponent (atomOwner ⟨3762,by decide⟩) 126 (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3762_0_0v (fun _ => activeSpan126) n3762_0_0t6
private theorem n3762_0_0j7 : SpanFeatureComponent (atomOwner ⟨3762,by decide⟩) 126 (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3762_0_0v (by simp) n3762_0_0t7
private theorem n3762_0_0j8 : SpanFeatureComponent (atomOwner ⟨3762,by decide⟩) 126 (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3762_0_0v (by simp) n3762_0_0t8
private theorem n3762_0_0j9 : SpanFeatureComponent (atomOwner ⟨3762,by decide⟩) 126 (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3762_0_0v (by simp) n3762_0_0t9
private theorem n3762_0_0j4 : SpanFeatureComponent (atomOwner ⟨3762,by decide⟩) 126 (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3762_valid endpointValue3763_valid endpointPass3762_4
private theorem n3762_0_0j10 : SpanFeatureComponent (atomOwner ⟨3762,by decide⟩) 126 (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3762_valid endpointValue3763_valid endpointPass3762_10
theorem atomReplay3762 : Numerics.SpanFeatureBounds (atomOwner ⟨3762,by decide⟩) (atomSpan ⟨3762,by decide⟩) (atomLeft ⟨3762,by decide⟩) (atomRight ⟨3762,by decide⟩) := by
  have hs : atomSpan ⟨3762,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3762,by decide⟩ = (⟨1059038197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3762,by decide⟩ = (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3762_0_0j0
  · exact n3762_0_0j1
  · exact n3762_0_0j2
  · exact n3762_0_0j3
  · exact n3762_0_0j4
  · exact n3762_0_0j5
  · exact n3762_0_0j6
  · exact n3762_0_0j7
  · exact n3762_0_0j8
  · exact n3762_0_0j9
  · exact n3762_0_0j10
private theorem n3763_0_0j0 : SpanFeatureComponent (atomOwner ⟨3763,by decide⟩) 126 (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3763_0_0v (by simp) n3763_0_0t0
private theorem n3763_0_0j1 : SpanFeatureComponent (atomOwner ⟨3763,by decide⟩) 126 (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3763_0_0v (by simp) n3763_0_0t1
private theorem n3763_0_0j2 : SpanFeatureComponent (atomOwner ⟨3763,by decide⟩) 126 (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3763_0_0v (by simp) n3763_0_0t2
private theorem n3763_0_0j3 : SpanFeatureComponent (atomOwner ⟨3763,by decide⟩) 126 (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3763_0_0v (by simp) n3763_0_0t3
private theorem n3763_0_0j5 : SpanFeatureComponent (atomOwner ⟨3763,by decide⟩) 126 (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3763_0_0v (by simp) n3763_0_0t5
private theorem n3763_0_0j6 : SpanFeatureComponent (atomOwner ⟨3763,by decide⟩) 126 (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3763_0_0v (fun _ => activeSpan126) n3763_0_0t6
private theorem n3763_0_0j7 : SpanFeatureComponent (atomOwner ⟨3763,by decide⟩) 126 (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3763_0_0v (by simp) n3763_0_0t7
private theorem n3763_0_0j8 : SpanFeatureComponent (atomOwner ⟨3763,by decide⟩) 126 (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3763_0_0v (by simp) n3763_0_0t8
private theorem n3763_0_0j9 : SpanFeatureComponent (atomOwner ⟨3763,by decide⟩) 126 (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3763_0_0v (by simp) n3763_0_0t9
private theorem n3763_0_0j4 : SpanFeatureComponent (atomOwner ⟨3763,by decide⟩) 126 (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3763_valid endpointValue3764_valid endpointPass3763_4
private theorem n3763_0_0j10 : SpanFeatureComponent (atomOwner ⟨3763,by decide⟩) 126 (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3763_valid endpointValue3764_valid endpointPass3763_10
theorem atomReplay3763 : Numerics.SpanFeatureBounds (atomOwner ⟨3763,by decide⟩) (atomSpan ⟨3763,by decide⟩) (atomLeft ⟨3763,by decide⟩) (atomRight ⟨3763,by decide⟩) := by
  have hs : atomSpan ⟨3763,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3763,by decide⟩ = (⟨3574302427,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3763,by decide⟩ = (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3763_0_0j0
  · exact n3763_0_0j1
  · exact n3763_0_0j2
  · exact n3763_0_0j3
  · exact n3763_0_0j4
  · exact n3763_0_0j5
  · exact n3763_0_0j6
  · exact n3763_0_0j7
  · exact n3763_0_0j8
  · exact n3763_0_0j9
  · exact n3763_0_0j10
private theorem n3764_0_0j0 : SpanFeatureComponent (atomOwner ⟨3764,by decide⟩) 126 (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) (⟨16548147,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3764_0_0v (by simp) n3764_0_0t0
private theorem n3764_0_0j1 : SpanFeatureComponent (atomOwner ⟨3764,by decide⟩) 126 (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) (⟨16548147,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3764_0_0v (by simp) n3764_0_0t1
private theorem n3764_0_0j2 : SpanFeatureComponent (atomOwner ⟨3764,by decide⟩) 126 (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) (⟨16548147,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3764_0_0v (by simp) n3764_0_0t2
private theorem n3764_0_0j3 : SpanFeatureComponent (atomOwner ⟨3764,by decide⟩) 126 (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) (⟨16548147,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3764_0_0v (by simp) n3764_0_0t3
private theorem n3764_0_0j5 : SpanFeatureComponent (atomOwner ⟨3764,by decide⟩) 126 (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) (⟨16548147,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3764_0_0v (by simp) n3764_0_0t5
private theorem n3764_0_0j6 : SpanFeatureComponent (atomOwner ⟨3764,by decide⟩) 126 (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) (⟨16548147,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3764_0_0v (fun _ => activeSpan126) n3764_0_0t6
private theorem n3764_0_0j7 : SpanFeatureComponent (atomOwner ⟨3764,by decide⟩) 126 (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) (⟨16548147,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3764_0_0v (by simp) n3764_0_0t7
private theorem n3764_0_0j8 : SpanFeatureComponent (atomOwner ⟨3764,by decide⟩) 126 (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) (⟨16548147,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3764_0_0v (by simp) n3764_0_0t8
private theorem n3764_0_0j9 : SpanFeatureComponent (atomOwner ⟨3764,by decide⟩) 126 (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) (⟨16548147,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3764_0_0v (by simp) n3764_0_0t9
private theorem n3764_0_0j4 : SpanFeatureComponent (atomOwner ⟨3764,by decide⟩) 126 (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) (⟨16548147,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3764_valid endpointValue3765_valid endpointPass3764_4
private theorem n3764_0_0j10 : SpanFeatureComponent (atomOwner ⟨3764,by decide⟩) 126 (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) (⟨16548147,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3764_valid endpointValue3765_valid endpointPass3764_10
theorem atomReplay3764 : Numerics.SpanFeatureBounds (atomOwner ⟨3764,by decide⟩) (atomSpan ⟨3764,by decide⟩) (atomLeft ⟨3764,by decide⟩) (atomRight ⟨3764,by decide⟩) := by
  have hs : atomSpan ⟨3764,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3764,by decide⟩ = (⟨28594808317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3764,by decide⟩ = (⟨16548147,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3764_0_0j0
  · exact n3764_0_0j1
  · exact n3764_0_0j2
  · exact n3764_0_0j3
  · exact n3764_0_0j4
  · exact n3764_0_0j5
  · exact n3764_0_0j6
  · exact n3764_0_0j7
  · exact n3764_0_0j8
  · exact n3764_0_0j9
  · exact n3764_0_0j10
private theorem n3765_0_0j0 : SpanFeatureComponent (atomOwner ⟨3765,by decide⟩) 126 (⟨16548147,26214400,by decide,by decide⟩ : ℚ) (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3765_0_0v (by simp) n3765_0_0t0
private theorem n3765_0_0j1 : SpanFeatureComponent (atomOwner ⟨3765,by decide⟩) 126 (⟨16548147,26214400,by decide,by decide⟩ : ℚ) (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3765_0_0v (by simp) n3765_0_0t1
private theorem n3765_0_0j2 : SpanFeatureComponent (atomOwner ⟨3765,by decide⟩) 126 (⟨16548147,26214400,by decide,by decide⟩ : ℚ) (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3765_0_0v (by simp) n3765_0_0t2
private theorem n3765_0_0j3 : SpanFeatureComponent (atomOwner ⟨3765,by decide⟩) 126 (⟨16548147,26214400,by decide,by decide⟩ : ℚ) (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3765_0_0v (by simp) n3765_0_0t3
private theorem n3765_0_0j5 : SpanFeatureComponent (atomOwner ⟨3765,by decide⟩) 126 (⟨16548147,26214400,by decide,by decide⟩ : ℚ) (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3765_0_0v (by simp) n3765_0_0t5
private theorem n3765_0_0j6 : SpanFeatureComponent (atomOwner ⟨3765,by decide⟩) 126 (⟨16548147,26214400,by decide,by decide⟩ : ℚ) (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3765_0_0v (fun _ => activeSpan126) n3765_0_0t6
private theorem n3765_0_0j7 : SpanFeatureComponent (atomOwner ⟨3765,by decide⟩) 126 (⟨16548147,26214400,by decide,by decide⟩ : ℚ) (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3765_0_0v (by simp) n3765_0_0t7
private theorem n3765_0_0j8 : SpanFeatureComponent (atomOwner ⟨3765,by decide⟩) 126 (⟨16548147,26214400,by decide,by decide⟩ : ℚ) (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3765_0_0v (by simp) n3765_0_0t8
private theorem n3765_0_0j9 : SpanFeatureComponent (atomOwner ⟨3765,by decide⟩) 126 (⟨16548147,26214400,by decide,by decide⟩ : ℚ) (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3765_0_0v (by simp) n3765_0_0t9
private theorem n3765_0_0j4 : SpanFeatureComponent (atomOwner ⟨3765,by decide⟩) 126 (⟨16548147,26214400,by decide,by decide⟩ : ℚ) (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3765_valid endpointValue3766_valid endpointPass3765_4
private theorem n3765_0_0j10 : SpanFeatureComponent (atomOwner ⟨3765,by decide⟩) 126 (⟨16548147,26214400,by decide,by decide⟩ : ℚ) (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3765_valid endpointValue3766_valid endpointPass3765_10
theorem atomReplay3765 : Numerics.SpanFeatureBounds (atomOwner ⟨3765,by decide⟩) (atomSpan ⟨3765,by decide⟩) (atomLeft ⟨3765,by decide⟩) (atomRight ⟨3765,by decide⟩) := by
  have hs : atomSpan ⟨3765,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3765,by decide⟩ = (⟨16548147,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3765,by decide⟩ = (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3765_0_0j0
  · exact n3765_0_0j1
  · exact n3765_0_0j2
  · exact n3765_0_0j3
  · exact n3765_0_0j4
  · exact n3765_0_0j5
  · exact n3765_0_0j6
  · exact n3765_0_0j7
  · exact n3765_0_0j8
  · exact n3765_0_0j9
  · exact n3765_0_0j10
private theorem n3766_0_0j0 : SpanFeatureComponent (atomOwner ⟨3766,by decide⟩) 126 (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3766_0_0v (by simp) n3766_0_0t0
private theorem n3766_0_0j1 : SpanFeatureComponent (atomOwner ⟨3766,by decide⟩) 126 (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3766_0_0v (by simp) n3766_0_0t1
private theorem n3766_0_0j2 : SpanFeatureComponent (atomOwner ⟨3766,by decide⟩) 126 (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3766_0_0v (by simp) n3766_0_0t2
private theorem n3766_0_0j3 : SpanFeatureComponent (atomOwner ⟨3766,by decide⟩) 126 (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3766_0_0v (by simp) n3766_0_0t3
private theorem n3766_0_0j5 : SpanFeatureComponent (atomOwner ⟨3766,by decide⟩) 126 (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3766_0_0v (by simp) n3766_0_0t5
private theorem n3766_0_0j6 : SpanFeatureComponent (atomOwner ⟨3766,by decide⟩) 126 (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3766_0_0v (fun _ => activeSpan126) n3766_0_0t6
private theorem n3766_0_0j7 : SpanFeatureComponent (atomOwner ⟨3766,by decide⟩) 126 (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3766_0_0v (by simp) n3766_0_0t7
private theorem n3766_0_0j8 : SpanFeatureComponent (atomOwner ⟨3766,by decide⟩) 126 (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3766_0_0v (by simp) n3766_0_0t8
private theorem n3766_0_0j9 : SpanFeatureComponent (atomOwner ⟨3766,by decide⟩) 126 (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3766_0_0v (by simp) n3766_0_0t9
private theorem n3766_0_0j4 : SpanFeatureComponent (atomOwner ⟨3766,by decide⟩) 126 (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3766_valid endpointValue3767_valid endpointPass3766_4
private theorem n3766_0_0j10 : SpanFeatureComponent (atomOwner ⟨3766,by decide⟩) 126 (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3766_valid endpointValue3767_valid endpointPass3766_10
theorem atomReplay3766 : Numerics.SpanFeatureBounds (atomOwner ⟨3766,by decide⟩) (atomSpan ⟨3766,by decide⟩) (atomLeft ⟨3766,by decide⟩) (atomRight ⟨3766,by decide⟩) := by
  have hs : atomSpan ⟨3766,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3766,by decide⟩ = (⟨28595588507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3766,by decide⟩ = (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3766_0_0j0
  · exact n3766_0_0j1
  · exact n3766_0_0j2
  · exact n3766_0_0j3
  · exact n3766_0_0j4
  · exact n3766_0_0j5
  · exact n3766_0_0j6
  · exact n3766_0_0j7
  · exact n3766_0_0j8
  · exact n3766_0_0j9
  · exact n3766_0_0j10
private theorem n3767_0_0j0 : SpanFeatureComponent (atomOwner ⟨3767,by decide⟩) 126 (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3767_0_0v (by simp) n3767_0_0t0
private theorem n3767_0_0j1 : SpanFeatureComponent (atomOwner ⟨3767,by decide⟩) 126 (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3767_0_0v (by simp) n3767_0_0t1
private theorem n3767_0_0j2 : SpanFeatureComponent (atomOwner ⟨3767,by decide⟩) 126 (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3767_0_0v (by simp) n3767_0_0t2
private theorem n3767_0_0j3 : SpanFeatureComponent (atomOwner ⟨3767,by decide⟩) 126 (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3767_0_0v (by simp) n3767_0_0t3
private theorem n3767_0_0j5 : SpanFeatureComponent (atomOwner ⟨3767,by decide⟩) 126 (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3767_0_0v (by simp) n3767_0_0t5
private theorem n3767_0_0j6 : SpanFeatureComponent (atomOwner ⟨3767,by decide⟩) 126 (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3767_0_0v (fun _ => activeSpan126) n3767_0_0t6
private theorem n3767_0_0j7 : SpanFeatureComponent (atomOwner ⟨3767,by decide⟩) 126 (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3767_0_0v (by simp) n3767_0_0t7
private theorem n3767_0_0j8 : SpanFeatureComponent (atomOwner ⟨3767,by decide⟩) 126 (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3767_0_0v (by simp) n3767_0_0t8
private theorem n3767_0_0j9 : SpanFeatureComponent (atomOwner ⟨3767,by decide⟩) 126 (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3767_0_0v (by simp) n3767_0_0t9
private theorem n3767_0_0j4 : SpanFeatureComponent (atomOwner ⟨3767,by decide⟩) 126 (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3767_valid endpointValue3768_valid endpointPass3767_4
private theorem n3767_0_0j10 : SpanFeatureComponent (atomOwner ⟨3767,by decide⟩) 126 (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3767_valid endpointValue3768_valid endpointPass3767_10
theorem atomReplay3767 : Numerics.SpanFeatureBounds (atomOwner ⟨3767,by decide⟩) (atomSpan ⟨3767,by decide⟩) (atomLeft ⟨3767,by decide⟩) (atomRight ⟨3767,by decide⟩) := by
  have hs : atomSpan ⟨3767,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3767,by decide⟩ = (⟨3574497473,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3767,by decide⟩ = (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3767_0_0j0
  · exact n3767_0_0j1
  · exact n3767_0_0j2
  · exact n3767_0_0j3
  · exact n3767_0_0j4
  · exact n3767_0_0j5
  · exact n3767_0_0j6
  · exact n3767_0_0j7
  · exact n3767_0_0j8
  · exact n3767_0_0j9
  · exact n3767_0_0j10
private theorem n3768_0_0j0 : SpanFeatureComponent (atomOwner ⟨3768,by decide⟩) 126 (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) (⟨3409,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3768_0_0v (by simp) n3768_0_0t0
private theorem n3768_0_0j1 : SpanFeatureComponent (atomOwner ⟨3768,by decide⟩) 126 (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) (⟨3409,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3768_0_0v (by simp) n3768_0_0t1
private theorem n3768_0_0j2 : SpanFeatureComponent (atomOwner ⟨3768,by decide⟩) 126 (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) (⟨3409,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3768_0_0v (by simp) n3768_0_0t2
private theorem n3768_0_0j3 : SpanFeatureComponent (atomOwner ⟨3768,by decide⟩) 126 (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) (⟨3409,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3768_0_0v (by simp) n3768_0_0t3
private theorem n3768_0_0j5 : SpanFeatureComponent (atomOwner ⟨3768,by decide⟩) 126 (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) (⟨3409,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3768_0_0v (by simp) n3768_0_0t5
private theorem n3768_0_0j6 : SpanFeatureComponent (atomOwner ⟨3768,by decide⟩) 126 (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) (⟨3409,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3768_0_0v (fun _ => activeSpan126) n3768_0_0t6
private theorem n3768_0_0j7 : SpanFeatureComponent (atomOwner ⟨3768,by decide⟩) 126 (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) (⟨3409,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3768_0_0v (by simp) n3768_0_0t7
private theorem n3768_0_0j8 : SpanFeatureComponent (atomOwner ⟨3768,by decide⟩) 126 (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) (⟨3409,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3768_0_0v (by simp) n3768_0_0t8
private theorem n3768_0_0j9 : SpanFeatureComponent (atomOwner ⟨3768,by decide⟩) 126 (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) (⟨3409,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3768_0_0v (by simp) n3768_0_0t9
private theorem n3768_0_0j4 : SpanFeatureComponent (atomOwner ⟨3768,by decide⟩) 126 (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) (⟨3409,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3768_valid endpointValue3769_valid endpointPass3768_4
private theorem n3768_0_0j10 : SpanFeatureComponent (atomOwner ⟨3768,by decide⟩) 126 (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) (⟨3409,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3768_valid endpointValue3769_valid endpointPass3768_10
theorem atomReplay3768 : Numerics.SpanFeatureBounds (atomOwner ⟨3768,by decide⟩) (atomSpan ⟨3768,by decide⟩) (atomLeft ⟨3768,by decide⟩) (atomRight ⟨3768,by decide⟩) := by
  have hs : atomSpan ⟨3768,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3768,by decide⟩ = (⟨1059124883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3768,by decide⟩ = (⟨3409,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3768_0_0j0
  · exact n3768_0_0j1
  · exact n3768_0_0j2
  · exact n3768_0_0j3
  · exact n3768_0_0j4
  · exact n3768_0_0j5
  · exact n3768_0_0j6
  · exact n3768_0_0j7
  · exact n3768_0_0j8
  · exact n3768_0_0j9
  · exact n3768_0_0j10
private theorem n3769_0_0j0 : SpanFeatureComponent (atomOwner ⟨3769,by decide⟩) 126 (⟨3409,5400,by decide,by decide⟩ : ℚ) (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3769_0_0v (by simp) n3769_0_0t0
private theorem n3769_0_0j1 : SpanFeatureComponent (atomOwner ⟨3769,by decide⟩) 126 (⟨3409,5400,by decide,by decide⟩ : ℚ) (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3769_0_0v (by simp) n3769_0_0t1
private theorem n3769_0_0j2 : SpanFeatureComponent (atomOwner ⟨3769,by decide⟩) 126 (⟨3409,5400,by decide,by decide⟩ : ℚ) (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3769_0_0v (by simp) n3769_0_0t2
private theorem n3769_0_0j3 : SpanFeatureComponent (atomOwner ⟨3769,by decide⟩) 126 (⟨3409,5400,by decide,by decide⟩ : ℚ) (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3769_0_0v (by simp) n3769_0_0t3
private theorem n3769_0_0j5 : SpanFeatureComponent (atomOwner ⟨3769,by decide⟩) 126 (⟨3409,5400,by decide,by decide⟩ : ℚ) (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3769_0_0v (by simp) n3769_0_0t5
private theorem n3769_0_0j6 : SpanFeatureComponent (atomOwner ⟨3769,by decide⟩) 126 (⟨3409,5400,by decide,by decide⟩ : ℚ) (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3769_0_0v (fun _ => activeSpan126) n3769_0_0t6
private theorem n3769_0_0j7 : SpanFeatureComponent (atomOwner ⟨3769,by decide⟩) 126 (⟨3409,5400,by decide,by decide⟩ : ℚ) (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3769_0_0v (by simp) n3769_0_0t7
private theorem n3769_0_0j8 : SpanFeatureComponent (atomOwner ⟨3769,by decide⟩) 126 (⟨3409,5400,by decide,by decide⟩ : ℚ) (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3769_0_0v (by simp) n3769_0_0t8
private theorem n3769_0_0j9 : SpanFeatureComponent (atomOwner ⟨3769,by decide⟩) 126 (⟨3409,5400,by decide,by decide⟩ : ℚ) (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3769_0_0v (by simp) n3769_0_0t9
private theorem n3769_0_0j4 : SpanFeatureComponent (atomOwner ⟨3769,by decide⟩) 126 (⟨3409,5400,by decide,by decide⟩ : ℚ) (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3769_valid endpointValue3770_valid endpointPass3769_4
private theorem n3769_0_0j10 : SpanFeatureComponent (atomOwner ⟨3769,by decide⟩) 126 (⟨3409,5400,by decide,by decide⟩ : ℚ) (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3769_valid endpointValue3770_valid endpointPass3769_10
theorem atomReplay3769 : Numerics.SpanFeatureBounds (atomOwner ⟨3769,by decide⟩) (atomSpan ⟨3769,by decide⟩) (atomLeft ⟨3769,by decide⟩) (atomRight ⟨3769,by decide⟩) := by
  have hs : atomSpan ⟨3769,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3769,by decide⟩ = (⟨3409,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3769,by decide⟩ = (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3769_0_0j0
  · exact n3769_0_0j1
  · exact n3769_0_0j2
  · exact n3769_0_0j3
  · exact n3769_0_0j4
  · exact n3769_0_0j5
  · exact n3769_0_0j6
  · exact n3769_0_0j7
  · exact n3769_0_0j8
  · exact n3769_0_0j9
  · exact n3769_0_0j10
private theorem n3770_0_0j0 : SpanFeatureComponent (atomOwner ⟨3770,by decide⟩) 126 (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) (⟨132396077,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3770_0_0v (by simp) n3770_0_0t0
private theorem n3770_0_0j1 : SpanFeatureComponent (atomOwner ⟨3770,by decide⟩) 126 (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) (⟨132396077,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3770_0_0v (by simp) n3770_0_0t1
private theorem n3770_0_0j2 : SpanFeatureComponent (atomOwner ⟨3770,by decide⟩) 126 (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) (⟨132396077,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3770_0_0v (by simp) n3770_0_0t2
private theorem n3770_0_0j3 : SpanFeatureComponent (atomOwner ⟨3770,by decide⟩) 126 (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) (⟨132396077,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3770_0_0v (by simp) n3770_0_0t3
private theorem n3770_0_0j5 : SpanFeatureComponent (atomOwner ⟨3770,by decide⟩) 126 (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) (⟨132396077,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3770_0_0v (by simp) n3770_0_0t5
private theorem n3770_0_0j6 : SpanFeatureComponent (atomOwner ⟨3770,by decide⟩) 126 (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) (⟨132396077,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3770_0_0v (fun _ => activeSpan126) n3770_0_0t6
private theorem n3770_0_0j7 : SpanFeatureComponent (atomOwner ⟨3770,by decide⟩) 126 (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) (⟨132396077,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3770_0_0v (by simp) n3770_0_0t7
private theorem n3770_0_0j8 : SpanFeatureComponent (atomOwner ⟨3770,by decide⟩) 126 (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) (⟨132396077,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3770_0_0v (by simp) n3770_0_0t8
private theorem n3770_0_0j9 : SpanFeatureComponent (atomOwner ⟨3770,by decide⟩) 126 (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) (⟨132396077,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3770_0_0v (by simp) n3770_0_0t9
private theorem n3770_0_0j4 : SpanFeatureComponent (atomOwner ⟨3770,by decide⟩) 126 (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) (⟨132396077,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3770_valid endpointValue3771_valid endpointPass3770_4
private theorem n3770_0_0j10 : SpanFeatureComponent (atomOwner ⟨3770,by decide⟩) 126 (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) (⟨132396077,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3770_valid endpointValue3771_valid endpointPass3770_10
theorem atomReplay3770 : Numerics.SpanFeatureBounds (atomOwner ⟨3770,by decide⟩) (atomSpan ⟨3770,by decide⟩) (atomLeft ⟨3770,by decide⟩) (atomRight ⟨3770,by decide⟩) := by
  have hs : atomSpan ⟨3770,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3770,by decide⟩ = (⟨28597158271,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3770,by decide⟩ = (⟨132396077,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3770_0_0j0
  · exact n3770_0_0j1
  · exact n3770_0_0j2
  · exact n3770_0_0j3
  · exact n3770_0_0j4
  · exact n3770_0_0j5
  · exact n3770_0_0j6
  · exact n3770_0_0j7
  · exact n3770_0_0j8
  · exact n3770_0_0j9
  · exact n3770_0_0j10
private theorem n3771_0_0j0 : SpanFeatureComponent (atomOwner ⟨3771,by decide⟩) 126 (⟨132396077,209715200,by decide,by decide⟩ : ℚ) (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3771_0_0v (by simp) n3771_0_0t0
private theorem n3771_0_0j1 : SpanFeatureComponent (atomOwner ⟨3771,by decide⟩) 126 (⟨132396077,209715200,by decide,by decide⟩ : ℚ) (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3771_0_0v (by simp) n3771_0_0t1
private theorem n3771_0_0j2 : SpanFeatureComponent (atomOwner ⟨3771,by decide⟩) 126 (⟨132396077,209715200,by decide,by decide⟩ : ℚ) (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3771_0_0v (by simp) n3771_0_0t2
private theorem n3771_0_0j3 : SpanFeatureComponent (atomOwner ⟨3771,by decide⟩) 126 (⟨132396077,209715200,by decide,by decide⟩ : ℚ) (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3771_0_0v (by simp) n3771_0_0t3
private theorem n3771_0_0j5 : SpanFeatureComponent (atomOwner ⟨3771,by decide⟩) 126 (⟨132396077,209715200,by decide,by decide⟩ : ℚ) (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3771_0_0v (by simp) n3771_0_0t5
private theorem n3771_0_0j6 : SpanFeatureComponent (atomOwner ⟨3771,by decide⟩) 126 (⟨132396077,209715200,by decide,by decide⟩ : ℚ) (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3771_0_0v (fun _ => activeSpan126) n3771_0_0t6
private theorem n3771_0_0j7 : SpanFeatureComponent (atomOwner ⟨3771,by decide⟩) 126 (⟨132396077,209715200,by decide,by decide⟩ : ℚ) (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3771_0_0v (by simp) n3771_0_0t7
private theorem n3771_0_0j8 : SpanFeatureComponent (atomOwner ⟨3771,by decide⟩) 126 (⟨132396077,209715200,by decide,by decide⟩ : ℚ) (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3771_0_0v (by simp) n3771_0_0t8
private theorem n3771_0_0j9 : SpanFeatureComponent (atomOwner ⟨3771,by decide⟩) 126 (⟨132396077,209715200,by decide,by decide⟩ : ℚ) (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3771_0_0v (by simp) n3771_0_0t9
private theorem n3771_0_0j4 : SpanFeatureComponent (atomOwner ⟨3771,by decide⟩) 126 (⟨132396077,209715200,by decide,by decide⟩ : ℚ) (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3771_valid endpointValue3772_valid endpointPass3771_4
private theorem n3771_0_0j10 : SpanFeatureComponent (atomOwner ⟨3771,by decide⟩) 126 (⟨132396077,209715200,by decide,by decide⟩ : ℚ) (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3771_valid endpointValue3772_valid endpointPass3771_10
theorem atomReplay3771 : Numerics.SpanFeatureBounds (atomOwner ⟨3771,by decide⟩) (atomSpan ⟨3771,by decide⟩) (atomLeft ⟨3771,by decide⟩) (atomRight ⟨3771,by decide⟩) := by
  have hs : atomSpan ⟨3771,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3771,by decide⟩ = (⟨132396077,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3771,by decide⟩ = (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3771_0_0j0
  · exact n3771_0_0j1
  · exact n3771_0_0j2
  · exact n3771_0_0j3
  · exact n3771_0_0j4
  · exact n3771_0_0j5
  · exact n3771_0_0j6
  · exact n3771_0_0j7
  · exact n3771_0_0j8
  · exact n3771_0_0j9
  · exact n3771_0_0j10
private theorem n3772_0_0j0 : SpanFeatureComponent (atomOwner ⟨3772,by decide⟩) 126 (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) (⟨446849119,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3772_0_0v (by simp) n3772_0_0t0
private theorem n3772_0_0j1 : SpanFeatureComponent (atomOwner ⟨3772,by decide⟩) 126 (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) (⟨446849119,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3772_0_0v (by simp) n3772_0_0t1
private theorem n3772_0_0j2 : SpanFeatureComponent (atomOwner ⟨3772,by decide⟩) 126 (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) (⟨446849119,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3772_0_0v (by simp) n3772_0_0t2
private theorem n3772_0_0j3 : SpanFeatureComponent (atomOwner ⟨3772,by decide⟩) 126 (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) (⟨446849119,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3772_0_0v (by simp) n3772_0_0t3
private theorem n3772_0_0j5 : SpanFeatureComponent (atomOwner ⟨3772,by decide⟩) 126 (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) (⟨446849119,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3772_0_0v (by simp) n3772_0_0t5
private theorem n3772_0_0j6 : SpanFeatureComponent (atomOwner ⟨3772,by decide⟩) 126 (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) (⟨446849119,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3772_0_0v (fun _ => activeSpan126) n3772_0_0t6
private theorem n3772_0_0j7 : SpanFeatureComponent (atomOwner ⟨3772,by decide⟩) 126 (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) (⟨446849119,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3772_0_0v (by simp) n3772_0_0t7
private theorem n3772_0_0j8 : SpanFeatureComponent (atomOwner ⟨3772,by decide⟩) 126 (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) (⟨446849119,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3772_0_0v (by simp) n3772_0_0t8
private theorem n3772_0_0j9 : SpanFeatureComponent (atomOwner ⟨3772,by decide⟩) 126 (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) (⟨446849119,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3772_0_0v (by simp) n3772_0_0t9
private theorem n3772_0_0j4 : SpanFeatureComponent (atomOwner ⟨3772,by decide⟩) 126 (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) (⟨446849119,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3772_valid endpointValue3773_valid endpointPass3772_4
private theorem n3772_0_0j10 : SpanFeatureComponent (atomOwner ⟨3772,by decide⟩) 126 (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) (⟨446849119,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3772_valid endpointValue3773_valid endpointPass3772_10
theorem atomReplay3772 : Numerics.SpanFeatureBounds (atomOwner ⟨3772,by decide⟩) (atomSpan ⟨3772,by decide⟩) (atomLeft ⟨3772,by decide⟩) (atomRight ⟨3772,by decide⟩) := by
  have hs : atomSpan ⟨3772,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3772,by decide⟩ = (⟨28597947749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3772,by decide⟩ = (⟨446849119,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3772_0_0j0
  · exact n3772_0_0j1
  · exact n3772_0_0j2
  · exact n3772_0_0j3
  · exact n3772_0_0j4
  · exact n3772_0_0j5
  · exact n3772_0_0j6
  · exact n3772_0_0j7
  · exact n3772_0_0j8
  · exact n3772_0_0j9
  · exact n3772_0_0j10
private theorem n3773_0_0j0 : SpanFeatureComponent (atomOwner ⟨3773,by decide⟩) 126 (⟨446849119,707788800,by decide,by decide⟩ : ℚ) (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3773_0_0v (by simp) n3773_0_0t0
private theorem n3773_0_0j1 : SpanFeatureComponent (atomOwner ⟨3773,by decide⟩) 126 (⟨446849119,707788800,by decide,by decide⟩ : ℚ) (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3773_0_0v (by simp) n3773_0_0t1
private theorem n3773_0_0j2 : SpanFeatureComponent (atomOwner ⟨3773,by decide⟩) 126 (⟨446849119,707788800,by decide,by decide⟩ : ℚ) (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3773_0_0v (by simp) n3773_0_0t2
private theorem n3773_0_0j3 : SpanFeatureComponent (atomOwner ⟨3773,by decide⟩) 126 (⟨446849119,707788800,by decide,by decide⟩ : ℚ) (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3773_0_0v (by simp) n3773_0_0t3
private theorem n3773_0_0j5 : SpanFeatureComponent (atomOwner ⟨3773,by decide⟩) 126 (⟨446849119,707788800,by decide,by decide⟩ : ℚ) (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3773_0_0v (by simp) n3773_0_0t5
private theorem n3773_0_0j6 : SpanFeatureComponent (atomOwner ⟨3773,by decide⟩) 126 (⟨446849119,707788800,by decide,by decide⟩ : ℚ) (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3773_0_0v (fun _ => activeSpan126) n3773_0_0t6
private theorem n3773_0_0j7 : SpanFeatureComponent (atomOwner ⟨3773,by decide⟩) 126 (⟨446849119,707788800,by decide,by decide⟩ : ℚ) (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3773_0_0v (by simp) n3773_0_0t7
private theorem n3773_0_0j8 : SpanFeatureComponent (atomOwner ⟨3773,by decide⟩) 126 (⟨446849119,707788800,by decide,by decide⟩ : ℚ) (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3773_0_0v (by simp) n3773_0_0t8
private theorem n3773_0_0j9 : SpanFeatureComponent (atomOwner ⟨3773,by decide⟩) 126 (⟨446849119,707788800,by decide,by decide⟩ : ℚ) (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3773_0_0v (by simp) n3773_0_0t9
private theorem n3773_0_0j4 : SpanFeatureComponent (atomOwner ⟨3773,by decide⟩) 126 (⟨446849119,707788800,by decide,by decide⟩ : ℚ) (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3773_valid endpointValue3774_valid endpointPass3773_4
private theorem n3773_0_0j10 : SpanFeatureComponent (atomOwner ⟨3773,by decide⟩) 126 (⟨446849119,707788800,by decide,by decide⟩ : ℚ) (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3773_valid endpointValue3774_valid endpointPass3773_10
theorem atomReplay3773 : Numerics.SpanFeatureBounds (atomOwner ⟨3773,by decide⟩) (atomSpan ⟨3773,by decide⟩) (atomLeft ⟨3773,by decide⟩) (atomRight ⟨3773,by decide⟩) := by
  have hs : atomSpan ⟨3773,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3773,by decide⟩ = (⟨446849119,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3773,by decide⟩ = (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3773_0_0j0
  · exact n3773_0_0j1
  · exact n3773_0_0j2
  · exact n3773_0_0j3
  · exact n3773_0_0j4
  · exact n3773_0_0j5
  · exact n3773_0_0j6
  · exact n3773_0_0j7
  · exact n3773_0_0j8
  · exact n3773_0_0j9
  · exact n3773_0_0j10
private theorem n3774_0_0j0 : SpanFeatureComponent (atomOwner ⟨3774,by decide⟩) 126 (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3774_0_0v (by simp) n3774_0_0t0
private theorem n3774_0_0j1 : SpanFeatureComponent (atomOwner ⟨3774,by decide⟩) 126 (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3774_0_0v (by simp) n3774_0_0t1
private theorem n3774_0_0j2 : SpanFeatureComponent (atomOwner ⟨3774,by decide⟩) 126 (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3774_0_0v (by simp) n3774_0_0t2
private theorem n3774_0_0j3 : SpanFeatureComponent (atomOwner ⟨3774,by decide⟩) 126 (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3774_0_0v (by simp) n3774_0_0t3
private theorem n3774_0_0j5 : SpanFeatureComponent (atomOwner ⟨3774,by decide⟩) 126 (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3774_0_0v (by simp) n3774_0_0t5
private theorem n3774_0_0j6 : SpanFeatureComponent (atomOwner ⟨3774,by decide⟩) 126 (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3774_0_0v (fun _ => activeSpan126) n3774_0_0t6
private theorem n3774_0_0j7 : SpanFeatureComponent (atomOwner ⟨3774,by decide⟩) 126 (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3774_0_0v (by simp) n3774_0_0t7
private theorem n3774_0_0j8 : SpanFeatureComponent (atomOwner ⟨3774,by decide⟩) 126 (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3774_0_0v (by simp) n3774_0_0t8
private theorem n3774_0_0j9 : SpanFeatureComponent (atomOwner ⟨3774,by decide⟩) 126 (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3774_0_0v (by simp) n3774_0_0t9
private theorem n3774_0_0j4 : SpanFeatureComponent (atomOwner ⟨3774,by decide⟩) 126 (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3774_valid endpointValue3775_valid endpointPass3774_4
private theorem n3774_0_0j10 : SpanFeatureComponent (atomOwner ⟨3774,by decide⟩) 126 (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3774_valid endpointValue3775_valid endpointPass3774_10
theorem atomReplay3774 : Numerics.SpanFeatureBounds (atomOwner ⟨3774,by decide⟩) (atomSpan ⟨3774,by decide⟩) (atomLeft ⟨3774,by decide⟩) (atomRight ⟨3774,by decide⟩) := by
  have hs : atomSpan ⟨3774,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3774,by decide⟩ = (⟨1059212601,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3774,by decide⟩ = (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3774_0_0j0
  · exact n3774_0_0j1
  · exact n3774_0_0j2
  · exact n3774_0_0j3
  · exact n3774_0_0j4
  · exact n3774_0_0j5
  · exact n3774_0_0j6
  · exact n3774_0_0j7
  · exact n3774_0_0j8
  · exact n3774_0_0j9
  · exact n3774_0_0j10
private theorem n3775_0_0j0 : SpanFeatureComponent (atomOwner ⟨3775,by decide⟩) 126 (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3775_0_0v (by simp) n3775_0_0t0
private theorem n3775_0_0j1 : SpanFeatureComponent (atomOwner ⟨3775,by decide⟩) 126 (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3775_0_0v (by simp) n3775_0_0t1
private theorem n3775_0_0j2 : SpanFeatureComponent (atomOwner ⟨3775,by decide⟩) 126 (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3775_0_0v (by simp) n3775_0_0t2
private theorem n3775_0_0j3 : SpanFeatureComponent (atomOwner ⟨3775,by decide⟩) 126 (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3775_0_0v (by simp) n3775_0_0t3
private theorem n3775_0_0j5 : SpanFeatureComponent (atomOwner ⟨3775,by decide⟩) 126 (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3775_0_0v (by simp) n3775_0_0t5
private theorem n3775_0_0j6 : SpanFeatureComponent (atomOwner ⟨3775,by decide⟩) 126 (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3775_0_0v (fun _ => activeSpan126) n3775_0_0t6
private theorem n3775_0_0j7 : SpanFeatureComponent (atomOwner ⟨3775,by decide⟩) 126 (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3775_0_0v (by simp) n3775_0_0t7
private theorem n3775_0_0j8 : SpanFeatureComponent (atomOwner ⟨3775,by decide⟩) 126 (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3775_0_0v (by simp) n3775_0_0t8
private theorem n3775_0_0j9 : SpanFeatureComponent (atomOwner ⟨3775,by decide⟩) 126 (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3775_0_0v (by simp) n3775_0_0t9
private theorem n3775_0_0j4 : SpanFeatureComponent (atomOwner ⟨3775,by decide⟩) 126 (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3775_valid endpointValue3776_valid endpointPass3775_4
private theorem n3775_0_0j10 : SpanFeatureComponent (atomOwner ⟨3775,by decide⟩) 126 (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3775_valid endpointValue3776_valid endpointPass3775_10
theorem atomReplay3775 : Numerics.SpanFeatureBounds (atomOwner ⟨3775,by decide⟩) (atomSpan ⟨3775,by decide⟩) (atomLeft ⟨3775,by decide⟩) (atomRight ⟨3775,by decide⟩) := by
  have hs : atomSpan ⟨3775,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3775,by decide⟩ = (⟨3574892197,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3775,by decide⟩ = (⟨28599535657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3775_0_0j0
  · exact n3775_0_0j1
  · exact n3775_0_0j2
  · exact n3775_0_0j3
  · exact n3775_0_0j4
  · exact n3775_0_0j5
  · exact n3775_0_0j6
  · exact n3775_0_0j7
  · exact n3775_0_0j8
  · exact n3775_0_0j9
  · exact n3775_0_0j10

theorem replayPart117 : CoversIndices AtomReplayed 3744 3776 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3744 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3744
  · intro h
    exact atomReplay3745
  · intro h
    exact atomReplay3746
  · intro h
    exact atomReplay3747
  · intro h
    exact atomReplay3748
  · intro h
    exact atomReplay3749
  · intro h
    exact atomReplay3750
  · intro h
    exact atomReplay3751
  · intro h
    exact atomReplay3752
  · intro h
    exact atomReplay3753
  · intro h
    exact atomReplay3754
  · intro h
    exact atomReplay3755
  · intro h
    exact atomReplay3756
  · intro h
    exact atomReplay3757
  · intro h
    exact atomReplay3758
  · intro h
    exact atomReplay3759
  · intro h
    exact atomReplay3760
  · intro h
    exact atomReplay3761
  · intro h
    exact atomReplay3762
  · intro h
    exact atomReplay3763
  · intro h
    exact atomReplay3764
  · intro h
    exact atomReplay3765
  · intro h
    exact atomReplay3766
  · intro h
    exact atomReplay3767
  · intro h
    exact atomReplay3768
  · intro h
    exact atomReplay3769
  · intro h
    exact atomReplay3770
  · intro h
    exact atomReplay3771
  · intro h
    exact atomReplay3772
  · intro h
    exact atomReplay3773
  · intro h
    exact atomReplay3774
  · intro h
    exact atomReplay3775
end Frankl.CertificateFeature
