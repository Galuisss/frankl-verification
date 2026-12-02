import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part304
import Frankl.CertificateFeatureReplay.Part302
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9728_0_0j0 : SpanFeatureComponent (atomOwner ⟨9728,by decide⟩) 136 (⟨17830153,26214400,by decide,by decide⟩ : ℚ) (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9728_0_0v (by simp) n9728_0_0t0
private theorem n9728_0_0j1 : SpanFeatureComponent (atomOwner ⟨9728,by decide⟩) 136 (⟨17830153,26214400,by decide,by decide⟩ : ℚ) (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9728_0_0v (by simp) n9728_0_0t1
private theorem n9728_0_0j2 : SpanFeatureComponent (atomOwner ⟨9728,by decide⟩) 136 (⟨17830153,26214400,by decide,by decide⟩ : ℚ) (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9728_0_0v (by simp) n9728_0_0t2
private theorem n9728_0_0j3 : SpanFeatureComponent (atomOwner ⟨9728,by decide⟩) 136 (⟨17830153,26214400,by decide,by decide⟩ : ℚ) (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9728_0_0v (by simp) n9728_0_0t3
private theorem n9728_0_0j5 : SpanFeatureComponent (atomOwner ⟨9728,by decide⟩) 136 (⟨17830153,26214400,by decide,by decide⟩ : ℚ) (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9728_0_0v (by simp) n9728_0_0t5
private theorem n9728_0_0j6 : SpanFeatureComponent (atomOwner ⟨9728,by decide⟩) 136 (⟨17830153,26214400,by decide,by decide⟩ : ℚ) (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9728_0_0v (fun _ => activeSpan136) n9728_0_0t6
private theorem n9728_0_0j7 : SpanFeatureComponent (atomOwner ⟨9728,by decide⟩) 136 (⟨17830153,26214400,by decide,by decide⟩ : ℚ) (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9728_0_0v (by simp) n9728_0_0t7
private theorem n9728_0_0j8 : SpanFeatureComponent (atomOwner ⟨9728,by decide⟩) 136 (⟨17830153,26214400,by decide,by decide⟩ : ℚ) (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9728_0_0v (by simp) n9728_0_0t8
private theorem n9728_0_0j9 : SpanFeatureComponent (atomOwner ⟨9728,by decide⟩) 136 (⟨17830153,26214400,by decide,by decide⟩ : ℚ) (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9728_0_0v (by simp) n9728_0_0t9
private theorem n9728_0_0j4 : SpanFeatureComponent (atomOwner ⟨9728,by decide⟩) 136 (⟨17830153,26214400,by decide,by decide⟩ : ℚ) (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9728_valid endpointValue9729_valid endpointPass9728_4
private theorem n9728_0_0j10 : SpanFeatureComponent (atomOwner ⟨9728,by decide⟩) 136 (⟨17830153,26214400,by decide,by decide⟩ : ℚ) (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9728_valid endpointValue9729_valid endpointPass9728_10
theorem atomReplay9728 : Numerics.SpanFeatureBounds (atomOwner ⟨9728,by decide⟩) (atomSpan ⟨9728,by decide⟩) (atomLeft ⟨9728,by decide⟩) (atomRight ⟨9728,by decide⟩) := by
  have hs : atomSpan ⟨9728,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9728,by decide⟩ = (⟨17830153,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9728,by decide⟩ = (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9728_0_0j0
  · exact n9728_0_0j1
  · exact n9728_0_0j2
  · exact n9728_0_0j3
  · exact n9728_0_0j4
  · exact n9728_0_0j5
  · exact n9728_0_0j6
  · exact n9728_0_0j7
  · exact n9728_0_0j8
  · exact n9728_0_0j9
  · exact n9728_0_0j10
private theorem n9729_0_0j0 : SpanFeatureComponent (atomOwner ⟨9729,by decide⟩) 136 (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) (⟨60178141,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9729_0_0v (by simp) n9729_0_0t0
private theorem n9729_0_0j1 : SpanFeatureComponent (atomOwner ⟨9729,by decide⟩) 136 (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) (⟨60178141,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9729_0_0v (by simp) n9729_0_0t1
private theorem n9729_0_0j2 : SpanFeatureComponent (atomOwner ⟨9729,by decide⟩) 136 (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) (⟨60178141,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9729_0_0v (by simp) n9729_0_0t2
private theorem n9729_0_0j3 : SpanFeatureComponent (atomOwner ⟨9729,by decide⟩) 136 (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) (⟨60178141,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9729_0_0v (by simp) n9729_0_0t3
private theorem n9729_0_0j5 : SpanFeatureComponent (atomOwner ⟨9729,by decide⟩) 136 (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) (⟨60178141,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9729_0_0v (by simp) n9729_0_0t5
private theorem n9729_0_0j6 : SpanFeatureComponent (atomOwner ⟨9729,by decide⟩) 136 (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) (⟨60178141,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9729_0_0v (fun _ => activeSpan136) n9729_0_0t6
private theorem n9729_0_0j7 : SpanFeatureComponent (atomOwner ⟨9729,by decide⟩) 136 (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) (⟨60178141,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9729_0_0v (by simp) n9729_0_0t7
private theorem n9729_0_0j8 : SpanFeatureComponent (atomOwner ⟨9729,by decide⟩) 136 (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) (⟨60178141,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9729_0_0v (by simp) n9729_0_0t8
private theorem n9729_0_0j9 : SpanFeatureComponent (atomOwner ⟨9729,by decide⟩) 136 (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) (⟨60178141,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9729_0_0v (by simp) n9729_0_0t9
private theorem n9729_0_0j4 : SpanFeatureComponent (atomOwner ⟨9729,by decide⟩) 136 (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) (⟨60178141,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9729_valid endpointValue9730_valid endpointPass9729_4
private theorem n9729_0_0j10 : SpanFeatureComponent (atomOwner ⟨9729,by decide⟩) 136 (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) (⟨60178141,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9729_valid endpointValue9730_valid endpointPass9729_10
theorem atomReplay9729 : Numerics.SpanFeatureBounds (atomOwner ⟨9729,by decide⟩) (atomSpan ⟨9729,by decide⟩) (atomLeft ⟨9729,by decide⟩) (atomRight ⟨9729,by decide⟩) := by
  have hs : atomSpan ⟨9729,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9729,by decide⟩ = (⟨3851356589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9729,by decide⟩ = (⟨60178141,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9729_0_0j0
  · exact n9729_0_0j1
  · exact n9729_0_0j2
  · exact n9729_0_0j3
  · exact n9729_0_0j4
  · exact n9729_0_0j5
  · exact n9729_0_0j6
  · exact n9729_0_0j7
  · exact n9729_0_0j8
  · exact n9729_0_0j9
  · exact n9729_0_0j10
private theorem n9730_0_0j0 : SpanFeatureComponent (atomOwner ⟨9730,by decide⟩) 136 (⟨60178141,88473600,by decide,by decide⟩ : ℚ) (⟨142646161,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9730_0_0v (by simp) n9730_0_0t0
private theorem n9730_0_0j1 : SpanFeatureComponent (atomOwner ⟨9730,by decide⟩) 136 (⟨60178141,88473600,by decide,by decide⟩ : ℚ) (⟨142646161,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9730_0_0v (by simp) n9730_0_0t1
private theorem n9730_0_0j2 : SpanFeatureComponent (atomOwner ⟨9730,by decide⟩) 136 (⟨60178141,88473600,by decide,by decide⟩ : ℚ) (⟨142646161,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9730_0_0v (by simp) n9730_0_0t2
private theorem n9730_0_0j3 : SpanFeatureComponent (atomOwner ⟨9730,by decide⟩) 136 (⟨60178141,88473600,by decide,by decide⟩ : ℚ) (⟨142646161,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9730_0_0v (by simp) n9730_0_0t3
private theorem n9730_0_0j5 : SpanFeatureComponent (atomOwner ⟨9730,by decide⟩) 136 (⟨60178141,88473600,by decide,by decide⟩ : ℚ) (⟨142646161,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9730_0_0v (by simp) n9730_0_0t5
private theorem n9730_0_0j6 : SpanFeatureComponent (atomOwner ⟨9730,by decide⟩) 136 (⟨60178141,88473600,by decide,by decide⟩ : ℚ) (⟨142646161,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9730_0_0v (fun _ => activeSpan136) n9730_0_0t6
private theorem n9730_0_0j7 : SpanFeatureComponent (atomOwner ⟨9730,by decide⟩) 136 (⟨60178141,88473600,by decide,by decide⟩ : ℚ) (⟨142646161,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9730_0_0v (by simp) n9730_0_0t7
private theorem n9730_0_0j8 : SpanFeatureComponent (atomOwner ⟨9730,by decide⟩) 136 (⟨60178141,88473600,by decide,by decide⟩ : ℚ) (⟨142646161,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9730_0_0v (by simp) n9730_0_0t8
private theorem n9730_0_0j9 : SpanFeatureComponent (atomOwner ⟨9730,by decide⟩) 136 (⟨60178141,88473600,by decide,by decide⟩ : ℚ) (⟨142646161,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9730_0_0v (by simp) n9730_0_0t9
private theorem n9730_0_0j4 : SpanFeatureComponent (atomOwner ⟨9730,by decide⟩) 136 (⟨60178141,88473600,by decide,by decide⟩ : ℚ) (⟨142646161,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9730_valid endpointValue9731_valid endpointPass9730_4
private theorem n9730_0_0j10 : SpanFeatureComponent (atomOwner ⟨9730,by decide⟩) 136 (⟨60178141,88473600,by decide,by decide⟩ : ℚ) (⟨142646161,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9730_valid endpointValue9731_valid endpointPass9730_10
theorem atomReplay9730 : Numerics.SpanFeatureBounds (atomOwner ⟨9730,by decide⟩) (atomSpan ⟨9730,by decide⟩) (atomLeft ⟨9730,by decide⟩) (atomRight ⟨9730,by decide⟩) := by
  have hs : atomSpan ⟨9730,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9730,by decide⟩ = (⟨60178141,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9730,by decide⟩ = (⟨142646161,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9730_0_0j0
  · exact n9730_0_0j1
  · exact n9730_0_0j2
  · exact n9730_0_0j3
  · exact n9730_0_0j4
  · exact n9730_0_0j5
  · exact n9730_0_0j6
  · exact n9730_0_0j7
  · exact n9730_0_0j8
  · exact n9730_0_0j9
  · exact n9730_0_0j10
private theorem n9731_0_0j0 : SpanFeatureComponent (atomOwner ⟨9731,by decide⟩) 136 (⟨142646161,209715200,by decide,by decide⟩ : ℚ) (⟨481436569,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9731_0_0v (by simp) n9731_0_0t0
private theorem n9731_0_0j1 : SpanFeatureComponent (atomOwner ⟨9731,by decide⟩) 136 (⟨142646161,209715200,by decide,by decide⟩ : ℚ) (⟨481436569,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9731_0_0v (by simp) n9731_0_0t1
private theorem n9731_0_0j2 : SpanFeatureComponent (atomOwner ⟨9731,by decide⟩) 136 (⟨142646161,209715200,by decide,by decide⟩ : ℚ) (⟨481436569,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9731_0_0v (by simp) n9731_0_0t2
private theorem n9731_0_0j3 : SpanFeatureComponent (atomOwner ⟨9731,by decide⟩) 136 (⟨142646161,209715200,by decide,by decide⟩ : ℚ) (⟨481436569,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9731_0_0v (by simp) n9731_0_0t3
private theorem n9731_0_0j5 : SpanFeatureComponent (atomOwner ⟨9731,by decide⟩) 136 (⟨142646161,209715200,by decide,by decide⟩ : ℚ) (⟨481436569,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9731_0_0v (by simp) n9731_0_0t5
private theorem n9731_0_0j6 : SpanFeatureComponent (atomOwner ⟨9731,by decide⟩) 136 (⟨142646161,209715200,by decide,by decide⟩ : ℚ) (⟨481436569,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9731_0_0v (fun _ => activeSpan136) n9731_0_0t6
private theorem n9731_0_0j7 : SpanFeatureComponent (atomOwner ⟨9731,by decide⟩) 136 (⟨142646161,209715200,by decide,by decide⟩ : ℚ) (⟨481436569,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9731_0_0v (by simp) n9731_0_0t7
private theorem n9731_0_0j8 : SpanFeatureComponent (atomOwner ⟨9731,by decide⟩) 136 (⟨142646161,209715200,by decide,by decide⟩ : ℚ) (⟨481436569,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9731_0_0v (by simp) n9731_0_0t8
private theorem n9731_0_0j9 : SpanFeatureComponent (atomOwner ⟨9731,by decide⟩) 136 (⟨142646161,209715200,by decide,by decide⟩ : ℚ) (⟨481436569,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9731_0_0v (by simp) n9731_0_0t9
private theorem n9731_0_0j4 : SpanFeatureComponent (atomOwner ⟨9731,by decide⟩) 136 (⟨142646161,209715200,by decide,by decide⟩ : ℚ) (⟨481436569,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9731_valid endpointValue9732_valid endpointPass9731_4
private theorem n9731_0_0j10 : SpanFeatureComponent (atomOwner ⟨9731,by decide⟩) 136 (⟨142646161,209715200,by decide,by decide⟩ : ℚ) (⟨481436569,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9731_valid endpointValue9732_valid endpointPass9731_10
theorem atomReplay9731 : Numerics.SpanFeatureBounds (atomOwner ⟨9731,by decide⟩) (atomSpan ⟨9731,by decide⟩) (atomLeft ⟨9731,by decide⟩) (atomRight ⟨9731,by decide⟩) := by
  have hs : atomSpan ⟨9731,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9731,by decide⟩ = (⟨142646161,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9731,by decide⟩ = (⟨481436569,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9731_0_0j0
  · exact n9731_0_0j1
  · exact n9731_0_0j2
  · exact n9731_0_0j3
  · exact n9731_0_0j4
  · exact n9731_0_0j5
  · exact n9731_0_0j6
  · exact n9731_0_0j7
  · exact n9731_0_0j8
  · exact n9731_0_0j9
  · exact n9731_0_0j10
private theorem n9732_0_0j0 : SpanFeatureComponent (atomOwner ⟨9732,by decide⟩) 136 (⟨481436569,707788800,by decide,by decide⟩ : ℚ) (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9732_0_0v (by simp) n9732_0_0t0
private theorem n9732_0_0j1 : SpanFeatureComponent (atomOwner ⟨9732,by decide⟩) 136 (⟨481436569,707788800,by decide,by decide⟩ : ℚ) (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9732_0_0v (by simp) n9732_0_0t1
private theorem n9732_0_0j2 : SpanFeatureComponent (atomOwner ⟨9732,by decide⟩) 136 (⟨481436569,707788800,by decide,by decide⟩ : ℚ) (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9732_0_0v (by simp) n9732_0_0t2
private theorem n9732_0_0j3 : SpanFeatureComponent (atomOwner ⟨9732,by decide⟩) 136 (⟨481436569,707788800,by decide,by decide⟩ : ℚ) (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9732_0_0v (by simp) n9732_0_0t3
private theorem n9732_0_0j5 : SpanFeatureComponent (atomOwner ⟨9732,by decide⟩) 136 (⟨481436569,707788800,by decide,by decide⟩ : ℚ) (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9732_0_0v (by simp) n9732_0_0t5
private theorem n9732_0_0j6 : SpanFeatureComponent (atomOwner ⟨9732,by decide⟩) 136 (⟨481436569,707788800,by decide,by decide⟩ : ℚ) (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9732_0_0v (fun _ => activeSpan136) n9732_0_0t6
private theorem n9732_0_0j7 : SpanFeatureComponent (atomOwner ⟨9732,by decide⟩) 136 (⟨481436569,707788800,by decide,by decide⟩ : ℚ) (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9732_0_0v (by simp) n9732_0_0t7
private theorem n9732_0_0j8 : SpanFeatureComponent (atomOwner ⟨9732,by decide⟩) 136 (⟨481436569,707788800,by decide,by decide⟩ : ℚ) (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9732_0_0v (by simp) n9732_0_0t8
private theorem n9732_0_0j9 : SpanFeatureComponent (atomOwner ⟨9732,by decide⟩) 136 (⟨481436569,707788800,by decide,by decide⟩ : ℚ) (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9732_0_0v (by simp) n9732_0_0t9
private theorem n9732_0_0j4 : SpanFeatureComponent (atomOwner ⟨9732,by decide⟩) 136 (⟨481436569,707788800,by decide,by decide⟩ : ℚ) (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9732_valid endpointValue9733_valid endpointPass9732_4
private theorem n9732_0_0j10 : SpanFeatureComponent (atomOwner ⟨9732,by decide⟩) 136 (⟨481436569,707788800,by decide,by decide⟩ : ℚ) (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9732_valid endpointValue9733_valid endpointPass9732_10
theorem atomReplay9732 : Numerics.SpanFeatureBounds (atomOwner ⟨9732,by decide⟩) (atomSpan ⟨9732,by decide⟩) (atomLeft ⟨9732,by decide⟩) (atomRight ⟨9732,by decide⟩) := by
  have hs : atomSpan ⟨9732,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9732,by decide⟩ = (⟨481436569,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9732,by decide⟩ = (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9732_0_0j0
  · exact n9732_0_0j1
  · exact n9732_0_0j2
  · exact n9732_0_0j3
  · exact n9732_0_0j4
  · exact n9732_0_0j5
  · exact n9732_0_0j6
  · exact n9732_0_0j7
  · exact n9732_0_0j8
  · exact n9732_0_0j9
  · exact n9732_0_0j10
private theorem n9733_0_0j0 : SpanFeatureComponent (atomOwner ⟨9733,by decide⟩) 136 (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) (⟨34827,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9733_0_0v (by simp) n9733_0_0t0
private theorem n9733_0_0j1 : SpanFeatureComponent (atomOwner ⟨9733,by decide⟩) 136 (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) (⟨34827,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9733_0_0v (by simp) n9733_0_0t1
private theorem n9733_0_0j2 : SpanFeatureComponent (atomOwner ⟨9733,by decide⟩) 136 (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) (⟨34827,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9733_0_0v (by simp) n9733_0_0t2
private theorem n9733_0_0j3 : SpanFeatureComponent (atomOwner ⟨9733,by decide⟩) 136 (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) (⟨34827,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9733_0_0v (by simp) n9733_0_0t3
private theorem n9733_0_0j5 : SpanFeatureComponent (atomOwner ⟨9733,by decide⟩) 136 (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) (⟨34827,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9733_0_0v (by simp) n9733_0_0t5
private theorem n9733_0_0j6 : SpanFeatureComponent (atomOwner ⟨9733,by decide⟩) 136 (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) (⟨34827,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9733_0_0v (fun _ => activeSpan136) n9733_0_0t6
private theorem n9733_0_0j7 : SpanFeatureComponent (atomOwner ⟨9733,by decide⟩) 136 (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) (⟨34827,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9733_0_0v (by simp) n9733_0_0t7
private theorem n9733_0_0j8 : SpanFeatureComponent (atomOwner ⟨9733,by decide⟩) 136 (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) (⟨34827,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9733_0_0v (by simp) n9733_0_0t8
private theorem n9733_0_0j9 : SpanFeatureComponent (atomOwner ⟨9733,by decide⟩) 136 (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) (⟨34827,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9733_0_0v (by simp) n9733_0_0t9
private theorem n9733_0_0j4 : SpanFeatureComponent (atomOwner ⟨9733,by decide⟩) 136 (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) (⟨34827,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9733_valid endpointValue9734_valid endpointPass9733_4
private theorem n9733_0_0j10 : SpanFeatureComponent (atomOwner ⟨9733,by decide⟩) 136 (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) (⟨34827,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9733_valid endpointValue9734_valid endpointPass9733_10
theorem atomReplay9733 : Numerics.SpanFeatureBounds (atomOwner ⟨9733,by decide⟩) (atomSpan ⟨9733,by decide⟩) (atomLeft ⟨9733,by decide⟩) (atomRight ⟨9733,by decide⟩) := by
  have hs : atomSpan ⟨9733,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9733,by decide⟩ = (⟨3851539633,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9733,by decide⟩ = (⟨34827,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9733_0_0j0
  · exact n9733_0_0j1
  · exact n9733_0_0j2
  · exact n9733_0_0j3
  · exact n9733_0_0j4
  · exact n9733_0_0j5
  · exact n9733_0_0j6
  · exact n9733_0_0j7
  · exact n9733_0_0j8
  · exact n9733_0_0j9
  · exact n9733_0_0j10
private theorem n9734_0_0j0 : SpanFeatureComponent (atomOwner ⟨9734,by decide⟩) 136 (⟨34827,51200,by decide,by decide⟩ : ℚ) (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9734_0_0v (by simp) n9734_0_0t0
private theorem n9734_0_0j1 : SpanFeatureComponent (atomOwner ⟨9734,by decide⟩) 136 (⟨34827,51200,by decide,by decide⟩ : ℚ) (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9734_0_0v (by simp) n9734_0_0t1
private theorem n9734_0_0j2 : SpanFeatureComponent (atomOwner ⟨9734,by decide⟩) 136 (⟨34827,51200,by decide,by decide⟩ : ℚ) (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9734_0_0v (by simp) n9734_0_0t2
private theorem n9734_0_0j3 : SpanFeatureComponent (atomOwner ⟨9734,by decide⟩) 136 (⟨34827,51200,by decide,by decide⟩ : ℚ) (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9734_0_0v (by simp) n9734_0_0t3
private theorem n9734_0_0j5 : SpanFeatureComponent (atomOwner ⟨9734,by decide⟩) 136 (⟨34827,51200,by decide,by decide⟩ : ℚ) (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9734_0_0v (by simp) n9734_0_0t5
private theorem n9734_0_0j6 : SpanFeatureComponent (atomOwner ⟨9734,by decide⟩) 136 (⟨34827,51200,by decide,by decide⟩ : ℚ) (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9734_0_0v (fun _ => activeSpan136) n9734_0_0t6
private theorem n9734_0_0j7 : SpanFeatureComponent (atomOwner ⟨9734,by decide⟩) 136 (⟨34827,51200,by decide,by decide⟩ : ℚ) (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9734_0_0v (by simp) n9734_0_0t7
private theorem n9734_0_0j8 : SpanFeatureComponent (atomOwner ⟨9734,by decide⟩) 136 (⟨34827,51200,by decide,by decide⟩ : ℚ) (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9734_0_0v (by simp) n9734_0_0t8
private theorem n9734_0_0j9 : SpanFeatureComponent (atomOwner ⟨9734,by decide⟩) 136 (⟨34827,51200,by decide,by decide⟩ : ℚ) (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9734_0_0v (by simp) n9734_0_0t9
private theorem n9734_0_0j4 : SpanFeatureComponent (atomOwner ⟨9734,by decide⟩) 136 (⟨34827,51200,by decide,by decide⟩ : ℚ) (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9734_valid endpointValue9735_valid endpointPass9734_4
private theorem n9734_0_0j10 : SpanFeatureComponent (atomOwner ⟨9734,by decide⟩) 136 (⟨34827,51200,by decide,by decide⟩ : ℚ) (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9734_valid endpointValue9735_valid endpointPass9734_10
theorem atomReplay9734 : Numerics.SpanFeatureBounds (atomOwner ⟨9734,by decide⟩) (atomSpan ⟨9734,by decide⟩) (atomLeft ⟨9734,by decide⟩) (atomRight ⟨9734,by decide⟩) := by
  have hs : atomSpan ⟨9734,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9734,by decide⟩ = (⟨34827,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9734,by decide⟩ = (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9734_0_0j0
  · exact n9734_0_0j1
  · exact n9734_0_0j2
  · exact n9734_0_0j3
  · exact n9734_0_0j4
  · exact n9734_0_0j5
  · exact n9734_0_0j6
  · exact n9734_0_0j7
  · exact n9734_0_0j8
  · exact n9734_0_0j9
  · exact n9734_0_0j10
private theorem n9735_0_0j0 : SpanFeatureComponent (atomOwner ⟨9735,by decide⟩) 136 (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) (⟨481460759,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9735_0_0v (by simp) n9735_0_0t0
private theorem n9735_0_0j1 : SpanFeatureComponent (atomOwner ⟨9735,by decide⟩) 136 (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) (⟨481460759,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9735_0_0v (by simp) n9735_0_0t1
private theorem n9735_0_0j2 : SpanFeatureComponent (atomOwner ⟨9735,by decide⟩) 136 (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) (⟨481460759,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9735_0_0v (by simp) n9735_0_0t2
private theorem n9735_0_0j3 : SpanFeatureComponent (atomOwner ⟨9735,by decide⟩) 136 (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) (⟨481460759,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9735_0_0v (by simp) n9735_0_0t3
private theorem n9735_0_0j5 : SpanFeatureComponent (atomOwner ⟨9735,by decide⟩) 136 (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) (⟨481460759,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9735_0_0v (by simp) n9735_0_0t5
private theorem n9735_0_0j6 : SpanFeatureComponent (atomOwner ⟨9735,by decide⟩) 136 (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) (⟨481460759,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9735_0_0v (fun _ => activeSpan136) n9735_0_0t6
private theorem n9735_0_0j7 : SpanFeatureComponent (atomOwner ⟨9735,by decide⟩) 136 (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) (⟨481460759,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9735_0_0v (by simp) n9735_0_0t7
private theorem n9735_0_0j8 : SpanFeatureComponent (atomOwner ⟨9735,by decide⟩) 136 (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) (⟨481460759,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9735_0_0v (by simp) n9735_0_0t8
private theorem n9735_0_0j9 : SpanFeatureComponent (atomOwner ⟨9735,by decide⟩) 136 (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) (⟨481460759,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9735_0_0v (by simp) n9735_0_0t9
private theorem n9735_0_0j4 : SpanFeatureComponent (atomOwner ⟨9735,by decide⟩) 136 (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) (⟨481460759,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9735_valid endpointValue9736_valid endpointPass9735_4
private theorem n9735_0_0j10 : SpanFeatureComponent (atomOwner ⟨9735,by decide⟩) 136 (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) (⟨481460759,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9735_valid endpointValue9736_valid endpointPass9735_10
theorem atomReplay9735 : Numerics.SpanFeatureBounds (atomOwner ⟨9735,by decide⟩) (atomSpan ⟨9735,by decide⟩) (atomLeft ⟨9735,by decide⟩) (atomRight ⟨9735,by decide⟩) := by
  have hs : atomSpan ⟨9735,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9735,by decide⟩ = (⟨3851636399,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9735,by decide⟩ = (⟨481460759,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9735_0_0j0
  · exact n9735_0_0j1
  · exact n9735_0_0j2
  · exact n9735_0_0j3
  · exact n9735_0_0j4
  · exact n9735_0_0j5
  · exact n9735_0_0j6
  · exact n9735_0_0j7
  · exact n9735_0_0j8
  · exact n9735_0_0j9
  · exact n9735_0_0j10
private theorem n9736_0_0j0 : SpanFeatureComponent (atomOwner ⟨9736,by decide⟩) 136 (⟨481460759,707788800,by decide,by decide⟩ : ℚ) (⟨142656911,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9736_0_0v (by simp) n9736_0_0t0
private theorem n9736_0_0j1 : SpanFeatureComponent (atomOwner ⟨9736,by decide⟩) 136 (⟨481460759,707788800,by decide,by decide⟩ : ℚ) (⟨142656911,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9736_0_0v (by simp) n9736_0_0t1
private theorem n9736_0_0j2 : SpanFeatureComponent (atomOwner ⟨9736,by decide⟩) 136 (⟨481460759,707788800,by decide,by decide⟩ : ℚ) (⟨142656911,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9736_0_0v (by simp) n9736_0_0t2
private theorem n9736_0_0j3 : SpanFeatureComponent (atomOwner ⟨9736,by decide⟩) 136 (⟨481460759,707788800,by decide,by decide⟩ : ℚ) (⟨142656911,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9736_0_0v (by simp) n9736_0_0t3
private theorem n9736_0_0j5 : SpanFeatureComponent (atomOwner ⟨9736,by decide⟩) 136 (⟨481460759,707788800,by decide,by decide⟩ : ℚ) (⟨142656911,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9736_0_0v (by simp) n9736_0_0t5
private theorem n9736_0_0j6 : SpanFeatureComponent (atomOwner ⟨9736,by decide⟩) 136 (⟨481460759,707788800,by decide,by decide⟩ : ℚ) (⟨142656911,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9736_0_0v (fun _ => activeSpan136) n9736_0_0t6
private theorem n9736_0_0j7 : SpanFeatureComponent (atomOwner ⟨9736,by decide⟩) 136 (⟨481460759,707788800,by decide,by decide⟩ : ℚ) (⟨142656911,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9736_0_0v (by simp) n9736_0_0t7
private theorem n9736_0_0j8 : SpanFeatureComponent (atomOwner ⟨9736,by decide⟩) 136 (⟨481460759,707788800,by decide,by decide⟩ : ℚ) (⟨142656911,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9736_0_0v (by simp) n9736_0_0t8
private theorem n9736_0_0j9 : SpanFeatureComponent (atomOwner ⟨9736,by decide⟩) 136 (⟨481460759,707788800,by decide,by decide⟩ : ℚ) (⟨142656911,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9736_0_0v (by simp) n9736_0_0t9
private theorem n9736_0_0j4 : SpanFeatureComponent (atomOwner ⟨9736,by decide⟩) 136 (⟨481460759,707788800,by decide,by decide⟩ : ℚ) (⟨142656911,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9736_valid endpointValue9737_valid endpointPass9736_4
private theorem n9736_0_0j10 : SpanFeatureComponent (atomOwner ⟨9736,by decide⟩) 136 (⟨481460759,707788800,by decide,by decide⟩ : ℚ) (⟨142656911,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9736_valid endpointValue9737_valid endpointPass9736_10
theorem atomReplay9736 : Numerics.SpanFeatureBounds (atomOwner ⟨9736,by decide⟩) (atomSpan ⟨9736,by decide⟩) (atomLeft ⟨9736,by decide⟩) (atomRight ⟨9736,by decide⟩) := by
  have hs : atomSpan ⟨9736,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9736,by decide⟩ = (⟨481460759,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9736,by decide⟩ = (⟨142656911,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9736_0_0j0
  · exact n9736_0_0j1
  · exact n9736_0_0j2
  · exact n9736_0_0j3
  · exact n9736_0_0j4
  · exact n9736_0_0j5
  · exact n9736_0_0j6
  · exact n9736_0_0j7
  · exact n9736_0_0j8
  · exact n9736_0_0j9
  · exact n9736_0_0j10
private theorem n9737_0_0j0 : SpanFeatureComponent (atomOwner ⟨9737,by decide⟩) 136 (⟨142656911,209715200,by decide,by decide⟩ : ℚ) (⟨60184187,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9737_0_0v (by simp) n9737_0_0t0
private theorem n9737_0_0j1 : SpanFeatureComponent (atomOwner ⟨9737,by decide⟩) 136 (⟨142656911,209715200,by decide,by decide⟩ : ℚ) (⟨60184187,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9737_0_0v (by simp) n9737_0_0t1
private theorem n9737_0_0j2 : SpanFeatureComponent (atomOwner ⟨9737,by decide⟩) 136 (⟨142656911,209715200,by decide,by decide⟩ : ℚ) (⟨60184187,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9737_0_0v (by simp) n9737_0_0t2
private theorem n9737_0_0j3 : SpanFeatureComponent (atomOwner ⟨9737,by decide⟩) 136 (⟨142656911,209715200,by decide,by decide⟩ : ℚ) (⟨60184187,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9737_0_0v (by simp) n9737_0_0t3
private theorem n9737_0_0j5 : SpanFeatureComponent (atomOwner ⟨9737,by decide⟩) 136 (⟨142656911,209715200,by decide,by decide⟩ : ℚ) (⟨60184187,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9737_0_0v (by simp) n9737_0_0t5
private theorem n9737_0_0j6 : SpanFeatureComponent (atomOwner ⟨9737,by decide⟩) 136 (⟨142656911,209715200,by decide,by decide⟩ : ℚ) (⟨60184187,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9737_0_0v (fun _ => activeSpan136) n9737_0_0t6
private theorem n9737_0_0j7 : SpanFeatureComponent (atomOwner ⟨9737,by decide⟩) 136 (⟨142656911,209715200,by decide,by decide⟩ : ℚ) (⟨60184187,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9737_0_0v (by simp) n9737_0_0t7
private theorem n9737_0_0j8 : SpanFeatureComponent (atomOwner ⟨9737,by decide⟩) 136 (⟨142656911,209715200,by decide,by decide⟩ : ℚ) (⟨60184187,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9737_0_0v (by simp) n9737_0_0t8
private theorem n9737_0_0j9 : SpanFeatureComponent (atomOwner ⟨9737,by decide⟩) 136 (⟨142656911,209715200,by decide,by decide⟩ : ℚ) (⟨60184187,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9737_0_0v (by simp) n9737_0_0t9
private theorem n9737_0_0j4 : SpanFeatureComponent (atomOwner ⟨9737,by decide⟩) 136 (⟨142656911,209715200,by decide,by decide⟩ : ℚ) (⟨60184187,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9737_valid endpointValue9738_valid endpointPass9737_4
private theorem n9737_0_0j10 : SpanFeatureComponent (atomOwner ⟨9737,by decide⟩) 136 (⟨142656911,209715200,by decide,by decide⟩ : ℚ) (⟨60184187,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9737_valid endpointValue9738_valid endpointPass9737_10
theorem atomReplay9737 : Numerics.SpanFeatureBounds (atomOwner ⟨9737,by decide⟩) (atomSpan ⟨9737,by decide⟩) (atomLeft ⟨9737,by decide⟩) (atomRight ⟨9737,by decide⟩) := by
  have hs : atomSpan ⟨9737,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9737,by decide⟩ = (⟨142656911,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9737,by decide⟩ = (⟨60184187,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9737_0_0j0
  · exact n9737_0_0j1
  · exact n9737_0_0j2
  · exact n9737_0_0j3
  · exact n9737_0_0j4
  · exact n9737_0_0j5
  · exact n9737_0_0j6
  · exact n9737_0_0j7
  · exact n9737_0_0j8
  · exact n9737_0_0j9
  · exact n9737_0_0j10
private theorem n9738_0_0j0 : SpanFeatureComponent (atomOwner ⟨9738,by decide⟩) 136 (⟨60184187,88473600,by decide,by decide⟩ : ℚ) (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9738_0_0v (by simp) n9738_0_0t0
private theorem n9738_0_0j1 : SpanFeatureComponent (atomOwner ⟨9738,by decide⟩) 136 (⟨60184187,88473600,by decide,by decide⟩ : ℚ) (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9738_0_0v (by simp) n9738_0_0t1
private theorem n9738_0_0j2 : SpanFeatureComponent (atomOwner ⟨9738,by decide⟩) 136 (⟨60184187,88473600,by decide,by decide⟩ : ℚ) (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9738_0_0v (by simp) n9738_0_0t2
private theorem n9738_0_0j3 : SpanFeatureComponent (atomOwner ⟨9738,by decide⟩) 136 (⟨60184187,88473600,by decide,by decide⟩ : ℚ) (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9738_0_0v (by simp) n9738_0_0t3
private theorem n9738_0_0j5 : SpanFeatureComponent (atomOwner ⟨9738,by decide⟩) 136 (⟨60184187,88473600,by decide,by decide⟩ : ℚ) (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9738_0_0v (by simp) n9738_0_0t5
private theorem n9738_0_0j6 : SpanFeatureComponent (atomOwner ⟨9738,by decide⟩) 136 (⟨60184187,88473600,by decide,by decide⟩ : ℚ) (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9738_0_0v (fun _ => activeSpan136) n9738_0_0t6
private theorem n9738_0_0j7 : SpanFeatureComponent (atomOwner ⟨9738,by decide⟩) 136 (⟨60184187,88473600,by decide,by decide⟩ : ℚ) (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9738_0_0v (by simp) n9738_0_0t7
private theorem n9738_0_0j8 : SpanFeatureComponent (atomOwner ⟨9738,by decide⟩) 136 (⟨60184187,88473600,by decide,by decide⟩ : ℚ) (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9738_0_0v (by simp) n9738_0_0t8
private theorem n9738_0_0j9 : SpanFeatureComponent (atomOwner ⟨9738,by decide⟩) 136 (⟨60184187,88473600,by decide,by decide⟩ : ℚ) (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9738_0_0v (by simp) n9738_0_0t9
private theorem n9738_0_0j4 : SpanFeatureComponent (atomOwner ⟨9738,by decide⟩) 136 (⟨60184187,88473600,by decide,by decide⟩ : ℚ) (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9738_valid endpointValue9739_valid endpointPass9738_4
private theorem n9738_0_0j10 : SpanFeatureComponent (atomOwner ⟨9738,by decide⟩) 136 (⟨60184187,88473600,by decide,by decide⟩ : ℚ) (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9738_valid endpointValue9739_valid endpointPass9738_10
theorem atomReplay9738 : Numerics.SpanFeatureBounds (atomOwner ⟨9738,by decide⟩) (atomSpan ⟨9738,by decide⟩) (atomLeft ⟨9738,by decide⟩) (atomRight ⟨9738,by decide⟩) := by
  have hs : atomSpan ⟨9738,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9738,by decide⟩ = (⟨60184187,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9738,by decide⟩ = (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9738_0_0j0
  · exact n9738_0_0j1
  · exact n9738_0_0j2
  · exact n9738_0_0j3
  · exact n9738_0_0j4
  · exact n9738_0_0j5
  · exact n9738_0_0j6
  · exact n9738_0_0j7
  · exact n9738_0_0j8
  · exact n9738_0_0j9
  · exact n9738_0_0j10
private theorem n9739_0_0j0 : SpanFeatureComponent (atomOwner ⟨9739,by decide⟩) 136 (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) (⟨17832839,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9739_0_0v (by simp) n9739_0_0t0
private theorem n9739_0_0j1 : SpanFeatureComponent (atomOwner ⟨9739,by decide⟩) 136 (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) (⟨17832839,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9739_0_0v (by simp) n9739_0_0t1
private theorem n9739_0_0j2 : SpanFeatureComponent (atomOwner ⟨9739,by decide⟩) 136 (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) (⟨17832839,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9739_0_0v (by simp) n9739_0_0t2
private theorem n9739_0_0j3 : SpanFeatureComponent (atomOwner ⟨9739,by decide⟩) 136 (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) (⟨17832839,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9739_0_0v (by simp) n9739_0_0t3
private theorem n9739_0_0j5 : SpanFeatureComponent (atomOwner ⟨9739,by decide⟩) 136 (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) (⟨17832839,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9739_0_0v (by simp) n9739_0_0t5
private theorem n9739_0_0j6 : SpanFeatureComponent (atomOwner ⟨9739,by decide⟩) 136 (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) (⟨17832839,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9739_0_0v (fun _ => activeSpan136) n9739_0_0t6
private theorem n9739_0_0j7 : SpanFeatureComponent (atomOwner ⟨9739,by decide⟩) 136 (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) (⟨17832839,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9739_0_0v (by simp) n9739_0_0t7
private theorem n9739_0_0j8 : SpanFeatureComponent (atomOwner ⟨9739,by decide⟩) 136 (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) (⟨17832839,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9739_0_0v (by simp) n9739_0_0t8
private theorem n9739_0_0j9 : SpanFeatureComponent (atomOwner ⟨9739,by decide⟩) 136 (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) (⟨17832839,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9739_0_0v (by simp) n9739_0_0t9
private theorem n9739_0_0j4 : SpanFeatureComponent (atomOwner ⟨9739,by decide⟩) 136 (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) (⟨17832839,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9739_valid endpointValue9740_valid endpointPass9739_4
private theorem n9739_0_0j10 : SpanFeatureComponent (atomOwner ⟨9739,by decide⟩) 136 (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) (⟨17832839,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9739_valid endpointValue9740_valid endpointPass9739_10
theorem atomReplay9739 : Numerics.SpanFeatureBounds (atomOwner ⟨9739,by decide⟩) (atomSpan ⟨9739,by decide⟩) (atomLeft ⟨9739,by decide⟩) (atomRight ⟨9739,by decide⟩) := by
  have hs : atomSpan ⟨9739,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9739,by decide⟩ = (⟨3851840179,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9739,by decide⟩ = (⟨17832839,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9739_0_0j0
  · exact n9739_0_0j1
  · exact n9739_0_0j2
  · exact n9739_0_0j3
  · exact n9739_0_0j4
  · exact n9739_0_0j5
  · exact n9739_0_0j6
  · exact n9739_0_0j7
  · exact n9739_0_0j8
  · exact n9739_0_0j9
  · exact n9739_0_0j10
private theorem n9740_0_0j0 : SpanFeatureComponent (atomOwner ⟨9740,by decide⟩) 136 (⟨17832839,26214400,by decide,by decide⟩ : ℚ) (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9740_0_0v (by simp) n9740_0_0t0
private theorem n9740_0_0j1 : SpanFeatureComponent (atomOwner ⟨9740,by decide⟩) 136 (⟨17832839,26214400,by decide,by decide⟩ : ℚ) (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9740_0_0v (by simp) n9740_0_0t1
private theorem n9740_0_0j2 : SpanFeatureComponent (atomOwner ⟨9740,by decide⟩) 136 (⟨17832839,26214400,by decide,by decide⟩ : ℚ) (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9740_0_0v (by simp) n9740_0_0t2
private theorem n9740_0_0j3 : SpanFeatureComponent (atomOwner ⟨9740,by decide⟩) 136 (⟨17832839,26214400,by decide,by decide⟩ : ℚ) (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9740_0_0v (by simp) n9740_0_0t3
private theorem n9740_0_0j5 : SpanFeatureComponent (atomOwner ⟨9740,by decide⟩) 136 (⟨17832839,26214400,by decide,by decide⟩ : ℚ) (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9740_0_0v (by simp) n9740_0_0t5
private theorem n9740_0_0j6 : SpanFeatureComponent (atomOwner ⟨9740,by decide⟩) 136 (⟨17832839,26214400,by decide,by decide⟩ : ℚ) (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9740_0_0v (fun _ => activeSpan136) n9740_0_0t6
private theorem n9740_0_0j7 : SpanFeatureComponent (atomOwner ⟨9740,by decide⟩) 136 (⟨17832839,26214400,by decide,by decide⟩ : ℚ) (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9740_0_0v (by simp) n9740_0_0t7
private theorem n9740_0_0j8 : SpanFeatureComponent (atomOwner ⟨9740,by decide⟩) 136 (⟨17832839,26214400,by decide,by decide⟩ : ℚ) (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9740_0_0v (by simp) n9740_0_0t8
private theorem n9740_0_0j9 : SpanFeatureComponent (atomOwner ⟨9740,by decide⟩) 136 (⟨17832839,26214400,by decide,by decide⟩ : ℚ) (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9740_0_0v (by simp) n9740_0_0t9
private theorem n9740_0_0j4 : SpanFeatureComponent (atomOwner ⟨9740,by decide⟩) 136 (⟨17832839,26214400,by decide,by decide⟩ : ℚ) (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9740_valid endpointValue9741_valid endpointPass9740_4
private theorem n9740_0_0j10 : SpanFeatureComponent (atomOwner ⟨9740,by decide⟩) 136 (⟨17832839,26214400,by decide,by decide⟩ : ℚ) (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9740_valid endpointValue9741_valid endpointPass9740_10
theorem atomReplay9740 : Numerics.SpanFeatureBounds (atomOwner ⟨9740,by decide⟩) (atomSpan ⟨9740,by decide⟩) (atomLeft ⟨9740,by decide⟩) (atomRight ⟨9740,by decide⟩) := by
  have hs : atomSpan ⟨9740,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9740,by decide⟩ = (⟨17832839,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9740,by decide⟩ = (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9740_0_0j0
  · exact n9740_0_0j1
  · exact n9740_0_0j2
  · exact n9740_0_0j3
  · exact n9740_0_0j4
  · exact n9740_0_0j5
  · exact n9740_0_0j6
  · exact n9740_0_0j7
  · exact n9740_0_0j8
  · exact n9740_0_0j9
  · exact n9740_0_0j10
private theorem n9741_0_0j0 : SpanFeatureComponent (atomOwner ⟨9741,by decide⟩) 136 (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) (⟨7523441,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9741_0_0v (by simp) n9741_0_0t0
private theorem n9741_0_0j1 : SpanFeatureComponent (atomOwner ⟨9741,by decide⟩) 136 (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) (⟨7523441,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9741_0_0v (by simp) n9741_0_0t1
private theorem n9741_0_0j2 : SpanFeatureComponent (atomOwner ⟨9741,by decide⟩) 136 (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) (⟨7523441,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9741_0_0v (by simp) n9741_0_0t2
private theorem n9741_0_0j3 : SpanFeatureComponent (atomOwner ⟨9741,by decide⟩) 136 (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) (⟨7523441,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9741_0_0v (by simp) n9741_0_0t3
private theorem n9741_0_0j5 : SpanFeatureComponent (atomOwner ⟨9741,by decide⟩) 136 (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) (⟨7523441,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9741_0_0v (by simp) n9741_0_0t5
private theorem n9741_0_0j6 : SpanFeatureComponent (atomOwner ⟨9741,by decide⟩) 136 (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) (⟨7523441,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9741_0_0v (fun _ => activeSpan136) n9741_0_0t6
private theorem n9741_0_0j7 : SpanFeatureComponent (atomOwner ⟨9741,by decide⟩) 136 (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) (⟨7523441,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9741_0_0v (by simp) n9741_0_0t7
private theorem n9741_0_0j8 : SpanFeatureComponent (atomOwner ⟨9741,by decide⟩) 136 (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) (⟨7523441,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9741_0_0v (by simp) n9741_0_0t8
private theorem n9741_0_0j9 : SpanFeatureComponent (atomOwner ⟨9741,by decide⟩) 136 (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) (⟨7523441,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9741_0_0v (by simp) n9741_0_0t9
private theorem n9741_0_0j4 : SpanFeatureComponent (atomOwner ⟨9741,by decide⟩) 136 (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) (⟨7523441,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9741_valid endpointValue9742_valid endpointPass9741_4
private theorem n9741_0_0j10 : SpanFeatureComponent (atomOwner ⟨9741,by decide⟩) 136 (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) (⟨7523441,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9741_valid endpointValue9742_valid endpointPass9741_10
theorem atomReplay9741 : Numerics.SpanFeatureBounds (atomOwner ⟨9741,by decide⟩) (atomSpan ⟨9741,by decide⟩) (atomLeft ⟨9741,by decide⟩) (atomRight ⟨9741,by decide⟩) := by
  have hs : atomSpan ⟨9741,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9741,by decide⟩ = (⟨3851947097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9741,by decide⟩ = (⟨7523441,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9741_0_0j0
  · exact n9741_0_0j1
  · exact n9741_0_0j2
  · exact n9741_0_0j3
  · exact n9741_0_0j4
  · exact n9741_0_0j5
  · exact n9741_0_0j6
  · exact n9741_0_0j7
  · exact n9741_0_0j8
  · exact n9741_0_0j9
  · exact n9741_0_0j10
private theorem n9742_0_0j0 : SpanFeatureComponent (atomOwner ⟨9742,by decide⟩) 136 (⟨7523441,11059200,by decide,by decide⟩ : ℚ) (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9742_0_0v (by simp) n9742_0_0t0
private theorem n9742_0_0j1 : SpanFeatureComponent (atomOwner ⟨9742,by decide⟩) 136 (⟨7523441,11059200,by decide,by decide⟩ : ℚ) (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9742_0_0v (by simp) n9742_0_0t1
private theorem n9742_0_0j2 : SpanFeatureComponent (atomOwner ⟨9742,by decide⟩) 136 (⟨7523441,11059200,by decide,by decide⟩ : ℚ) (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9742_0_0v (by simp) n9742_0_0t2
private theorem n9742_0_0j3 : SpanFeatureComponent (atomOwner ⟨9742,by decide⟩) 136 (⟨7523441,11059200,by decide,by decide⟩ : ℚ) (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9742_0_0v (by simp) n9742_0_0t3
private theorem n9742_0_0j5 : SpanFeatureComponent (atomOwner ⟨9742,by decide⟩) 136 (⟨7523441,11059200,by decide,by decide⟩ : ℚ) (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9742_0_0v (by simp) n9742_0_0t5
private theorem n9742_0_0j6 : SpanFeatureComponent (atomOwner ⟨9742,by decide⟩) 136 (⟨7523441,11059200,by decide,by decide⟩ : ℚ) (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9742_0_0v (fun _ => activeSpan136) n9742_0_0t6
private theorem n9742_0_0j7 : SpanFeatureComponent (atomOwner ⟨9742,by decide⟩) 136 (⟨7523441,11059200,by decide,by decide⟩ : ℚ) (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9742_0_0v (by simp) n9742_0_0t7
private theorem n9742_0_0j8 : SpanFeatureComponent (atomOwner ⟨9742,by decide⟩) 136 (⟨7523441,11059200,by decide,by decide⟩ : ℚ) (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9742_0_0v (by simp) n9742_0_0t8
private theorem n9742_0_0j9 : SpanFeatureComponent (atomOwner ⟨9742,by decide⟩) 136 (⟨7523441,11059200,by decide,by decide⟩ : ℚ) (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9742_0_0v (by simp) n9742_0_0t9
private theorem n9742_0_0j4 : SpanFeatureComponent (atomOwner ⟨9742,by decide⟩) 136 (⟨7523441,11059200,by decide,by decide⟩ : ℚ) (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9742_valid endpointValue9743_valid endpointPass9742_4
private theorem n9742_0_0j10 : SpanFeatureComponent (atomOwner ⟨9742,by decide⟩) 136 (⟨7523441,11059200,by decide,by decide⟩ : ℚ) (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9742_valid endpointValue9743_valid endpointPass9742_10
theorem atomReplay9742 : Numerics.SpanFeatureBounds (atomOwner ⟨9742,by decide⟩) (atomSpan ⟨9742,by decide⟩) (atomLeft ⟨9742,by decide⟩) (atomRight ⟨9742,by decide⟩) := by
  have hs : atomSpan ⟨9742,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9742,by decide⟩ = (⟨7523441,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9742,by decide⟩ = (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9742_0_0j0
  · exact n9742_0_0j1
  · exact n9742_0_0j2
  · exact n9742_0_0j3
  · exact n9742_0_0j4
  · exact n9742_0_0j5
  · exact n9742_0_0j6
  · exact n9742_0_0j7
  · exact n9742_0_0j8
  · exact n9742_0_0j9
  · exact n9742_0_0j10
private theorem n9743_0_0j0 : SpanFeatureComponent (atomOwner ⟨9743,by decide⟩) 136 (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) (⟨142668789,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9743_0_0v (by simp) n9743_0_0t0
private theorem n9743_0_0j1 : SpanFeatureComponent (atomOwner ⟨9743,by decide⟩) 136 (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) (⟨142668789,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9743_0_0v (by simp) n9743_0_0t1
private theorem n9743_0_0j2 : SpanFeatureComponent (atomOwner ⟨9743,by decide⟩) 136 (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) (⟨142668789,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9743_0_0v (by simp) n9743_0_0t2
private theorem n9743_0_0j3 : SpanFeatureComponent (atomOwner ⟨9743,by decide⟩) 136 (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) (⟨142668789,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9743_0_0v (by simp) n9743_0_0t3
private theorem n9743_0_0j5 : SpanFeatureComponent (atomOwner ⟨9743,by decide⟩) 136 (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) (⟨142668789,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9743_0_0v (by simp) n9743_0_0t5
private theorem n9743_0_0j6 : SpanFeatureComponent (atomOwner ⟨9743,by decide⟩) 136 (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) (⟨142668789,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9743_0_0v (fun _ => activeSpan136) n9743_0_0t6
private theorem n9743_0_0j7 : SpanFeatureComponent (atomOwner ⟨9743,by decide⟩) 136 (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) (⟨142668789,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9743_0_0v (by simp) n9743_0_0t7
private theorem n9743_0_0j8 : SpanFeatureComponent (atomOwner ⟨9743,by decide⟩) 136 (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) (⟨142668789,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9743_0_0v (by simp) n9743_0_0t8
private theorem n9743_0_0j9 : SpanFeatureComponent (atomOwner ⟨9743,by decide⟩) 136 (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) (⟨142668789,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9743_0_0v (by simp) n9743_0_0t9
private theorem n9743_0_0j4 : SpanFeatureComponent (atomOwner ⟨9743,by decide⟩) 136 (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) (⟨142668789,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9743_valid endpointValue9744_valid endpointPass9743_4
private theorem n9743_0_0j10 : SpanFeatureComponent (atomOwner ⟨9743,by decide⟩) 136 (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) (⟨142668789,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9743_valid endpointValue9744_valid endpointPass9743_10
theorem atomReplay9743 : Numerics.SpanFeatureBounds (atomOwner ⟨9743,by decide⟩) (atomSpan ⟨9743,by decide⟩) (atomLeft ⟨9743,by decide⟩) (atomRight ⟨9743,by decide⟩) := by
  have hs : atomSpan ⟨9743,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9743,by decide⟩ = (⟨30816235567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9743,by decide⟩ = (⟨142668789,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9743_0_0j0
  · exact n9743_0_0j1
  · exact n9743_0_0j2
  · exact n9743_0_0j3
  · exact n9743_0_0j4
  · exact n9743_0_0j5
  · exact n9743_0_0j6
  · exact n9743_0_0j7
  · exact n9743_0_0j8
  · exact n9743_0_0j9
  · exact n9743_0_0j10
private theorem n9744_0_0j0 : SpanFeatureComponent (atomOwner ⟨9744,by decide⟩) 136 (⟨142668789,209715200,by decide,by decide⟩ : ℚ) (⟨481514203,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9744_0_0v (by simp) n9744_0_0t0
private theorem n9744_0_0j1 : SpanFeatureComponent (atomOwner ⟨9744,by decide⟩) 136 (⟨142668789,209715200,by decide,by decide⟩ : ℚ) (⟨481514203,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9744_0_0v (by simp) n9744_0_0t1
private theorem n9744_0_0j2 : SpanFeatureComponent (atomOwner ⟨9744,by decide⟩) 136 (⟨142668789,209715200,by decide,by decide⟩ : ℚ) (⟨481514203,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9744_0_0v (by simp) n9744_0_0t2
private theorem n9744_0_0j3 : SpanFeatureComponent (atomOwner ⟨9744,by decide⟩) 136 (⟨142668789,209715200,by decide,by decide⟩ : ℚ) (⟨481514203,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9744_0_0v (by simp) n9744_0_0t3
private theorem n9744_0_0j5 : SpanFeatureComponent (atomOwner ⟨9744,by decide⟩) 136 (⟨142668789,209715200,by decide,by decide⟩ : ℚ) (⟨481514203,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9744_0_0v (by simp) n9744_0_0t5
private theorem n9744_0_0j6 : SpanFeatureComponent (atomOwner ⟨9744,by decide⟩) 136 (⟨142668789,209715200,by decide,by decide⟩ : ℚ) (⟨481514203,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9744_0_0v (fun _ => activeSpan136) n9744_0_0t6
private theorem n9744_0_0j7 : SpanFeatureComponent (atomOwner ⟨9744,by decide⟩) 136 (⟨142668789,209715200,by decide,by decide⟩ : ℚ) (⟨481514203,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9744_0_0v (by simp) n9744_0_0t7
private theorem n9744_0_0j8 : SpanFeatureComponent (atomOwner ⟨9744,by decide⟩) 136 (⟨142668789,209715200,by decide,by decide⟩ : ℚ) (⟨481514203,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9744_0_0v (by simp) n9744_0_0t8
private theorem n9744_0_0j9 : SpanFeatureComponent (atomOwner ⟨9744,by decide⟩) 136 (⟨142668789,209715200,by decide,by decide⟩ : ℚ) (⟨481514203,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9744_0_0v (by simp) n9744_0_0t9
private theorem n9744_0_0j4 : SpanFeatureComponent (atomOwner ⟨9744,by decide⟩) 136 (⟨142668789,209715200,by decide,by decide⟩ : ℚ) (⟨481514203,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9744_valid endpointValue9745_valid endpointPass9744_4
private theorem n9744_0_0j10 : SpanFeatureComponent (atomOwner ⟨9744,by decide⟩) 136 (⟨142668789,209715200,by decide,by decide⟩ : ℚ) (⟨481514203,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9744_valid endpointValue9745_valid endpointPass9744_10
theorem atomReplay9744 : Numerics.SpanFeatureBounds (atomOwner ⟨9744,by decide⟩) (atomSpan ⟨9744,by decide⟩) (atomLeft ⟨9744,by decide⟩) (atomRight ⟨9744,by decide⟩) := by
  have hs : atomSpan ⟨9744,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9744,by decide⟩ = (⟨142668789,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9744,by decide⟩ = (⟨481514203,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9744_0_0j0
  · exact n9744_0_0j1
  · exact n9744_0_0j2
  · exact n9744_0_0j3
  · exact n9744_0_0j4
  · exact n9744_0_0j5
  · exact n9744_0_0j6
  · exact n9744_0_0j7
  · exact n9744_0_0j8
  · exact n9744_0_0j9
  · exact n9744_0_0j10
private theorem n9745_0_0j0 : SpanFeatureComponent (atomOwner ⟨9745,by decide⟩) 136 (⟨481514203,707788800,by decide,by decide⟩ : ℚ) (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9745_0_0v (by simp) n9745_0_0t0
private theorem n9745_0_0j1 : SpanFeatureComponent (atomOwner ⟨9745,by decide⟩) 136 (⟨481514203,707788800,by decide,by decide⟩ : ℚ) (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9745_0_0v (by simp) n9745_0_0t1
private theorem n9745_0_0j2 : SpanFeatureComponent (atomOwner ⟨9745,by decide⟩) 136 (⟨481514203,707788800,by decide,by decide⟩ : ℚ) (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9745_0_0v (by simp) n9745_0_0t2
private theorem n9745_0_0j3 : SpanFeatureComponent (atomOwner ⟨9745,by decide⟩) 136 (⟨481514203,707788800,by decide,by decide⟩ : ℚ) (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9745_0_0v (by simp) n9745_0_0t3
private theorem n9745_0_0j5 : SpanFeatureComponent (atomOwner ⟨9745,by decide⟩) 136 (⟨481514203,707788800,by decide,by decide⟩ : ℚ) (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9745_0_0v (by simp) n9745_0_0t5
private theorem n9745_0_0j6 : SpanFeatureComponent (atomOwner ⟨9745,by decide⟩) 136 (⟨481514203,707788800,by decide,by decide⟩ : ℚ) (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9745_0_0v (fun _ => activeSpan136) n9745_0_0t6
private theorem n9745_0_0j7 : SpanFeatureComponent (atomOwner ⟨9745,by decide⟩) 136 (⟨481514203,707788800,by decide,by decide⟩ : ℚ) (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9745_0_0v (by simp) n9745_0_0t7
private theorem n9745_0_0j8 : SpanFeatureComponent (atomOwner ⟨9745,by decide⟩) 136 (⟨481514203,707788800,by decide,by decide⟩ : ℚ) (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9745_0_0v (by simp) n9745_0_0t8
private theorem n9745_0_0j9 : SpanFeatureComponent (atomOwner ⟨9745,by decide⟩) 136 (⟨481514203,707788800,by decide,by decide⟩ : ℚ) (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9745_0_0v (by simp) n9745_0_0t9
private theorem n9745_0_0j4 : SpanFeatureComponent (atomOwner ⟨9745,by decide⟩) 136 (⟨481514203,707788800,by decide,by decide⟩ : ℚ) (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9745_valid endpointValue9746_valid endpointPass9745_4
private theorem n9745_0_0j10 : SpanFeatureComponent (atomOwner ⟨9745,by decide⟩) 136 (⟨481514203,707788800,by decide,by decide⟩ : ℚ) (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9745_valid endpointValue9746_valid endpointPass9745_10
theorem atomReplay9745 : Numerics.SpanFeatureBounds (atomOwner ⟨9745,by decide⟩) (atomSpan ⟨9745,by decide⟩) (atomLeft ⟨9745,by decide⟩) (atomRight ⟨9745,by decide⟩) := by
  have hs : atomSpan ⟨9745,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9745,by decide⟩ = (⟨481514203,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9745,by decide⟩ = (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9745_0_0j0
  · exact n9745_0_0j1
  · exact n9745_0_0j2
  · exact n9745_0_0j3
  · exact n9745_0_0j4
  · exact n9745_0_0j5
  · exact n9745_0_0j6
  · exact n9745_0_0j7
  · exact n9745_0_0j8
  · exact n9745_0_0j9
  · exact n9745_0_0j10
private theorem n9746_0_0j0 : SpanFeatureComponent (atomOwner ⟨9746,by decide⟩) 136 (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9746_0_0v (by simp) n9746_0_0t0
private theorem n9746_0_0j1 : SpanFeatureComponent (atomOwner ⟨9746,by decide⟩) 136 (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9746_0_0v (by simp) n9746_0_0t1
private theorem n9746_0_0j2 : SpanFeatureComponent (atomOwner ⟨9746,by decide⟩) 136 (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9746_0_0v (by simp) n9746_0_0t2
private theorem n9746_0_0j3 : SpanFeatureComponent (atomOwner ⟨9746,by decide⟩) 136 (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9746_0_0v (by simp) n9746_0_0t3
private theorem n9746_0_0j5 : SpanFeatureComponent (atomOwner ⟨9746,by decide⟩) 136 (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9746_0_0v (by simp) n9746_0_0t5
private theorem n9746_0_0j6 : SpanFeatureComponent (atomOwner ⟨9746,by decide⟩) 136 (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9746_0_0v (fun _ => activeSpan136) n9746_0_0t6
private theorem n9746_0_0j7 : SpanFeatureComponent (atomOwner ⟨9746,by decide⟩) 136 (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9746_0_0v (by simp) n9746_0_0t7
private theorem n9746_0_0j8 : SpanFeatureComponent (atomOwner ⟨9746,by decide⟩) 136 (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9746_0_0v (by simp) n9746_0_0t8
private theorem n9746_0_0j9 : SpanFeatureComponent (atomOwner ⟨9746,by decide⟩) 136 (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9746_0_0v (by simp) n9746_0_0t9
private theorem n9746_0_0j4 : SpanFeatureComponent (atomOwner ⟨9746,by decide⟩) 136 (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9746_valid endpointValue9747_valid endpointPass9746_4
private theorem n9746_0_0j10 : SpanFeatureComponent (atomOwner ⟨9746,by decide⟩) 136 (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9746_valid endpointValue9747_valid endpointPass9746_10
theorem atomReplay9746 : Numerics.SpanFeatureBounds (atomOwner ⟨9746,by decide⟩) (atomSpan ⟨9746,by decide⟩) (atomLeft ⟨9746,by decide⟩) (atomRight ⟨9746,by decide⟩) := by
  have hs : atomSpan ⟨9746,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9746,by decide⟩ = (⟨1141375433,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9746,by decide⟩ = (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9746_0_0j0
  · exact n9746_0_0j1
  · exact n9746_0_0j2
  · exact n9746_0_0j3
  · exact n9746_0_0j4
  · exact n9746_0_0j5
  · exact n9746_0_0j6
  · exact n9746_0_0j7
  · exact n9746_0_0j8
  · exact n9746_0_0j9
  · exact n9746_0_0j10
private theorem n9747_0_0j0 : SpanFeatureComponent (atomOwner ⟨9747,by decide⟩) 136 (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9747_0_0v (by simp) n9747_0_0t0
private theorem n9747_0_0j1 : SpanFeatureComponent (atomOwner ⟨9747,by decide⟩) 136 (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9747_0_0v (by simp) n9747_0_0t1
private theorem n9747_0_0j2 : SpanFeatureComponent (atomOwner ⟨9747,by decide⟩) 136 (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9747_0_0v (by simp) n9747_0_0t2
private theorem n9747_0_0j3 : SpanFeatureComponent (atomOwner ⟨9747,by decide⟩) 136 (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9747_0_0v (by simp) n9747_0_0t3
private theorem n9747_0_0j5 : SpanFeatureComponent (atomOwner ⟨9747,by decide⟩) 136 (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9747_0_0v (by simp) n9747_0_0t5
private theorem n9747_0_0j6 : SpanFeatureComponent (atomOwner ⟨9747,by decide⟩) 136 (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9747_0_0v (fun _ => activeSpan136) n9747_0_0t6
private theorem n9747_0_0j7 : SpanFeatureComponent (atomOwner ⟨9747,by decide⟩) 136 (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9747_0_0v (by simp) n9747_0_0t7
private theorem n9747_0_0j8 : SpanFeatureComponent (atomOwner ⟨9747,by decide⟩) 136 (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9747_0_0v (by simp) n9747_0_0t8
private theorem n9747_0_0j9 : SpanFeatureComponent (atomOwner ⟨9747,by decide⟩) 136 (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9747_0_0v (by simp) n9747_0_0t9
private theorem n9747_0_0j4 : SpanFeatureComponent (atomOwner ⟨9747,by decide⟩) 136 (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9747_valid endpointValue9748_valid endpointPass9747_4
private theorem n9747_0_0j10 : SpanFeatureComponent (atomOwner ⟨9747,by decide⟩) 136 (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9747_valid endpointValue9748_valid endpointPass9747_10
theorem atomReplay9747 : Numerics.SpanFeatureBounds (atomOwner ⟨9747,by decide⟩) (atomSpan ⟨9747,by decide⟩) (atomLeft ⟨9747,by decide⟩) (atomRight ⟨9747,by decide⟩) := by
  have hs : atomSpan ⟨9747,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9747,by decide⟩ = (⟨3852170749,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9747,by decide⟩ = (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9747_0_0j0
  · exact n9747_0_0j1
  · exact n9747_0_0j2
  · exact n9747_0_0j3
  · exact n9747_0_0j4
  · exact n9747_0_0j5
  · exact n9747_0_0j6
  · exact n9747_0_0j7
  · exact n9747_0_0j8
  · exact n9747_0_0j9
  · exact n9747_0_0j10
private theorem n9748_0_0j0 : SpanFeatureComponent (atomOwner ⟨9748,by decide⟩) 136 (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) (⟨2229299,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9748_0_0v (by simp) n9748_0_0t0
private theorem n9748_0_0j1 : SpanFeatureComponent (atomOwner ⟨9748,by decide⟩) 136 (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) (⟨2229299,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9748_0_0v (by simp) n9748_0_0t1
private theorem n9748_0_0j2 : SpanFeatureComponent (atomOwner ⟨9748,by decide⟩) 136 (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) (⟨2229299,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9748_0_0v (by simp) n9748_0_0t2
private theorem n9748_0_0j3 : SpanFeatureComponent (atomOwner ⟨9748,by decide⟩) 136 (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) (⟨2229299,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9748_0_0v (by simp) n9748_0_0t3
private theorem n9748_0_0j5 : SpanFeatureComponent (atomOwner ⟨9748,by decide⟩) 136 (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) (⟨2229299,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9748_0_0v (by simp) n9748_0_0t5
private theorem n9748_0_0j6 : SpanFeatureComponent (atomOwner ⟨9748,by decide⟩) 136 (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) (⟨2229299,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9748_0_0v (fun _ => activeSpan136) n9748_0_0t6
private theorem n9748_0_0j7 : SpanFeatureComponent (atomOwner ⟨9748,by decide⟩) 136 (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) (⟨2229299,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9748_0_0v (by simp) n9748_0_0t7
private theorem n9748_0_0j8 : SpanFeatureComponent (atomOwner ⟨9748,by decide⟩) 136 (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) (⟨2229299,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9748_0_0v (by simp) n9748_0_0t8
private theorem n9748_0_0j9 : SpanFeatureComponent (atomOwner ⟨9748,by decide⟩) 136 (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) (⟨2229299,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9748_0_0v (by simp) n9748_0_0t9
private theorem n9748_0_0j4 : SpanFeatureComponent (atomOwner ⟨9748,by decide⟩) 136 (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) (⟨2229299,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9748_valid endpointValue9749_valid endpointPass9748_4
private theorem n9748_0_0j10 : SpanFeatureComponent (atomOwner ⟨9748,by decide⟩) 136 (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) (⟨2229299,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9748_valid endpointValue9749_valid endpointPass9748_10
theorem atomReplay9748 : Numerics.SpanFeatureBounds (atomOwner ⟨9748,by decide⟩) (atomSpan ⟨9748,by decide⟩) (atomLeft ⟨9748,by decide⟩) (atomRight ⟨9748,by decide⟩) := by
  have hs : atomSpan ⟨9748,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9748,by decide⟩ = (⟨30817596889,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9748,by decide⟩ = (⟨2229299,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9748_0_0j0
  · exact n9748_0_0j1
  · exact n9748_0_0j2
  · exact n9748_0_0j3
  · exact n9748_0_0j4
  · exact n9748_0_0j5
  · exact n9748_0_0j6
  · exact n9748_0_0j7
  · exact n9748_0_0j8
  · exact n9748_0_0j9
  · exact n9748_0_0j10
private theorem n9749_0_0j0 : SpanFeatureComponent (atomOwner ⟨9749,by decide⟩) 136 (⟨2229299,3276800,by decide,by decide⟩ : ℚ) (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9749_0_0v (by simp) n9749_0_0t0
private theorem n9749_0_0j1 : SpanFeatureComponent (atomOwner ⟨9749,by decide⟩) 136 (⟨2229299,3276800,by decide,by decide⟩ : ℚ) (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9749_0_0v (by simp) n9749_0_0t1
private theorem n9749_0_0j2 : SpanFeatureComponent (atomOwner ⟨9749,by decide⟩) 136 (⟨2229299,3276800,by decide,by decide⟩ : ℚ) (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9749_0_0v (by simp) n9749_0_0t2
private theorem n9749_0_0j3 : SpanFeatureComponent (atomOwner ⟨9749,by decide⟩) 136 (⟨2229299,3276800,by decide,by decide⟩ : ℚ) (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9749_0_0v (by simp) n9749_0_0t3
private theorem n9749_0_0j5 : SpanFeatureComponent (atomOwner ⟨9749,by decide⟩) 136 (⟨2229299,3276800,by decide,by decide⟩ : ℚ) (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9749_0_0v (by simp) n9749_0_0t5
private theorem n9749_0_0j6 : SpanFeatureComponent (atomOwner ⟨9749,by decide⟩) 136 (⟨2229299,3276800,by decide,by decide⟩ : ℚ) (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9749_0_0v (fun _ => activeSpan136) n9749_0_0t6
private theorem n9749_0_0j7 : SpanFeatureComponent (atomOwner ⟨9749,by decide⟩) 136 (⟨2229299,3276800,by decide,by decide⟩ : ℚ) (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9749_0_0v (by simp) n9749_0_0t7
private theorem n9749_0_0j8 : SpanFeatureComponent (atomOwner ⟨9749,by decide⟩) 136 (⟨2229299,3276800,by decide,by decide⟩ : ℚ) (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9749_0_0v (by simp) n9749_0_0t8
private theorem n9749_0_0j9 : SpanFeatureComponent (atomOwner ⟨9749,by decide⟩) 136 (⟨2229299,3276800,by decide,by decide⟩ : ℚ) (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9749_0_0v (by simp) n9749_0_0t9
private theorem n9749_0_0j4 : SpanFeatureComponent (atomOwner ⟨9749,by decide⟩) 136 (⟨2229299,3276800,by decide,by decide⟩ : ℚ) (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9749_valid endpointValue9750_valid endpointPass9749_4
private theorem n9749_0_0j10 : SpanFeatureComponent (atomOwner ⟨9749,by decide⟩) 136 (⟨2229299,3276800,by decide,by decide⟩ : ℚ) (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9749_valid endpointValue9750_valid endpointPass9749_10
theorem atomReplay9749 : Numerics.SpanFeatureBounds (atomOwner ⟨9749,by decide⟩) (atomSpan ⟨9749,by decide⟩) (atomLeft ⟨9749,by decide⟩) (atomRight ⟨9749,by decide⟩) := by
  have hs : atomSpan ⟨9749,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9749,by decide⟩ = (⟨2229299,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9749,by decide⟩ = (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9749_0_0j0
  · exact n9749_0_0j1
  · exact n9749_0_0j2
  · exact n9749_0_0j3
  · exact n9749_0_0j4
  · exact n9749_0_0j5
  · exact n9749_0_0j6
  · exact n9749_0_0j7
  · exact n9749_0_0j8
  · exact n9749_0_0j9
  · exact n9749_0_0j10
private theorem n9750_0_0j0 : SpanFeatureComponent (atomOwner ⟨9750,by decide⟩) 136 (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9750_0_0v (by simp) n9750_0_0t0
private theorem n9750_0_0j1 : SpanFeatureComponent (atomOwner ⟨9750,by decide⟩) 136 (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9750_0_0v (by simp) n9750_0_0t1
private theorem n9750_0_0j2 : SpanFeatureComponent (atomOwner ⟨9750,by decide⟩) 136 (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9750_0_0v (by simp) n9750_0_0t2
private theorem n9750_0_0j3 : SpanFeatureComponent (atomOwner ⟨9750,by decide⟩) 136 (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9750_0_0v (by simp) n9750_0_0t3
private theorem n9750_0_0j5 : SpanFeatureComponent (atomOwner ⟨9750,by decide⟩) 136 (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9750_0_0v (by simp) n9750_0_0t5
private theorem n9750_0_0j6 : SpanFeatureComponent (atomOwner ⟨9750,by decide⟩) 136 (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9750_0_0v (fun _ => activeSpan136) n9750_0_0t6
private theorem n9750_0_0j7 : SpanFeatureComponent (atomOwner ⟨9750,by decide⟩) 136 (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9750_0_0v (by simp) n9750_0_0t7
private theorem n9750_0_0j8 : SpanFeatureComponent (atomOwner ⟨9750,by decide⟩) 136 (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9750_0_0v (by simp) n9750_0_0t8
private theorem n9750_0_0j9 : SpanFeatureComponent (atomOwner ⟨9750,by decide⟩) 136 (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9750_0_0v (by simp) n9750_0_0t9
private theorem n9750_0_0j4 : SpanFeatureComponent (atomOwner ⟨9750,by decide⟩) 136 (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9750_valid endpointValue9751_valid endpointPass9750_4
private theorem n9750_0_0j10 : SpanFeatureComponent (atomOwner ⟨9750,by decide⟩) 136 (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9750_valid endpointValue9751_valid endpointPass9750_10
theorem atomReplay9750 : Numerics.SpanFeatureBounds (atomOwner ⟨9750,by decide⟩) (atomSpan ⟨9750,by decide⟩) (atomLeft ⟨9750,by decide⟩) (atomRight ⟨9750,by decide⟩) := by
  have hs : atomSpan ⟨9750,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9750,by decide⟩ = (⟨30818063447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9750,by decide⟩ = (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9750_0_0j0
  · exact n9750_0_0j1
  · exact n9750_0_0j2
  · exact n9750_0_0j3
  · exact n9750_0_0j4
  · exact n9750_0_0j5
  · exact n9750_0_0j6
  · exact n9750_0_0j7
  · exact n9750_0_0j8
  · exact n9750_0_0j9
  · exact n9750_0_0j10
private theorem n9751_0_0j0 : SpanFeatureComponent (atomOwner ⟨9751,by decide⟩) 136 (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9751_0_0v (by simp) n9751_0_0t0
private theorem n9751_0_0j1 : SpanFeatureComponent (atomOwner ⟨9751,by decide⟩) 136 (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9751_0_0v (by simp) n9751_0_0t1
private theorem n9751_0_0j2 : SpanFeatureComponent (atomOwner ⟨9751,by decide⟩) 136 (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9751_0_0v (by simp) n9751_0_0t2
private theorem n9751_0_0j3 : SpanFeatureComponent (atomOwner ⟨9751,by decide⟩) 136 (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9751_0_0v (by simp) n9751_0_0t3
private theorem n9751_0_0j5 : SpanFeatureComponent (atomOwner ⟨9751,by decide⟩) 136 (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9751_0_0v (by simp) n9751_0_0t5
private theorem n9751_0_0j6 : SpanFeatureComponent (atomOwner ⟨9751,by decide⟩) 136 (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9751_0_0v (fun _ => activeSpan136) n9751_0_0t6
private theorem n9751_0_0j7 : SpanFeatureComponent (atomOwner ⟨9751,by decide⟩) 136 (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9751_0_0v (by simp) n9751_0_0t7
private theorem n9751_0_0j8 : SpanFeatureComponent (atomOwner ⟨9751,by decide⟩) 136 (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9751_0_0v (by simp) n9751_0_0t8
private theorem n9751_0_0j9 : SpanFeatureComponent (atomOwner ⟨9751,by decide⟩) 136 (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9751_0_0v (by simp) n9751_0_0t9
private theorem n9751_0_0j4 : SpanFeatureComponent (atomOwner ⟨9751,by decide⟩) 136 (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9751_valid endpointValue9752_valid endpointPass9751_4
private theorem n9751_0_0j10 : SpanFeatureComponent (atomOwner ⟨9751,by decide⟩) 136 (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9751_valid endpointValue9752_valid endpointPass9751_10
theorem atomReplay9751 : Numerics.SpanFeatureBounds (atomOwner ⟨9751,by decide⟩) (atomSpan ⟨9751,by decide⟩) (atomLeft ⟨9751,by decide⟩) (atomRight ⟨9751,by decide⟩) := by
  have hs : atomSpan ⟨9751,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9751,by decide⟩ = (⟨3852287387,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9751,by decide⟩ = (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9751_0_0j0
  · exact n9751_0_0j1
  · exact n9751_0_0j2
  · exact n9751_0_0j3
  · exact n9751_0_0j4
  · exact n9751_0_0j5
  · exact n9751_0_0j6
  · exact n9751_0_0j7
  · exact n9751_0_0j8
  · exact n9751_0_0j9
  · exact n9751_0_0j10
private theorem n9752_0_0j0 : SpanFeatureComponent (atomOwner ⟨9752,by decide⟩) 136 (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) (⟨481543361,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9752_0_0v (by simp) n9752_0_0t0
private theorem n9752_0_0j1 : SpanFeatureComponent (atomOwner ⟨9752,by decide⟩) 136 (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) (⟨481543361,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9752_0_0v (by simp) n9752_0_0t1
private theorem n9752_0_0j2 : SpanFeatureComponent (atomOwner ⟨9752,by decide⟩) 136 (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) (⟨481543361,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9752_0_0v (by simp) n9752_0_0t2
private theorem n9752_0_0j3 : SpanFeatureComponent (atomOwner ⟨9752,by decide⟩) 136 (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) (⟨481543361,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9752_0_0v (by simp) n9752_0_0t3
private theorem n9752_0_0j5 : SpanFeatureComponent (atomOwner ⟨9752,by decide⟩) 136 (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) (⟨481543361,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9752_0_0v (by simp) n9752_0_0t5
private theorem n9752_0_0j6 : SpanFeatureComponent (atomOwner ⟨9752,by decide⟩) 136 (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) (⟨481543361,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9752_0_0v (fun _ => activeSpan136) n9752_0_0t6
private theorem n9752_0_0j7 : SpanFeatureComponent (atomOwner ⟨9752,by decide⟩) 136 (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) (⟨481543361,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9752_0_0v (by simp) n9752_0_0t7
private theorem n9752_0_0j8 : SpanFeatureComponent (atomOwner ⟨9752,by decide⟩) 136 (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) (⟨481543361,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9752_0_0v (by simp) n9752_0_0t8
private theorem n9752_0_0j9 : SpanFeatureComponent (atomOwner ⟨9752,by decide⟩) 136 (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) (⟨481543361,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9752_0_0v (by simp) n9752_0_0t9
private theorem n9752_0_0j4 : SpanFeatureComponent (atomOwner ⟨9752,by decide⟩) 136 (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) (⟨481543361,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9752_valid endpointValue9753_valid endpointPass9752_4
private theorem n9752_0_0j10 : SpanFeatureComponent (atomOwner ⟨9752,by decide⟩) 136 (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) (⟨481543361,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9752_valid endpointValue9753_valid endpointPass9752_10
theorem atomReplay9752 : Numerics.SpanFeatureBounds (atomOwner ⟨9752,by decide⟩) (atomSpan ⟨9752,by decide⟩) (atomLeft ⟨9752,by decide⟩) (atomRight ⟨9752,by decide⟩) := by
  have hs : atomSpan ⟨9752,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9752,by decide⟩ = (⟨1141427271,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9752,by decide⟩ = (⟨481543361,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9752_0_0j0
  · exact n9752_0_0j1
  · exact n9752_0_0j2
  · exact n9752_0_0j3
  · exact n9752_0_0j4
  · exact n9752_0_0j5
  · exact n9752_0_0j6
  · exact n9752_0_0j7
  · exact n9752_0_0j8
  · exact n9752_0_0j9
  · exact n9752_0_0j10
private theorem n9753_0_0j0 : SpanFeatureComponent (atomOwner ⟨9753,by decide⟩) 136 (⟨481543361,707788800,by decide,by decide⟩ : ℚ) (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9753_0_0v (by simp) n9753_0_0t0
private theorem n9753_0_0j1 : SpanFeatureComponent (atomOwner ⟨9753,by decide⟩) 136 (⟨481543361,707788800,by decide,by decide⟩ : ℚ) (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9753_0_0v (by simp) n9753_0_0t1
private theorem n9753_0_0j2 : SpanFeatureComponent (atomOwner ⟨9753,by decide⟩) 136 (⟨481543361,707788800,by decide,by decide⟩ : ℚ) (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9753_0_0v (by simp) n9753_0_0t2
private theorem n9753_0_0j3 : SpanFeatureComponent (atomOwner ⟨9753,by decide⟩) 136 (⟨481543361,707788800,by decide,by decide⟩ : ℚ) (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9753_0_0v (by simp) n9753_0_0t3
private theorem n9753_0_0j5 : SpanFeatureComponent (atomOwner ⟨9753,by decide⟩) 136 (⟨481543361,707788800,by decide,by decide⟩ : ℚ) (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9753_0_0v (by simp) n9753_0_0t5
private theorem n9753_0_0j6 : SpanFeatureComponent (atomOwner ⟨9753,by decide⟩) 136 (⟨481543361,707788800,by decide,by decide⟩ : ℚ) (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9753_0_0v (fun _ => activeSpan136) n9753_0_0t6
private theorem n9753_0_0j7 : SpanFeatureComponent (atomOwner ⟨9753,by decide⟩) 136 (⟨481543361,707788800,by decide,by decide⟩ : ℚ) (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9753_0_0v (by simp) n9753_0_0t7
private theorem n9753_0_0j8 : SpanFeatureComponent (atomOwner ⟨9753,by decide⟩) 136 (⟨481543361,707788800,by decide,by decide⟩ : ℚ) (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9753_0_0v (by simp) n9753_0_0t8
private theorem n9753_0_0j9 : SpanFeatureComponent (atomOwner ⟨9753,by decide⟩) 136 (⟨481543361,707788800,by decide,by decide⟩ : ℚ) (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9753_0_0v (by simp) n9753_0_0t9
private theorem n9753_0_0j4 : SpanFeatureComponent (atomOwner ⟨9753,by decide⟩) 136 (⟨481543361,707788800,by decide,by decide⟩ : ℚ) (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9753_valid endpointValue9754_valid endpointPass9753_4
private theorem n9753_0_0j10 : SpanFeatureComponent (atomOwner ⟨9753,by decide⟩) 136 (⟨481543361,707788800,by decide,by decide⟩ : ℚ) (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9753_valid endpointValue9754_valid endpointPass9753_10
theorem atomReplay9753 : Numerics.SpanFeatureBounds (atomOwner ⟨9753,by decide⟩) (atomSpan ⟨9753,by decide⟩) (atomLeft ⟨9753,by decide⟩) (atomRight ⟨9753,by decide⟩) := by
  have hs : atomSpan ⟨9753,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9753,by decide⟩ = (⟨481543361,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9753,by decide⟩ = (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9753_0_0j0
  · exact n9753_0_0j1
  · exact n9753_0_0j2
  · exact n9753_0_0j3
  · exact n9753_0_0j4
  · exact n9753_0_0j5
  · exact n9753_0_0j6
  · exact n9753_0_0j7
  · exact n9753_0_0j8
  · exact n9753_0_0j9
  · exact n9753_0_0j10
private theorem n9754_0_0j0 : SpanFeatureComponent (atomOwner ⟨9754,by decide⟩) 136 (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) (⟨142681747,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9754_0_0v (by simp) n9754_0_0t0
private theorem n9754_0_0j1 : SpanFeatureComponent (atomOwner ⟨9754,by decide⟩) 136 (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) (⟨142681747,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9754_0_0v (by simp) n9754_0_0t1
private theorem n9754_0_0j2 : SpanFeatureComponent (atomOwner ⟨9754,by decide⟩) 136 (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) (⟨142681747,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9754_0_0v (by simp) n9754_0_0t2
private theorem n9754_0_0j3 : SpanFeatureComponent (atomOwner ⟨9754,by decide⟩) 136 (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) (⟨142681747,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9754_0_0v (by simp) n9754_0_0t3
private theorem n9754_0_0j5 : SpanFeatureComponent (atomOwner ⟨9754,by decide⟩) 136 (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) (⟨142681747,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9754_0_0v (by simp) n9754_0_0t5
private theorem n9754_0_0j6 : SpanFeatureComponent (atomOwner ⟨9754,by decide⟩) 136 (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) (⟨142681747,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9754_0_0v (fun _ => activeSpan136) n9754_0_0t6
private theorem n9754_0_0j7 : SpanFeatureComponent (atomOwner ⟨9754,by decide⟩) 136 (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) (⟨142681747,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9754_0_0v (by simp) n9754_0_0t7
private theorem n9754_0_0j8 : SpanFeatureComponent (atomOwner ⟨9754,by decide⟩) 136 (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) (⟨142681747,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9754_0_0v (by simp) n9754_0_0t8
private theorem n9754_0_0j9 : SpanFeatureComponent (atomOwner ⟨9754,by decide⟩) 136 (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) (⟨142681747,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9754_0_0v (by simp) n9754_0_0t9
private theorem n9754_0_0j4 : SpanFeatureComponent (atomOwner ⟨9754,by decide⟩) 136 (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) (⟨142681747,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9754_valid endpointValue9755_valid endpointPass9754_4
private theorem n9754_0_0j10 : SpanFeatureComponent (atomOwner ⟨9754,by decide⟩) 136 (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) (⟨142681747,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9754_valid endpointValue9755_valid endpointPass9754_10
theorem atomReplay9754 : Numerics.SpanFeatureBounds (atomOwner ⟨9754,by decide⟩) (atomSpan ⟨9754,by decide⟩) (atomLeft ⟨9754,by decide⟩) (atomRight ⟨9754,by decide⟩) := by
  have hs : atomSpan ⟨9754,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9754,by decide⟩ = (⟨30819015451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9754,by decide⟩ = (⟨142681747,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9754_0_0j0
  · exact n9754_0_0j1
  · exact n9754_0_0j2
  · exact n9754_0_0j3
  · exact n9754_0_0j4
  · exact n9754_0_0j5
  · exact n9754_0_0j6
  · exact n9754_0_0j7
  · exact n9754_0_0j8
  · exact n9754_0_0j9
  · exact n9754_0_0j10
private theorem n9755_0_0j0 : SpanFeatureComponent (atomOwner ⟨9755,by decide⟩) 136 (⟨142681747,209715200,by decide,by decide⟩ : ℚ) (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9755_0_0v (by simp) n9755_0_0t0
private theorem n9755_0_0j1 : SpanFeatureComponent (atomOwner ⟨9755,by decide⟩) 136 (⟨142681747,209715200,by decide,by decide⟩ : ℚ) (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9755_0_0v (by simp) n9755_0_0t1
private theorem n9755_0_0j2 : SpanFeatureComponent (atomOwner ⟨9755,by decide⟩) 136 (⟨142681747,209715200,by decide,by decide⟩ : ℚ) (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9755_0_0v (by simp) n9755_0_0t2
private theorem n9755_0_0j3 : SpanFeatureComponent (atomOwner ⟨9755,by decide⟩) 136 (⟨142681747,209715200,by decide,by decide⟩ : ℚ) (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9755_0_0v (by simp) n9755_0_0t3
private theorem n9755_0_0j5 : SpanFeatureComponent (atomOwner ⟨9755,by decide⟩) 136 (⟨142681747,209715200,by decide,by decide⟩ : ℚ) (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9755_0_0v (by simp) n9755_0_0t5
private theorem n9755_0_0j6 : SpanFeatureComponent (atomOwner ⟨9755,by decide⟩) 136 (⟨142681747,209715200,by decide,by decide⟩ : ℚ) (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9755_0_0v (fun _ => activeSpan136) n9755_0_0t6
private theorem n9755_0_0j7 : SpanFeatureComponent (atomOwner ⟨9755,by decide⟩) 136 (⟨142681747,209715200,by decide,by decide⟩ : ℚ) (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9755_0_0v (by simp) n9755_0_0t7
private theorem n9755_0_0j8 : SpanFeatureComponent (atomOwner ⟨9755,by decide⟩) 136 (⟨142681747,209715200,by decide,by decide⟩ : ℚ) (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9755_0_0v (by simp) n9755_0_0t8
private theorem n9755_0_0j9 : SpanFeatureComponent (atomOwner ⟨9755,by decide⟩) 136 (⟨142681747,209715200,by decide,by decide⟩ : ℚ) (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9755_0_0v (by simp) n9755_0_0t9
private theorem n9755_0_0j4 : SpanFeatureComponent (atomOwner ⟨9755,by decide⟩) 136 (⟨142681747,209715200,by decide,by decide⟩ : ℚ) (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9755_valid endpointValue9756_valid endpointPass9755_4
private theorem n9755_0_0j10 : SpanFeatureComponent (atomOwner ⟨9755,by decide⟩) 136 (⟨142681747,209715200,by decide,by decide⟩ : ℚ) (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9755_valid endpointValue9756_valid endpointPass9755_10
theorem atomReplay9755 : Numerics.SpanFeatureBounds (atomOwner ⟨9755,by decide⟩) (atomSpan ⟨9755,by decide⟩) (atomLeft ⟨9755,by decide⟩) (atomRight ⟨9755,by decide⟩) := by
  have hs : atomSpan ⟨9755,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9755,by decide⟩ = (⟨142681747,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9755,by decide⟩ = (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9755_0_0j0
  · exact n9755_0_0j1
  · exact n9755_0_0j2
  · exact n9755_0_0j3
  · exact n9755_0_0j4
  · exact n9755_0_0j5
  · exact n9755_0_0j6
  · exact n9755_0_0j7
  · exact n9755_0_0j8
  · exact n9755_0_0j9
  · exact n9755_0_0j10
private theorem n9756_0_0j0 : SpanFeatureComponent (atomOwner ⟨9756,by decide⟩) 136 (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) (⟨1837,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9756_0_0v (by simp) n9756_0_0t0
private theorem n9756_0_0j1 : SpanFeatureComponent (atomOwner ⟨9756,by decide⟩) 136 (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) (⟨1837,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9756_0_0v (by simp) n9756_0_0t1
private theorem n9756_0_0j2 : SpanFeatureComponent (atomOwner ⟨9756,by decide⟩) 136 (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) (⟨1837,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9756_0_0v (by simp) n9756_0_0t2
private theorem n9756_0_0j3 : SpanFeatureComponent (atomOwner ⟨9756,by decide⟩) 136 (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) (⟨1837,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9756_0_0v (by simp) n9756_0_0t3
private theorem n9756_0_0j5 : SpanFeatureComponent (atomOwner ⟨9756,by decide⟩) 136 (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) (⟨1837,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9756_0_0v (by simp) n9756_0_0t5
private theorem n9756_0_0j6 : SpanFeatureComponent (atomOwner ⟨9756,by decide⟩) 136 (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) (⟨1837,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9756_0_0v (fun _ => activeSpan136) n9756_0_0t6
private theorem n9756_0_0j7 : SpanFeatureComponent (atomOwner ⟨9756,by decide⟩) 136 (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) (⟨1837,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9756_0_0v (by simp) n9756_0_0t7
private theorem n9756_0_0j8 : SpanFeatureComponent (atomOwner ⟨9756,by decide⟩) 136 (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) (⟨1837,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9756_0_0v (by simp) n9756_0_0t8
private theorem n9756_0_0j9 : SpanFeatureComponent (atomOwner ⟨9756,by decide⟩) 136 (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) (⟨1837,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9756_0_0v (by simp) n9756_0_0t9
private theorem n9756_0_0j4 : SpanFeatureComponent (atomOwner ⟨9756,by decide⟩) 136 (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) (⟨1837,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9756_valid endpointValue9757_valid endpointPass9756_4
private theorem n9756_0_0j10 : SpanFeatureComponent (atomOwner ⟨9756,by decide⟩) 136 (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) (⟨1837,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9756_valid endpointValue9757_valid endpointPass9756_10
theorem atomReplay9756 : Numerics.SpanFeatureBounds (atomOwner ⟨9756,by decide⟩) (atomSpan ⟨9756,by decide⟩) (atomLeft ⟨9756,by decide⟩) (atomRight ⟨9756,by decide⟩) := by
  have hs : atomSpan ⟨9756,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9756,by decide⟩ = (⟨30819500801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9756,by decide⟩ = (⟨1837,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9756_0_0j0
  · exact n9756_0_0j1
  · exact n9756_0_0j2
  · exact n9756_0_0j3
  · exact n9756_0_0j4
  · exact n9756_0_0j5
  · exact n9756_0_0j6
  · exact n9756_0_0j7
  · exact n9756_0_0j8
  · exact n9756_0_0j9
  · exact n9756_0_0j10
private theorem n9757_0_0j0 : SpanFeatureComponent (atomOwner ⟨9757,by decide⟩) 136 (⟨1837,2700,by decide,by decide⟩ : ℚ) (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9757_0_0v (by simp) n9757_0_0t0
private theorem n9757_0_0j1 : SpanFeatureComponent (atomOwner ⟨9757,by decide⟩) 136 (⟨1837,2700,by decide,by decide⟩ : ℚ) (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9757_0_0v (by simp) n9757_0_0t1
private theorem n9757_0_0j2 : SpanFeatureComponent (atomOwner ⟨9757,by decide⟩) 136 (⟨1837,2700,by decide,by decide⟩ : ℚ) (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9757_0_0v (by simp) n9757_0_0t2
private theorem n9757_0_0j3 : SpanFeatureComponent (atomOwner ⟨9757,by decide⟩) 136 (⟨1837,2700,by decide,by decide⟩ : ℚ) (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9757_0_0v (by simp) n9757_0_0t3
private theorem n9757_0_0j5 : SpanFeatureComponent (atomOwner ⟨9757,by decide⟩) 136 (⟨1837,2700,by decide,by decide⟩ : ℚ) (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9757_0_0v (by simp) n9757_0_0t5
private theorem n9757_0_0j6 : SpanFeatureComponent (atomOwner ⟨9757,by decide⟩) 136 (⟨1837,2700,by decide,by decide⟩ : ℚ) (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9757_0_0v (fun _ => activeSpan136) n9757_0_0t6
private theorem n9757_0_0j7 : SpanFeatureComponent (atomOwner ⟨9757,by decide⟩) 136 (⟨1837,2700,by decide,by decide⟩ : ℚ) (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9757_0_0v (by simp) n9757_0_0t7
private theorem n9757_0_0j8 : SpanFeatureComponent (atomOwner ⟨9757,by decide⟩) 136 (⟨1837,2700,by decide,by decide⟩ : ℚ) (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9757_0_0v (by simp) n9757_0_0t8
private theorem n9757_0_0j9 : SpanFeatureComponent (atomOwner ⟨9757,by decide⟩) 136 (⟨1837,2700,by decide,by decide⟩ : ℚ) (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9757_0_0v (by simp) n9757_0_0t9
private theorem n9757_0_0j4 : SpanFeatureComponent (atomOwner ⟨9757,by decide⟩) 136 (⟨1837,2700,by decide,by decide⟩ : ℚ) (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9757_valid endpointValue9758_valid endpointPass9757_4
private theorem n9757_0_0j10 : SpanFeatureComponent (atomOwner ⟨9757,by decide⟩) 136 (⟨1837,2700,by decide,by decide⟩ : ℚ) (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9757_valid endpointValue9758_valid endpointPass9757_10
theorem atomReplay9757 : Numerics.SpanFeatureBounds (atomOwner ⟨9757,by decide⟩) (atomSpan ⟨9757,by decide⟩) (atomLeft ⟨9757,by decide⟩) (atomRight ⟨9757,by decide⟩) := by
  have hs : atomSpan ⟨9757,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9757,by decide⟩ = (⟨1837,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9757,by decide⟩ = (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9757_0_0j0
  · exact n9757_0_0j1
  · exact n9757_0_0j2
  · exact n9757_0_0j3
  · exact n9757_0_0j4
  · exact n9757_0_0j5
  · exact n9757_0_0j6
  · exact n9757_0_0j7
  · exact n9757_0_0j8
  · exact n9757_0_0j9
  · exact n9757_0_0j10
private theorem n9758_0_0j0 : SpanFeatureComponent (atomOwner ⟨9758,by decide⟩) 136 (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9758_0_0v (by simp) n9758_0_0t0
private theorem n9758_0_0j1 : SpanFeatureComponent (atomOwner ⟨9758,by decide⟩) 136 (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9758_0_0v (by simp) n9758_0_0t1
private theorem n9758_0_0j2 : SpanFeatureComponent (atomOwner ⟨9758,by decide⟩) 136 (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9758_0_0v (by simp) n9758_0_0t2
private theorem n9758_0_0j3 : SpanFeatureComponent (atomOwner ⟨9758,by decide⟩) 136 (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9758_0_0v (by simp) n9758_0_0t3
private theorem n9758_0_0j5 : SpanFeatureComponent (atomOwner ⟨9758,by decide⟩) 136 (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9758_0_0v (by simp) n9758_0_0t5
private theorem n9758_0_0j6 : SpanFeatureComponent (atomOwner ⟨9758,by decide⟩) 136 (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9758_0_0v (fun _ => activeSpan136) n9758_0_0t6
private theorem n9758_0_0j7 : SpanFeatureComponent (atomOwner ⟨9758,by decide⟩) 136 (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9758_0_0v (by simp) n9758_0_0t7
private theorem n9758_0_0j8 : SpanFeatureComponent (atomOwner ⟨9758,by decide⟩) 136 (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9758_0_0v (by simp) n9758_0_0t8
private theorem n9758_0_0j9 : SpanFeatureComponent (atomOwner ⟨9758,by decide⟩) 136 (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9758_0_0v (by simp) n9758_0_0t9
private theorem n9758_0_0j4 : SpanFeatureComponent (atomOwner ⟨9758,by decide⟩) 136 (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9758_valid endpointValue9759_valid endpointPass9758_4
private theorem n9758_0_0j10 : SpanFeatureComponent (atomOwner ⟨9758,by decide⟩) 136 (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9758_valid endpointValue9759_valid endpointPass9758_10
theorem atomReplay9758 : Numerics.SpanFeatureBounds (atomOwner ⟨9758,by decide⟩) (atomSpan ⟨9758,by decide⟩) (atomLeft ⟨9758,by decide⟩) (atomRight ⟨9758,by decide⟩) := by
  have hs : atomSpan ⟨9758,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9758,by decide⟩ = (⟨1141481197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9758,by decide⟩ = (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9758_0_0j0
  · exact n9758_0_0j1
  · exact n9758_0_0j2
  · exact n9758_0_0j3
  · exact n9758_0_0j4
  · exact n9758_0_0j5
  · exact n9758_0_0j6
  · exact n9758_0_0j7
  · exact n9758_0_0j8
  · exact n9758_0_0j9
  · exact n9758_0_0j10
private theorem n9759_0_0j0 : SpanFeatureComponent (atomOwner ⟨9759,by decide⟩) 136 (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9759_0_0v (by simp) n9759_0_0t0
private theorem n9759_0_0j1 : SpanFeatureComponent (atomOwner ⟨9759,by decide⟩) 136 (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9759_0_0v (by simp) n9759_0_0t1
private theorem n9759_0_0j2 : SpanFeatureComponent (atomOwner ⟨9759,by decide⟩) 136 (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9759_0_0v (by simp) n9759_0_0t2
private theorem n9759_0_0j3 : SpanFeatureComponent (atomOwner ⟨9759,by decide⟩) 136 (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9759_0_0v (by simp) n9759_0_0t3
private theorem n9759_0_0j5 : SpanFeatureComponent (atomOwner ⟨9759,by decide⟩) 136 (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9759_0_0v (by simp) n9759_0_0t5
private theorem n9759_0_0j6 : SpanFeatureComponent (atomOwner ⟨9759,by decide⟩) 136 (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9759_0_0v (fun _ => activeSpan136) n9759_0_0t6
private theorem n9759_0_0j7 : SpanFeatureComponent (atomOwner ⟨9759,by decide⟩) 136 (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9759_0_0v (by simp) n9759_0_0t7
private theorem n9759_0_0j8 : SpanFeatureComponent (atomOwner ⟨9759,by decide⟩) 136 (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9759_0_0v (by simp) n9759_0_0t8
private theorem n9759_0_0j9 : SpanFeatureComponent (atomOwner ⟨9759,by decide⟩) 136 (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9759_0_0v (by simp) n9759_0_0t9
private theorem n9759_0_0j4 : SpanFeatureComponent (atomOwner ⟨9759,by decide⟩) 136 (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9759_valid endpointValue9760_valid endpointPass9759_4
private theorem n9759_0_0j10 : SpanFeatureComponent (atomOwner ⟨9759,by decide⟩) 136 (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9759_valid endpointValue9760_valid endpointPass9759_10
theorem atomReplay9759 : Numerics.SpanFeatureBounds (atomOwner ⟨9759,by decide⟩) (atomSpan ⟨9759,by decide⟩) (atomLeft ⟨9759,by decide⟩) (atomRight ⟨9759,by decide⟩) := by
  have hs : atomSpan ⟨9759,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9759,by decide⟩ = (⟨3852530047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9759,by decide⟩ = (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9759_0_0j0
  · exact n9759_0_0j1
  · exact n9759_0_0j2
  · exact n9759_0_0j3
  · exact n9759_0_0j4
  · exact n9759_0_0j5
  · exact n9759_0_0j6
  · exact n9759_0_0j7
  · exact n9759_0_0j8
  · exact n9759_0_0j9
  · exact n9759_0_0j10

theorem replayPart304 : CoversIndices AtomReplayed 9728 9760 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9728 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9728
  · intro h
    exact atomReplay9729
  · intro h
    exact atomReplay9730
  · intro h
    exact atomReplay9731
  · intro h
    exact atomReplay9732
  · intro h
    exact atomReplay9733
  · intro h
    exact atomReplay9734
  · intro h
    exact atomReplay9735
  · intro h
    exact atomReplay9736
  · intro h
    exact atomReplay9737
  · intro h
    exact atomReplay9738
  · intro h
    exact atomReplay9739
  · intro h
    exact atomReplay9740
  · intro h
    exact atomReplay9741
  · intro h
    exact atomReplay9742
  · intro h
    exact atomReplay9743
  · intro h
    exact atomReplay9744
  · intro h
    exact atomReplay9745
  · intro h
    exact atomReplay9746
  · intro h
    exact atomReplay9747
  · intro h
    exact atomReplay9748
  · intro h
    exact atomReplay9749
  · intro h
    exact atomReplay9750
  · intro h
    exact atomReplay9751
  · intro h
    exact atomReplay9752
  · intro h
    exact atomReplay9753
  · intro h
    exact atomReplay9754
  · intro h
    exact atomReplay9755
  · intro h
    exact atomReplay9756
  · intro h
    exact atomReplay9757
  · intro h
    exact atomReplay9758
  · intro h
    exact atomReplay9759
end Frankl.CertificateFeature
