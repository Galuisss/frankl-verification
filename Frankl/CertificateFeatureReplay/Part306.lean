import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part306
import Frankl.CertificateFeatureReplay.Part304
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9792_0_0j0 : SpanFeatureComponent (atomOwner ⟨9792,by decide⟩) 136 (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) (⟨481711591,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9792_0_0v (by simp) n9792_0_0t0
private theorem n9792_0_0j1 : SpanFeatureComponent (atomOwner ⟨9792,by decide⟩) 136 (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) (⟨481711591,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9792_0_0v (by simp) n9792_0_0t1
private theorem n9792_0_0j2 : SpanFeatureComponent (atomOwner ⟨9792,by decide⟩) 136 (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) (⟨481711591,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9792_0_0v (by simp) n9792_0_0t2
private theorem n9792_0_0j3 : SpanFeatureComponent (atomOwner ⟨9792,by decide⟩) 136 (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) (⟨481711591,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9792_0_0v (by simp) n9792_0_0t3
private theorem n9792_0_0j5 : SpanFeatureComponent (atomOwner ⟨9792,by decide⟩) 136 (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) (⟨481711591,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9792_0_0v (by simp) n9792_0_0t5
private theorem n9792_0_0j6 : SpanFeatureComponent (atomOwner ⟨9792,by decide⟩) 136 (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) (⟨481711591,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9792_0_0v (fun _ => activeSpan136) n9792_0_0t6
private theorem n9792_0_0j7 : SpanFeatureComponent (atomOwner ⟨9792,by decide⟩) 136 (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) (⟨481711591,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9792_0_0v (by simp) n9792_0_0t7
private theorem n9792_0_0j8 : SpanFeatureComponent (atomOwner ⟨9792,by decide⟩) 136 (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) (⟨481711591,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9792_0_0v (by simp) n9792_0_0t8
private theorem n9792_0_0j9 : SpanFeatureComponent (atomOwner ⟨9792,by decide⟩) 136 (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) (⟨481711591,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9792_0_0v (by simp) n9792_0_0t9
private theorem n9792_0_0j4 : SpanFeatureComponent (atomOwner ⟨9792,by decide⟩) 136 (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) (⟨481711591,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9792_valid endpointValue9793_valid endpointPass9792_4
private theorem n9792_0_0j10 : SpanFeatureComponent (atomOwner ⟨9792,by decide⟩) 136 (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) (⟨481711591,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9792_valid endpointValue9793_valid endpointPass9792_10
theorem atomReplay9792 : Numerics.SpanFeatureBounds (atomOwner ⟨9792,by decide⟩) (atomSpan ⟨9792,by decide⟩) (atomLeft ⟨9792,by decide⟩) (atomRight ⟨9792,by decide⟩) := by
  have hs : atomSpan ⟨9792,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9792,by decide⟩ = (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9792,by decide⟩ = (⟨481711591,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9792_0_0j0
  · exact n9792_0_0j1
  · exact n9792_0_0j2
  · exact n9792_0_0j3
  · exact n9792_0_0j4
  · exact n9792_0_0j5
  · exact n9792_0_0j6
  · exact n9792_0_0j7
  · exact n9792_0_0j8
  · exact n9792_0_0j9
  · exact n9792_0_0j10
private theorem n9793_0_0j0 : SpanFeatureComponent (atomOwner ⟨9793,by decide⟩) 136 (⟨481711591,707788800,by decide,by decide⟩ : ℚ) (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9793_0_0v (by simp) n9793_0_0t0
private theorem n9793_0_0j1 : SpanFeatureComponent (atomOwner ⟨9793,by decide⟩) 136 (⟨481711591,707788800,by decide,by decide⟩ : ℚ) (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9793_0_0v (by simp) n9793_0_0t1
private theorem n9793_0_0j2 : SpanFeatureComponent (atomOwner ⟨9793,by decide⟩) 136 (⟨481711591,707788800,by decide,by decide⟩ : ℚ) (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9793_0_0v (by simp) n9793_0_0t2
private theorem n9793_0_0j3 : SpanFeatureComponent (atomOwner ⟨9793,by decide⟩) 136 (⟨481711591,707788800,by decide,by decide⟩ : ℚ) (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9793_0_0v (by simp) n9793_0_0t3
private theorem n9793_0_0j5 : SpanFeatureComponent (atomOwner ⟨9793,by decide⟩) 136 (⟨481711591,707788800,by decide,by decide⟩ : ℚ) (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9793_0_0v (by simp) n9793_0_0t5
private theorem n9793_0_0j6 : SpanFeatureComponent (atomOwner ⟨9793,by decide⟩) 136 (⟨481711591,707788800,by decide,by decide⟩ : ℚ) (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9793_0_0v (fun _ => activeSpan136) n9793_0_0t6
private theorem n9793_0_0j7 : SpanFeatureComponent (atomOwner ⟨9793,by decide⟩) 136 (⟨481711591,707788800,by decide,by decide⟩ : ℚ) (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9793_0_0v (by simp) n9793_0_0t7
private theorem n9793_0_0j8 : SpanFeatureComponent (atomOwner ⟨9793,by decide⟩) 136 (⟨481711591,707788800,by decide,by decide⟩ : ℚ) (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9793_0_0v (by simp) n9793_0_0t8
private theorem n9793_0_0j9 : SpanFeatureComponent (atomOwner ⟨9793,by decide⟩) 136 (⟨481711591,707788800,by decide,by decide⟩ : ℚ) (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9793_0_0v (by simp) n9793_0_0t9
private theorem n9793_0_0j4 : SpanFeatureComponent (atomOwner ⟨9793,by decide⟩) 136 (⟨481711591,707788800,by decide,by decide⟩ : ℚ) (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9793_valid endpointValue9794_valid endpointPass9793_4
private theorem n9793_0_0j10 : SpanFeatureComponent (atomOwner ⟨9793,by decide⟩) 136 (⟨481711591,707788800,by decide,by decide⟩ : ℚ) (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9793_valid endpointValue9794_valid endpointPass9793_10
theorem atomReplay9793 : Numerics.SpanFeatureBounds (atomOwner ⟨9793,by decide⟩) (atomSpan ⟨9793,by decide⟩) (atomLeft ⟨9793,by decide⟩) (atomRight ⟨9793,by decide⟩) := by
  have hs : atomSpan ⟨9793,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9793,by decide⟩ = (⟨481711591,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9793,by decide⟩ = (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9793_0_0j0
  · exact n9793_0_0j1
  · exact n9793_0_0j2
  · exact n9793_0_0j3
  · exact n9793_0_0j4
  · exact n9793_0_0j5
  · exact n9793_0_0j6
  · exact n9793_0_0j7
  · exact n9793_0_0j8
  · exact n9793_0_0j9
  · exact n9793_0_0j10
private theorem n9794_0_0j0 : SpanFeatureComponent (atomOwner ⟨9794,by decide⟩) 136 (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9794_0_0v (by simp) n9794_0_0t0
private theorem n9794_0_0j1 : SpanFeatureComponent (atomOwner ⟨9794,by decide⟩) 136 (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9794_0_0v (by simp) n9794_0_0t1
private theorem n9794_0_0j2 : SpanFeatureComponent (atomOwner ⟨9794,by decide⟩) 136 (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9794_0_0v (by simp) n9794_0_0t2
private theorem n9794_0_0j3 : SpanFeatureComponent (atomOwner ⟨9794,by decide⟩) 136 (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9794_0_0v (by simp) n9794_0_0t3
private theorem n9794_0_0j5 : SpanFeatureComponent (atomOwner ⟨9794,by decide⟩) 136 (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9794_0_0v (by simp) n9794_0_0t5
private theorem n9794_0_0j6 : SpanFeatureComponent (atomOwner ⟨9794,by decide⟩) 136 (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9794_0_0v (fun _ => activeSpan136) n9794_0_0t6
private theorem n9794_0_0j7 : SpanFeatureComponent (atomOwner ⟨9794,by decide⟩) 136 (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9794_0_0v (by simp) n9794_0_0t7
private theorem n9794_0_0j8 : SpanFeatureComponent (atomOwner ⟨9794,by decide⟩) 136 (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9794_0_0v (by simp) n9794_0_0t8
private theorem n9794_0_0j9 : SpanFeatureComponent (atomOwner ⟨9794,by decide⟩) 136 (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9794_0_0v (by simp) n9794_0_0t9
private theorem n9794_0_0j4 : SpanFeatureComponent (atomOwner ⟨9794,by decide⟩) 136 (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9794_valid endpointValue9795_valid endpointPass9794_4
private theorem n9794_0_0j10 : SpanFeatureComponent (atomOwner ⟨9794,by decide⟩) 136 (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9794_valid endpointValue9795_valid endpointPass9794_10
theorem atomReplay9794 : Numerics.SpanFeatureBounds (atomOwner ⟨9794,by decide⟩) (atomSpan ⟨9794,by decide⟩) (atomLeft ⟨9794,by decide⟩) (atomRight ⟨9794,by decide⟩) := by
  have hs : atomSpan ⟨9794,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9794,by decide⟩ = (⟨1141845913,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9794,by decide⟩ = (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9794_0_0j0
  · exact n9794_0_0j1
  · exact n9794_0_0j2
  · exact n9794_0_0j3
  · exact n9794_0_0j4
  · exact n9794_0_0j5
  · exact n9794_0_0j6
  · exact n9794_0_0j7
  · exact n9794_0_0j8
  · exact n9794_0_0j9
  · exact n9794_0_0j10
private theorem n9795_0_0j0 : SpanFeatureComponent (atomOwner ⟨9795,by decide⟩) 136 (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9795_0_0v (by simp) n9795_0_0t0
private theorem n9795_0_0j1 : SpanFeatureComponent (atomOwner ⟨9795,by decide⟩) 136 (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9795_0_0v (by simp) n9795_0_0t1
private theorem n9795_0_0j2 : SpanFeatureComponent (atomOwner ⟨9795,by decide⟩) 136 (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9795_0_0v (by simp) n9795_0_0t2
private theorem n9795_0_0j3 : SpanFeatureComponent (atomOwner ⟨9795,by decide⟩) 136 (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9795_0_0v (by simp) n9795_0_0t3
private theorem n9795_0_0j5 : SpanFeatureComponent (atomOwner ⟨9795,by decide⟩) 136 (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9795_0_0v (by simp) n9795_0_0t5
private theorem n9795_0_0j6 : SpanFeatureComponent (atomOwner ⟨9795,by decide⟩) 136 (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9795_0_0v (fun _ => activeSpan136) n9795_0_0t6
private theorem n9795_0_0j7 : SpanFeatureComponent (atomOwner ⟨9795,by decide⟩) 136 (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9795_0_0v (by simp) n9795_0_0t7
private theorem n9795_0_0j8 : SpanFeatureComponent (atomOwner ⟨9795,by decide⟩) 136 (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9795_0_0v (by simp) n9795_0_0t8
private theorem n9795_0_0j9 : SpanFeatureComponent (atomOwner ⟨9795,by decide⟩) 136 (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9795_0_0v (by simp) n9795_0_0t9
private theorem n9795_0_0j4 : SpanFeatureComponent (atomOwner ⟨9795,by decide⟩) 136 (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9795_valid endpointValue9796_valid endpointPass9795_4
private theorem n9795_0_0j10 : SpanFeatureComponent (atomOwner ⟨9795,by decide⟩) 136 (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9795_valid endpointValue9796_valid endpointPass9795_10
theorem atomReplay9795 : Numerics.SpanFeatureBounds (atomOwner ⟨9795,by decide⟩) (atomSpan ⟨9795,by decide⟩) (atomLeft ⟨9795,by decide⟩) (atomRight ⟨9795,by decide⟩) := by
  have hs : atomSpan ⟨9795,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9795,by decide⟩ = (⟨3853767349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9795,by decide⟩ = (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9795_0_0j0
  · exact n9795_0_0j1
  · exact n9795_0_0j2
  · exact n9795_0_0j3
  · exact n9795_0_0j4
  · exact n9795_0_0j5
  · exact n9795_0_0j6
  · exact n9795_0_0j7
  · exact n9795_0_0j8
  · exact n9795_0_0j9
  · exact n9795_0_0j10
private theorem n9796_0_0j0 : SpanFeatureComponent (atomOwner ⟨9796,by decide⟩) 136 (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) (⟨2230233,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9796_0_0v (by simp) n9796_0_0t0
private theorem n9796_0_0j1 : SpanFeatureComponent (atomOwner ⟨9796,by decide⟩) 136 (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) (⟨2230233,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9796_0_0v (by simp) n9796_0_0t1
private theorem n9796_0_0j2 : SpanFeatureComponent (atomOwner ⟨9796,by decide⟩) 136 (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) (⟨2230233,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9796_0_0v (by simp) n9796_0_0t2
private theorem n9796_0_0j3 : SpanFeatureComponent (atomOwner ⟨9796,by decide⟩) 136 (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) (⟨2230233,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9796_0_0v (by simp) n9796_0_0t3
private theorem n9796_0_0j5 : SpanFeatureComponent (atomOwner ⟨9796,by decide⟩) 136 (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) (⟨2230233,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9796_0_0v (by simp) n9796_0_0t5
private theorem n9796_0_0j6 : SpanFeatureComponent (atomOwner ⟨9796,by decide⟩) 136 (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) (⟨2230233,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9796_0_0v (fun _ => activeSpan136) n9796_0_0t6
private theorem n9796_0_0j7 : SpanFeatureComponent (atomOwner ⟨9796,by decide⟩) 136 (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) (⟨2230233,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9796_0_0v (by simp) n9796_0_0t7
private theorem n9796_0_0j8 : SpanFeatureComponent (atomOwner ⟨9796,by decide⟩) 136 (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) (⟨2230233,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9796_0_0v (by simp) n9796_0_0t8
private theorem n9796_0_0j9 : SpanFeatureComponent (atomOwner ⟨9796,by decide⟩) 136 (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) (⟨2230233,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9796_0_0v (by simp) n9796_0_0t9
private theorem n9796_0_0j4 : SpanFeatureComponent (atomOwner ⟨9796,by decide⟩) 136 (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) (⟨2230233,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9796_valid endpointValue9797_valid endpointPass9796_4
private theorem n9796_0_0j10 : SpanFeatureComponent (atomOwner ⟨9796,by decide⟩) 136 (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) (⟨2230233,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9796_valid endpointValue9797_valid endpointPass9796_10
theorem atomReplay9796 : Numerics.SpanFeatureBounds (atomOwner ⟨9796,by decide⟩) (atomSpan ⟨9796,by decide⟩) (atomLeft ⟨9796,by decide⟩) (atomRight ⟨9796,by decide⟩) := by
  have hs : atomSpan ⟨9796,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9796,by decide⟩ = (⟨30830439241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9796,by decide⟩ = (⟨2230233,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9796_0_0j0
  · exact n9796_0_0j1
  · exact n9796_0_0j2
  · exact n9796_0_0j3
  · exact n9796_0_0j4
  · exact n9796_0_0j5
  · exact n9796_0_0j6
  · exact n9796_0_0j7
  · exact n9796_0_0j8
  · exact n9796_0_0j9
  · exact n9796_0_0j10
private theorem n9797_0_0j0 : SpanFeatureComponent (atomOwner ⟨9797,by decide⟩) 136 (⟨2230233,3276800,by decide,by decide⟩ : ℚ) (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9797_0_0v (by simp) n9797_0_0t0
private theorem n9797_0_0j1 : SpanFeatureComponent (atomOwner ⟨9797,by decide⟩) 136 (⟨2230233,3276800,by decide,by decide⟩ : ℚ) (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9797_0_0v (by simp) n9797_0_0t1
private theorem n9797_0_0j2 : SpanFeatureComponent (atomOwner ⟨9797,by decide⟩) 136 (⟨2230233,3276800,by decide,by decide⟩ : ℚ) (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9797_0_0v (by simp) n9797_0_0t2
private theorem n9797_0_0j3 : SpanFeatureComponent (atomOwner ⟨9797,by decide⟩) 136 (⟨2230233,3276800,by decide,by decide⟩ : ℚ) (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9797_0_0v (by simp) n9797_0_0t3
private theorem n9797_0_0j5 : SpanFeatureComponent (atomOwner ⟨9797,by decide⟩) 136 (⟨2230233,3276800,by decide,by decide⟩ : ℚ) (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9797_0_0v (by simp) n9797_0_0t5
private theorem n9797_0_0j6 : SpanFeatureComponent (atomOwner ⟨9797,by decide⟩) 136 (⟨2230233,3276800,by decide,by decide⟩ : ℚ) (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9797_0_0v (fun _ => activeSpan136) n9797_0_0t6
private theorem n9797_0_0j7 : SpanFeatureComponent (atomOwner ⟨9797,by decide⟩) 136 (⟨2230233,3276800,by decide,by decide⟩ : ℚ) (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9797_0_0v (by simp) n9797_0_0t7
private theorem n9797_0_0j8 : SpanFeatureComponent (atomOwner ⟨9797,by decide⟩) 136 (⟨2230233,3276800,by decide,by decide⟩ : ℚ) (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9797_0_0v (by simp) n9797_0_0t8
private theorem n9797_0_0j9 : SpanFeatureComponent (atomOwner ⟨9797,by decide⟩) 136 (⟨2230233,3276800,by decide,by decide⟩ : ℚ) (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9797_0_0v (by simp) n9797_0_0t9
private theorem n9797_0_0j4 : SpanFeatureComponent (atomOwner ⟨9797,by decide⟩) 136 (⟨2230233,3276800,by decide,by decide⟩ : ℚ) (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9797_valid endpointValue9798_valid endpointPass9797_4
private theorem n9797_0_0j10 : SpanFeatureComponent (atomOwner ⟨9797,by decide⟩) 136 (⟨2230233,3276800,by decide,by decide⟩ : ℚ) (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9797_valid endpointValue9798_valid endpointPass9797_10
theorem atomReplay9797 : Numerics.SpanFeatureBounds (atomOwner ⟨9797,by decide⟩) (atomSpan ⟨9797,by decide⟩) (atomLeft ⟨9797,by decide⟩) (atomRight ⟨9797,by decide⟩) := by
  have hs : atomSpan ⟨9797,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9797,by decide⟩ = (⟨2230233,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9797,by decide⟩ = (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9797_0_0j0
  · exact n9797_0_0j1
  · exact n9797_0_0j2
  · exact n9797_0_0j3
  · exact n9797_0_0j4
  · exact n9797_0_0j5
  · exact n9797_0_0j6
  · exact n9797_0_0j7
  · exact n9797_0_0j8
  · exact n9797_0_0j9
  · exact n9797_0_0j10
private theorem n9798_0_0j0 : SpanFeatureComponent (atomOwner ⟨9798,by decide⟩) 136 (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9798_0_0v (by simp) n9798_0_0t0
private theorem n9798_0_0j1 : SpanFeatureComponent (atomOwner ⟨9798,by decide⟩) 136 (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9798_0_0v (by simp) n9798_0_0t1
private theorem n9798_0_0j2 : SpanFeatureComponent (atomOwner ⟨9798,by decide⟩) 136 (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9798_0_0v (by simp) n9798_0_0t2
private theorem n9798_0_0j3 : SpanFeatureComponent (atomOwner ⟨9798,by decide⟩) 136 (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9798_0_0v (by simp) n9798_0_0t3
private theorem n9798_0_0j5 : SpanFeatureComponent (atomOwner ⟨9798,by decide⟩) 136 (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9798_0_0v (by simp) n9798_0_0t5
private theorem n9798_0_0j6 : SpanFeatureComponent (atomOwner ⟨9798,by decide⟩) 136 (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9798_0_0v (fun _ => activeSpan136) n9798_0_0t6
private theorem n9798_0_0j7 : SpanFeatureComponent (atomOwner ⟨9798,by decide⟩) 136 (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9798_0_0v (by simp) n9798_0_0t7
private theorem n9798_0_0j8 : SpanFeatureComponent (atomOwner ⟨9798,by decide⟩) 136 (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9798_0_0v (by simp) n9798_0_0t8
private theorem n9798_0_0j9 : SpanFeatureComponent (atomOwner ⟨9798,by decide⟩) 136 (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9798_0_0v (by simp) n9798_0_0t9
private theorem n9798_0_0j4 : SpanFeatureComponent (atomOwner ⟨9798,by decide⟩) 136 (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9798_valid endpointValue9799_valid endpointPass9798_4
private theorem n9798_0_0j10 : SpanFeatureComponent (atomOwner ⟨9798,by decide⟩) 136 (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9798_valid endpointValue9799_valid endpointPass9798_10
theorem atomReplay9798 : Numerics.SpanFeatureBounds (atomOwner ⟨9798,by decide⟩) (atomSpan ⟨9798,by decide⟩) (atomLeft ⟨9798,by decide⟩) (atomRight ⟨9798,by decide⟩) := by
  have hs : atomSpan ⟨9798,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9798,by decide⟩ = (⟨30831044039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9798,by decide⟩ = (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9798_0_0j0
  · exact n9798_0_0j1
  · exact n9798_0_0j2
  · exact n9798_0_0j3
  · exact n9798_0_0j4
  · exact n9798_0_0j5
  · exact n9798_0_0j6
  · exact n9798_0_0j7
  · exact n9798_0_0j8
  · exact n9798_0_0j9
  · exact n9798_0_0j10
private theorem n9799_0_0j0 : SpanFeatureComponent (atomOwner ⟨9799,by decide⟩) 136 (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9799_0_0v (by simp) n9799_0_0t0
private theorem n9799_0_0j1 : SpanFeatureComponent (atomOwner ⟨9799,by decide⟩) 136 (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9799_0_0v (by simp) n9799_0_0t1
private theorem n9799_0_0j2 : SpanFeatureComponent (atomOwner ⟨9799,by decide⟩) 136 (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9799_0_0v (by simp) n9799_0_0t2
private theorem n9799_0_0j3 : SpanFeatureComponent (atomOwner ⟨9799,by decide⟩) 136 (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9799_0_0v (by simp) n9799_0_0t3
private theorem n9799_0_0j5 : SpanFeatureComponent (atomOwner ⟨9799,by decide⟩) 136 (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9799_0_0v (by simp) n9799_0_0t5
private theorem n9799_0_0j6 : SpanFeatureComponent (atomOwner ⟨9799,by decide⟩) 136 (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9799_0_0v (fun _ => activeSpan136) n9799_0_0t6
private theorem n9799_0_0j7 : SpanFeatureComponent (atomOwner ⟨9799,by decide⟩) 136 (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9799_0_0v (by simp) n9799_0_0t7
private theorem n9799_0_0j8 : SpanFeatureComponent (atomOwner ⟨9799,by decide⟩) 136 (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9799_0_0v (by simp) n9799_0_0t8
private theorem n9799_0_0j9 : SpanFeatureComponent (atomOwner ⟨9799,by decide⟩) 136 (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9799_0_0v (by simp) n9799_0_0t9
private theorem n9799_0_0j4 : SpanFeatureComponent (atomOwner ⟨9799,by decide⟩) 136 (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9799_valid endpointValue9800_valid endpointPass9799_4
private theorem n9799_0_0j10 : SpanFeatureComponent (atomOwner ⟨9799,by decide⟩) 136 (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9799_valid endpointValue9800_valid endpointPass9799_10
theorem atomReplay9799 : Numerics.SpanFeatureBounds (atomOwner ⟨9799,by decide⟩) (atomSpan ⟨9799,by decide⟩) (atomLeft ⟨9799,by decide⟩) (atomRight ⟨9799,by decide⟩) := by
  have hs : atomSpan ⟨9799,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9799,by decide⟩ = (⟨3853918547,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9799,by decide⟩ = (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9799_0_0j0
  · exact n9799_0_0j1
  · exact n9799_0_0j2
  · exact n9799_0_0j3
  · exact n9799_0_0j4
  · exact n9799_0_0j5
  · exact n9799_0_0j6
  · exact n9799_0_0j7
  · exact n9799_0_0j8
  · exact n9799_0_0j9
  · exact n9799_0_0j10
private theorem n9800_0_0j0 : SpanFeatureComponent (atomOwner ⟨9800,by decide⟩) 136 (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) (⟨481749389,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9800_0_0v (by simp) n9800_0_0t0
private theorem n9800_0_0j1 : SpanFeatureComponent (atomOwner ⟨9800,by decide⟩) 136 (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) (⟨481749389,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9800_0_0v (by simp) n9800_0_0t1
private theorem n9800_0_0j2 : SpanFeatureComponent (atomOwner ⟨9800,by decide⟩) 136 (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) (⟨481749389,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9800_0_0v (by simp) n9800_0_0t2
private theorem n9800_0_0j3 : SpanFeatureComponent (atomOwner ⟨9800,by decide⟩) 136 (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) (⟨481749389,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9800_0_0v (by simp) n9800_0_0t3
private theorem n9800_0_0j5 : SpanFeatureComponent (atomOwner ⟨9800,by decide⟩) 136 (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) (⟨481749389,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9800_0_0v (by simp) n9800_0_0t5
private theorem n9800_0_0j6 : SpanFeatureComponent (atomOwner ⟨9800,by decide⟩) 136 (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) (⟨481749389,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9800_0_0v (fun _ => activeSpan136) n9800_0_0t6
private theorem n9800_0_0j7 : SpanFeatureComponent (atomOwner ⟨9800,by decide⟩) 136 (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) (⟨481749389,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9800_0_0v (by simp) n9800_0_0t7
private theorem n9800_0_0j8 : SpanFeatureComponent (atomOwner ⟨9800,by decide⟩) 136 (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) (⟨481749389,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9800_0_0v (by simp) n9800_0_0t8
private theorem n9800_0_0j9 : SpanFeatureComponent (atomOwner ⟨9800,by decide⟩) 136 (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) (⟨481749389,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9800_0_0v (by simp) n9800_0_0t9
private theorem n9800_0_0j4 : SpanFeatureComponent (atomOwner ⟨9800,by decide⟩) 136 (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) (⟨481749389,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9800_valid endpointValue9801_valid endpointPass9800_4
private theorem n9800_0_0j10 : SpanFeatureComponent (atomOwner ⟨9800,by decide⟩) 136 (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) (⟨481749389,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9800_valid endpointValue9801_valid endpointPass9800_10
theorem atomReplay9800 : Numerics.SpanFeatureBounds (atomOwner ⟨9800,by decide⟩) (atomSpan ⟨9800,by decide⟩) (atomLeft ⟨9800,by decide⟩) (atomRight ⟨9800,by decide⟩) := by
  have hs : atomSpan ⟨9800,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9800,by decide⟩ = (⟨1141913111,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9800,by decide⟩ = (⟨481749389,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9800_0_0j0
  · exact n9800_0_0j1
  · exact n9800_0_0j2
  · exact n9800_0_0j3
  · exact n9800_0_0j4
  · exact n9800_0_0j5
  · exact n9800_0_0j6
  · exact n9800_0_0j7
  · exact n9800_0_0j8
  · exact n9800_0_0j9
  · exact n9800_0_0j10
private theorem n9801_0_0j0 : SpanFeatureComponent (atomOwner ⟨9801,by decide⟩) 136 (⟨481749389,707788800,by decide,by decide⟩ : ℚ) (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9801_0_0v (by simp) n9801_0_0t0
private theorem n9801_0_0j1 : SpanFeatureComponent (atomOwner ⟨9801,by decide⟩) 136 (⟨481749389,707788800,by decide,by decide⟩ : ℚ) (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9801_0_0v (by simp) n9801_0_0t1
private theorem n9801_0_0j2 : SpanFeatureComponent (atomOwner ⟨9801,by decide⟩) 136 (⟨481749389,707788800,by decide,by decide⟩ : ℚ) (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9801_0_0v (by simp) n9801_0_0t2
private theorem n9801_0_0j3 : SpanFeatureComponent (atomOwner ⟨9801,by decide⟩) 136 (⟨481749389,707788800,by decide,by decide⟩ : ℚ) (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9801_0_0v (by simp) n9801_0_0t3
private theorem n9801_0_0j5 : SpanFeatureComponent (atomOwner ⟨9801,by decide⟩) 136 (⟨481749389,707788800,by decide,by decide⟩ : ℚ) (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9801_0_0v (by simp) n9801_0_0t5
private theorem n9801_0_0j6 : SpanFeatureComponent (atomOwner ⟨9801,by decide⟩) 136 (⟨481749389,707788800,by decide,by decide⟩ : ℚ) (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9801_0_0v (fun _ => activeSpan136) n9801_0_0t6
private theorem n9801_0_0j7 : SpanFeatureComponent (atomOwner ⟨9801,by decide⟩) 136 (⟨481749389,707788800,by decide,by decide⟩ : ℚ) (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9801_0_0v (by simp) n9801_0_0t7
private theorem n9801_0_0j8 : SpanFeatureComponent (atomOwner ⟨9801,by decide⟩) 136 (⟨481749389,707788800,by decide,by decide⟩ : ℚ) (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9801_0_0v (by simp) n9801_0_0t8
private theorem n9801_0_0j9 : SpanFeatureComponent (atomOwner ⟨9801,by decide⟩) 136 (⟨481749389,707788800,by decide,by decide⟩ : ℚ) (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9801_0_0v (by simp) n9801_0_0t9
private theorem n9801_0_0j4 : SpanFeatureComponent (atomOwner ⟨9801,by decide⟩) 136 (⟨481749389,707788800,by decide,by decide⟩ : ℚ) (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9801_valid endpointValue9802_valid endpointPass9801_4
private theorem n9801_0_0j10 : SpanFeatureComponent (atomOwner ⟨9801,by decide⟩) 136 (⟨481749389,707788800,by decide,by decide⟩ : ℚ) (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9801_valid endpointValue9802_valid endpointPass9801_10
theorem atomReplay9801 : Numerics.SpanFeatureBounds (atomOwner ⟨9801,by decide⟩) (atomSpan ⟨9801,by decide⟩) (atomLeft ⟨9801,by decide⟩) (atomRight ⟨9801,by decide⟩) := by
  have hs : atomSpan ⟨9801,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9801,by decide⟩ = (⟨481749389,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9801,by decide⟩ = (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9801_0_0j0
  · exact n9801_0_0j1
  · exact n9801_0_0j2
  · exact n9801_0_0j3
  · exact n9801_0_0j4
  · exact n9801_0_0j5
  · exact n9801_0_0j6
  · exact n9801_0_0j7
  · exact n9801_0_0j8
  · exact n9801_0_0j9
  · exact n9801_0_0j10
private theorem n9802_0_0j0 : SpanFeatureComponent (atomOwner ⟨9802,by decide⟩) 136 (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) (⟨142743419,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9802_0_0v (by simp) n9802_0_0t0
private theorem n9802_0_0j1 : SpanFeatureComponent (atomOwner ⟨9802,by decide⟩) 136 (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) (⟨142743419,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9802_0_0v (by simp) n9802_0_0t1
private theorem n9802_0_0j2 : SpanFeatureComponent (atomOwner ⟨9802,by decide⟩) 136 (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) (⟨142743419,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9802_0_0v (by simp) n9802_0_0t2
private theorem n9802_0_0j3 : SpanFeatureComponent (atomOwner ⟨9802,by decide⟩) 136 (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) (⟨142743419,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9802_0_0v (by simp) n9802_0_0t3
private theorem n9802_0_0j5 : SpanFeatureComponent (atomOwner ⟨9802,by decide⟩) 136 (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) (⟨142743419,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9802_0_0v (by simp) n9802_0_0t5
private theorem n9802_0_0j6 : SpanFeatureComponent (atomOwner ⟨9802,by decide⟩) 136 (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) (⟨142743419,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9802_0_0v (fun _ => activeSpan136) n9802_0_0t6
private theorem n9802_0_0j7 : SpanFeatureComponent (atomOwner ⟨9802,by decide⟩) 136 (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) (⟨142743419,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9802_0_0v (by simp) n9802_0_0t7
private theorem n9802_0_0j8 : SpanFeatureComponent (atomOwner ⟨9802,by decide⟩) 136 (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) (⟨142743419,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9802_0_0v (by simp) n9802_0_0t8
private theorem n9802_0_0j9 : SpanFeatureComponent (atomOwner ⟨9802,by decide⟩) 136 (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) (⟨142743419,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9802_0_0v (by simp) n9802_0_0t9
private theorem n9802_0_0j4 : SpanFeatureComponent (atomOwner ⟨9802,by decide⟩) 136 (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) (⟨142743419,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9802_valid endpointValue9803_valid endpointPass9802_4
private theorem n9802_0_0j10 : SpanFeatureComponent (atomOwner ⟨9802,by decide⟩) 136 (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) (⟨142743419,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9802_valid endpointValue9803_valid endpointPass9802_10
theorem atomReplay9802 : Numerics.SpanFeatureBounds (atomOwner ⟨9802,by decide⟩) (atomSpan ⟨9802,by decide⟩) (atomLeft ⟨9802,by decide⟩) (atomRight ⟨9802,by decide⟩) := by
  have hs : atomSpan ⟨9802,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9802,by decide⟩ = (⟨30832269067,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9802,by decide⟩ = (⟨142743419,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9802_0_0j0
  · exact n9802_0_0j1
  · exact n9802_0_0j2
  · exact n9802_0_0j3
  · exact n9802_0_0j4
  · exact n9802_0_0j5
  · exact n9802_0_0j6
  · exact n9802_0_0j7
  · exact n9802_0_0j8
  · exact n9802_0_0j9
  · exact n9802_0_0j10
private theorem n9803_0_0j0 : SpanFeatureComponent (atomOwner ⟨9803,by decide⟩) 136 (⟨142743419,209715200,by decide,by decide⟩ : ℚ) (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9803_0_0v (by simp) n9803_0_0t0
private theorem n9803_0_0j1 : SpanFeatureComponent (atomOwner ⟨9803,by decide⟩) 136 (⟨142743419,209715200,by decide,by decide⟩ : ℚ) (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9803_0_0v (by simp) n9803_0_0t1
private theorem n9803_0_0j2 : SpanFeatureComponent (atomOwner ⟨9803,by decide⟩) 136 (⟨142743419,209715200,by decide,by decide⟩ : ℚ) (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9803_0_0v (by simp) n9803_0_0t2
private theorem n9803_0_0j3 : SpanFeatureComponent (atomOwner ⟨9803,by decide⟩) 136 (⟨142743419,209715200,by decide,by decide⟩ : ℚ) (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9803_0_0v (by simp) n9803_0_0t3
private theorem n9803_0_0j5 : SpanFeatureComponent (atomOwner ⟨9803,by decide⟩) 136 (⟨142743419,209715200,by decide,by decide⟩ : ℚ) (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9803_0_0v (by simp) n9803_0_0t5
private theorem n9803_0_0j6 : SpanFeatureComponent (atomOwner ⟨9803,by decide⟩) 136 (⟨142743419,209715200,by decide,by decide⟩ : ℚ) (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9803_0_0v (fun _ => activeSpan136) n9803_0_0t6
private theorem n9803_0_0j7 : SpanFeatureComponent (atomOwner ⟨9803,by decide⟩) 136 (⟨142743419,209715200,by decide,by decide⟩ : ℚ) (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9803_0_0v (by simp) n9803_0_0t7
private theorem n9803_0_0j8 : SpanFeatureComponent (atomOwner ⟨9803,by decide⟩) 136 (⟨142743419,209715200,by decide,by decide⟩ : ℚ) (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9803_0_0v (by simp) n9803_0_0t8
private theorem n9803_0_0j9 : SpanFeatureComponent (atomOwner ⟨9803,by decide⟩) 136 (⟨142743419,209715200,by decide,by decide⟩ : ℚ) (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9803_0_0v (by simp) n9803_0_0t9
private theorem n9803_0_0j4 : SpanFeatureComponent (atomOwner ⟨9803,by decide⟩) 136 (⟨142743419,209715200,by decide,by decide⟩ : ℚ) (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9803_valid endpointValue9804_valid endpointPass9803_4
private theorem n9803_0_0j10 : SpanFeatureComponent (atomOwner ⟨9803,by decide⟩) 136 (⟨142743419,209715200,by decide,by decide⟩ : ℚ) (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9803_valid endpointValue9804_valid endpointPass9803_10
theorem atomReplay9803 : Numerics.SpanFeatureBounds (atomOwner ⟨9803,by decide⟩) (atomSpan ⟨9803,by decide⟩) (atomLeft ⟨9803,by decide⟩) (atomRight ⟨9803,by decide⟩) := by
  have hs : atomSpan ⟨9803,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9803,by decide⟩ = (⟨142743419,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9803,by decide⟩ = (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9803_0_0j0
  · exact n9803_0_0j1
  · exact n9803_0_0j2
  · exact n9803_0_0j3
  · exact n9803_0_0j4
  · exact n9803_0_0j5
  · exact n9803_0_0j6
  · exact n9803_0_0j7
  · exact n9803_0_0j8
  · exact n9803_0_0j9
  · exact n9803_0_0j10
private theorem n9804_0_0j0 : SpanFeatureComponent (atomOwner ⟨9804,by decide⟩) 136 (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) (⟨7527637,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9804_0_0v (by simp) n9804_0_0t0
private theorem n9804_0_0j1 : SpanFeatureComponent (atomOwner ⟨9804,by decide⟩) 136 (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) (⟨7527637,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9804_0_0v (by simp) n9804_0_0t1
private theorem n9804_0_0j2 : SpanFeatureComponent (atomOwner ⟨9804,by decide⟩) 136 (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) (⟨7527637,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9804_0_0v (by simp) n9804_0_0t2
private theorem n9804_0_0j3 : SpanFeatureComponent (atomOwner ⟨9804,by decide⟩) 136 (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) (⟨7527637,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9804_0_0v (by simp) n9804_0_0t3
private theorem n9804_0_0j5 : SpanFeatureComponent (atomOwner ⟨9804,by decide⟩) 136 (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) (⟨7527637,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9804_0_0v (by simp) n9804_0_0t5
private theorem n9804_0_0j6 : SpanFeatureComponent (atomOwner ⟨9804,by decide⟩) 136 (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) (⟨7527637,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9804_0_0v (fun _ => activeSpan136) n9804_0_0t6
private theorem n9804_0_0j7 : SpanFeatureComponent (atomOwner ⟨9804,by decide⟩) 136 (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) (⟨7527637,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9804_0_0v (by simp) n9804_0_0t7
private theorem n9804_0_0j8 : SpanFeatureComponent (atomOwner ⟨9804,by decide⟩) 136 (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) (⟨7527637,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9804_0_0v (by simp) n9804_0_0t8
private theorem n9804_0_0j9 : SpanFeatureComponent (atomOwner ⟨9804,by decide⟩) 136 (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) (⟨7527637,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9804_0_0v (by simp) n9804_0_0t9
private theorem n9804_0_0j4 : SpanFeatureComponent (atomOwner ⟨9804,by decide⟩) 136 (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) (⟨7527637,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9804_valid endpointValue9805_valid endpointPass9804_4
private theorem n9804_0_0j10 : SpanFeatureComponent (atomOwner ⟨9804,by decide⟩) 136 (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) (⟨7527637,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9804_valid endpointValue9805_valid endpointPass9804_10
theorem atomReplay9804 : Numerics.SpanFeatureBounds (atomOwner ⟨9804,by decide⟩) (atomSpan ⟨9804,by decide⟩) (atomLeft ⟨9804,by decide⟩) (atomRight ⟨9804,by decide⟩) := by
  have hs : atomSpan ⟨9804,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9804,by decide⟩ = (⟨30832889201,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9804,by decide⟩ = (⟨7527637,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9804_0_0j0
  · exact n9804_0_0j1
  · exact n9804_0_0j2
  · exact n9804_0_0j3
  · exact n9804_0_0j4
  · exact n9804_0_0j5
  · exact n9804_0_0j6
  · exact n9804_0_0j7
  · exact n9804_0_0j8
  · exact n9804_0_0j9
  · exact n9804_0_0j10
private theorem n9805_0_0j0 : SpanFeatureComponent (atomOwner ⟨9805,by decide⟩) 136 (⟨7527637,11059200,by decide,by decide⟩ : ℚ) (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9805_0_0v (by simp) n9805_0_0t0
private theorem n9805_0_0j1 : SpanFeatureComponent (atomOwner ⟨9805,by decide⟩) 136 (⟨7527637,11059200,by decide,by decide⟩ : ℚ) (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9805_0_0v (by simp) n9805_0_0t1
private theorem n9805_0_0j2 : SpanFeatureComponent (atomOwner ⟨9805,by decide⟩) 136 (⟨7527637,11059200,by decide,by decide⟩ : ℚ) (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9805_0_0v (by simp) n9805_0_0t2
private theorem n9805_0_0j3 : SpanFeatureComponent (atomOwner ⟨9805,by decide⟩) 136 (⟨7527637,11059200,by decide,by decide⟩ : ℚ) (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9805_0_0v (by simp) n9805_0_0t3
private theorem n9805_0_0j5 : SpanFeatureComponent (atomOwner ⟨9805,by decide⟩) 136 (⟨7527637,11059200,by decide,by decide⟩ : ℚ) (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9805_0_0v (by simp) n9805_0_0t5
private theorem n9805_0_0j6 : SpanFeatureComponent (atomOwner ⟨9805,by decide⟩) 136 (⟨7527637,11059200,by decide,by decide⟩ : ℚ) (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9805_0_0v (fun _ => activeSpan136) n9805_0_0t6
private theorem n9805_0_0j7 : SpanFeatureComponent (atomOwner ⟨9805,by decide⟩) 136 (⟨7527637,11059200,by decide,by decide⟩ : ℚ) (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9805_0_0v (by simp) n9805_0_0t7
private theorem n9805_0_0j8 : SpanFeatureComponent (atomOwner ⟨9805,by decide⟩) 136 (⟨7527637,11059200,by decide,by decide⟩ : ℚ) (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9805_0_0v (by simp) n9805_0_0t8
private theorem n9805_0_0j9 : SpanFeatureComponent (atomOwner ⟨9805,by decide⟩) 136 (⟨7527637,11059200,by decide,by decide⟩ : ℚ) (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9805_0_0v (by simp) n9805_0_0t9
private theorem n9805_0_0j4 : SpanFeatureComponent (atomOwner ⟨9805,by decide⟩) 136 (⟨7527637,11059200,by decide,by decide⟩ : ℚ) (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9805_valid endpointValue9806_valid endpointPass9805_4
private theorem n9805_0_0j10 : SpanFeatureComponent (atomOwner ⟨9805,by decide⟩) 136 (⟨7527637,11059200,by decide,by decide⟩ : ℚ) (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9805_valid endpointValue9806_valid endpointPass9805_10
theorem atomReplay9805 : Numerics.SpanFeatureBounds (atomOwner ⟨9805,by decide⟩) (atomSpan ⟨9805,by decide⟩) (atomLeft ⟨9805,by decide⟩) (atomRight ⟨9805,by decide⟩) := by
  have hs : atomSpan ⟨9805,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9805,by decide⟩ = (⟨7527637,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9805,by decide⟩ = (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9805_0_0j0
  · exact n9805_0_0j1
  · exact n9805_0_0j2
  · exact n9805_0_0j3
  · exact n9805_0_0j4
  · exact n9805_0_0j5
  · exact n9805_0_0j6
  · exact n9805_0_0j7
  · exact n9805_0_0j8
  · exact n9805_0_0j9
  · exact n9805_0_0j10
private theorem n9806_0_0j0 : SpanFeatureComponent (atomOwner ⟨9806,by decide⟩) 136 (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9806_0_0v (by simp) n9806_0_0t0
private theorem n9806_0_0j1 : SpanFeatureComponent (atomOwner ⟨9806,by decide⟩) 136 (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9806_0_0v (by simp) n9806_0_0t1
private theorem n9806_0_0j2 : SpanFeatureComponent (atomOwner ⟨9806,by decide⟩) 136 (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9806_0_0v (by simp) n9806_0_0t2
private theorem n9806_0_0j3 : SpanFeatureComponent (atomOwner ⟨9806,by decide⟩) 136 (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9806_0_0v (by simp) n9806_0_0t3
private theorem n9806_0_0j5 : SpanFeatureComponent (atomOwner ⟨9806,by decide⟩) 136 (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9806_0_0v (by simp) n9806_0_0t5
private theorem n9806_0_0j6 : SpanFeatureComponent (atomOwner ⟨9806,by decide⟩) 136 (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9806_0_0v (fun _ => activeSpan136) n9806_0_0t6
private theorem n9806_0_0j7 : SpanFeatureComponent (atomOwner ⟨9806,by decide⟩) 136 (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9806_0_0v (by simp) n9806_0_0t7
private theorem n9806_0_0j8 : SpanFeatureComponent (atomOwner ⟨9806,by decide⟩) 136 (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9806_0_0v (by simp) n9806_0_0t8
private theorem n9806_0_0j9 : SpanFeatureComponent (atomOwner ⟨9806,by decide⟩) 136 (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9806_0_0v (by simp) n9806_0_0t9
private theorem n9806_0_0j4 : SpanFeatureComponent (atomOwner ⟨9806,by decide⟩) 136 (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9806_valid endpointValue9807_valid endpointPass9806_4
private theorem n9806_0_0j10 : SpanFeatureComponent (atomOwner ⟨9806,by decide⟩) 136 (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9806_valid endpointValue9807_valid endpointPass9806_10
theorem atomReplay9806 : Numerics.SpanFeatureBounds (atomOwner ⟨9806,by decide⟩) (atomSpan ⟨9806,by decide⟩) (atomLeft ⟨9806,by decide⟩) (atomRight ⟨9806,by decide⟩) := by
  have hs : atomSpan ⟨9806,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9806,by decide⟩ = (⟨1141982013,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9806,by decide⟩ = (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9806_0_0j0
  · exact n9806_0_0j1
  · exact n9806_0_0j2
  · exact n9806_0_0j3
  · exact n9806_0_0j4
  · exact n9806_0_0j5
  · exact n9806_0_0j6
  · exact n9806_0_0j7
  · exact n9806_0_0j8
  · exact n9806_0_0j9
  · exact n9806_0_0j10
private theorem n9807_0_0j0 : SpanFeatureComponent (atomOwner ⟨9807,by decide⟩) 136 (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9807_0_0v (by simp) n9807_0_0t0
private theorem n9807_0_0j1 : SpanFeatureComponent (atomOwner ⟨9807,by decide⟩) 136 (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9807_0_0v (by simp) n9807_0_0t1
private theorem n9807_0_0j2 : SpanFeatureComponent (atomOwner ⟨9807,by decide⟩) 136 (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9807_0_0v (by simp) n9807_0_0t2
private theorem n9807_0_0j3 : SpanFeatureComponent (atomOwner ⟨9807,by decide⟩) 136 (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9807_0_0v (by simp) n9807_0_0t3
private theorem n9807_0_0j5 : SpanFeatureComponent (atomOwner ⟨9807,by decide⟩) 136 (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9807_0_0v (by simp) n9807_0_0t5
private theorem n9807_0_0j6 : SpanFeatureComponent (atomOwner ⟨9807,by decide⟩) 136 (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9807_0_0v (fun _ => activeSpan136) n9807_0_0t6
private theorem n9807_0_0j7 : SpanFeatureComponent (atomOwner ⟨9807,by decide⟩) 136 (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9807_0_0v (by simp) n9807_0_0t7
private theorem n9807_0_0j8 : SpanFeatureComponent (atomOwner ⟨9807,by decide⟩) 136 (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9807_0_0v (by simp) n9807_0_0t8
private theorem n9807_0_0j9 : SpanFeatureComponent (atomOwner ⟨9807,by decide⟩) 136 (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9807_0_0v (by simp) n9807_0_0t9
private theorem n9807_0_0j4 : SpanFeatureComponent (atomOwner ⟨9807,by decide⟩) 136 (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9807_valid endpointValue9808_valid endpointPass9807_4
private theorem n9807_0_0j10 : SpanFeatureComponent (atomOwner ⟨9807,by decide⟩) 136 (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9807_valid endpointValue9808_valid endpointPass9807_10
theorem atomReplay9807 : Numerics.SpanFeatureBounds (atomOwner ⟨9807,by decide⟩) (atomSpan ⟨9807,by decide⟩) (atomLeft ⟨9807,by decide⟩) (atomRight ⟨9807,by decide⟩) := by
  have hs : atomSpan ⟨9807,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9807,by decide⟩ = (⟨3854228599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9807,by decide⟩ = (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9807_0_0j0
  · exact n9807_0_0j1
  · exact n9807_0_0j2
  · exact n9807_0_0j3
  · exact n9807_0_0j4
  · exact n9807_0_0j5
  · exact n9807_0_0j6
  · exact n9807_0_0j7
  · exact n9807_0_0j8
  · exact n9807_0_0j9
  · exact n9807_0_0j10
private theorem n9808_0_0j0 : SpanFeatureComponent (atomOwner ⟨9808,by decide⟩) 136 (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) (⟨17844017,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9808_0_0v (by simp) n9808_0_0t0
private theorem n9808_0_0j1 : SpanFeatureComponent (atomOwner ⟨9808,by decide⟩) 136 (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) (⟨17844017,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9808_0_0v (by simp) n9808_0_0t1
private theorem n9808_0_0j2 : SpanFeatureComponent (atomOwner ⟨9808,by decide⟩) 136 (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) (⟨17844017,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9808_0_0v (by simp) n9808_0_0t2
private theorem n9808_0_0j3 : SpanFeatureComponent (atomOwner ⟨9808,by decide⟩) 136 (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) (⟨17844017,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9808_0_0v (by simp) n9808_0_0t3
private theorem n9808_0_0j5 : SpanFeatureComponent (atomOwner ⟨9808,by decide⟩) 136 (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) (⟨17844017,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9808_0_0v (by simp) n9808_0_0t5
private theorem n9808_0_0j6 : SpanFeatureComponent (atomOwner ⟨9808,by decide⟩) 136 (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) (⟨17844017,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9808_0_0v (fun _ => activeSpan136) n9808_0_0t6
private theorem n9808_0_0j7 : SpanFeatureComponent (atomOwner ⟨9808,by decide⟩) 136 (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) (⟨17844017,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9808_0_0v (by simp) n9808_0_0t7
private theorem n9808_0_0j8 : SpanFeatureComponent (atomOwner ⟨9808,by decide⟩) 136 (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) (⟨17844017,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9808_0_0v (by simp) n9808_0_0t8
private theorem n9808_0_0j9 : SpanFeatureComponent (atomOwner ⟨9808,by decide⟩) 136 (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) (⟨17844017,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9808_0_0v (by simp) n9808_0_0t9
private theorem n9808_0_0j4 : SpanFeatureComponent (atomOwner ⟨9808,by decide⟩) 136 (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) (⟨17844017,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9808_valid endpointValue9809_valid endpointPass9808_4
private theorem n9808_0_0j10 : SpanFeatureComponent (atomOwner ⟨9808,by decide⟩) 136 (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) (⟨17844017,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9808_valid endpointValue9809_valid endpointPass9808_10
theorem atomReplay9808 : Numerics.SpanFeatureBounds (atomOwner ⟨9808,by decide⟩) (atomSpan ⟨9808,by decide⟩) (atomLeft ⟨9808,by decide⟩) (atomRight ⟨9808,by decide⟩) := by
  have hs : atomSpan ⟨9808,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9808,by decide⟩ = (⟨30834144469,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9808,by decide⟩ = (⟨17844017,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9808_0_0j0
  · exact n9808_0_0j1
  · exact n9808_0_0j2
  · exact n9808_0_0j3
  · exact n9808_0_0j4
  · exact n9808_0_0j5
  · exact n9808_0_0j6
  · exact n9808_0_0j7
  · exact n9808_0_0j8
  · exact n9808_0_0j9
  · exact n9808_0_0j10
private theorem n9809_0_0j0 : SpanFeatureComponent (atomOwner ⟨9809,by decide⟩) 136 (⟨17844017,26214400,by decide,by decide⟩ : ℚ) (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9809_0_0v (by simp) n9809_0_0t0
private theorem n9809_0_0j1 : SpanFeatureComponent (atomOwner ⟨9809,by decide⟩) 136 (⟨17844017,26214400,by decide,by decide⟩ : ℚ) (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9809_0_0v (by simp) n9809_0_0t1
private theorem n9809_0_0j2 : SpanFeatureComponent (atomOwner ⟨9809,by decide⟩) 136 (⟨17844017,26214400,by decide,by decide⟩ : ℚ) (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9809_0_0v (by simp) n9809_0_0t2
private theorem n9809_0_0j3 : SpanFeatureComponent (atomOwner ⟨9809,by decide⟩) 136 (⟨17844017,26214400,by decide,by decide⟩ : ℚ) (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9809_0_0v (by simp) n9809_0_0t3
private theorem n9809_0_0j5 : SpanFeatureComponent (atomOwner ⟨9809,by decide⟩) 136 (⟨17844017,26214400,by decide,by decide⟩ : ℚ) (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9809_0_0v (by simp) n9809_0_0t5
private theorem n9809_0_0j6 : SpanFeatureComponent (atomOwner ⟨9809,by decide⟩) 136 (⟨17844017,26214400,by decide,by decide⟩ : ℚ) (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9809_0_0v (fun _ => activeSpan136) n9809_0_0t6
private theorem n9809_0_0j7 : SpanFeatureComponent (atomOwner ⟨9809,by decide⟩) 136 (⟨17844017,26214400,by decide,by decide⟩ : ℚ) (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9809_0_0v (by simp) n9809_0_0t7
private theorem n9809_0_0j8 : SpanFeatureComponent (atomOwner ⟨9809,by decide⟩) 136 (⟨17844017,26214400,by decide,by decide⟩ : ℚ) (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9809_0_0v (by simp) n9809_0_0t8
private theorem n9809_0_0j9 : SpanFeatureComponent (atomOwner ⟨9809,by decide⟩) 136 (⟨17844017,26214400,by decide,by decide⟩ : ℚ) (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9809_0_0v (by simp) n9809_0_0t9
private theorem n9809_0_0j4 : SpanFeatureComponent (atomOwner ⟨9809,by decide⟩) 136 (⟨17844017,26214400,by decide,by decide⟩ : ℚ) (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9809_valid endpointValue9810_valid endpointPass9809_4
private theorem n9809_0_0j10 : SpanFeatureComponent (atomOwner ⟨9809,by decide⟩) 136 (⟨17844017,26214400,by decide,by decide⟩ : ℚ) (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9809_valid endpointValue9810_valid endpointPass9809_10
theorem atomReplay9809 : Numerics.SpanFeatureBounds (atomOwner ⟨9809,by decide⟩) (atomSpan ⟨9809,by decide⟩) (atomLeft ⟨9809,by decide⟩) (atomRight ⟨9809,by decide⟩) := by
  have hs : atomSpan ⟨9809,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9809,by decide⟩ = (⟨17844017,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9809,by decide⟩ = (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9809_0_0j0
  · exact n9809_0_0j1
  · exact n9809_0_0j2
  · exact n9809_0_0j3
  · exact n9809_0_0j4
  · exact n9809_0_0j5
  · exact n9809_0_0j6
  · exact n9809_0_0j7
  · exact n9809_0_0j8
  · exact n9809_0_0j9
  · exact n9809_0_0j10
private theorem n9810_0_0j0 : SpanFeatureComponent (atomOwner ⟨9810,by decide⟩) 136 (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9810_0_0v (by simp) n9810_0_0t0
private theorem n9810_0_0j1 : SpanFeatureComponent (atomOwner ⟨9810,by decide⟩) 136 (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9810_0_0v (by simp) n9810_0_0t1
private theorem n9810_0_0j2 : SpanFeatureComponent (atomOwner ⟨9810,by decide⟩) 136 (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9810_0_0v (by simp) n9810_0_0t2
private theorem n9810_0_0j3 : SpanFeatureComponent (atomOwner ⟨9810,by decide⟩) 136 (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9810_0_0v (by simp) n9810_0_0t3
private theorem n9810_0_0j5 : SpanFeatureComponent (atomOwner ⟨9810,by decide⟩) 136 (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9810_0_0v (by simp) n9810_0_0t5
private theorem n9810_0_0j6 : SpanFeatureComponent (atomOwner ⟨9810,by decide⟩) 136 (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9810_0_0v (fun _ => activeSpan136) n9810_0_0t6
private theorem n9810_0_0j7 : SpanFeatureComponent (atomOwner ⟨9810,by decide⟩) 136 (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9810_0_0v (by simp) n9810_0_0t7
private theorem n9810_0_0j8 : SpanFeatureComponent (atomOwner ⟨9810,by decide⟩) 136 (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9810_0_0v (by simp) n9810_0_0t8
private theorem n9810_0_0j9 : SpanFeatureComponent (atomOwner ⟨9810,by decide⟩) 136 (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9810_0_0v (by simp) n9810_0_0t9
private theorem n9810_0_0j4 : SpanFeatureComponent (atomOwner ⟨9810,by decide⟩) 136 (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9810_valid endpointValue9811_valid endpointPass9810_4
private theorem n9810_0_0j10 : SpanFeatureComponent (atomOwner ⟨9810,by decide⟩) 136 (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9810_valid endpointValue9811_valid endpointPass9810_10
theorem atomReplay9810 : Numerics.SpanFeatureBounds (atomOwner ⟨9810,by decide⟩) (atomSpan ⟨9810,by decide⟩) (atomLeft ⟨9810,by decide⟩) (atomRight ⟨9810,by decide⟩) := by
  have hs : atomSpan ⟨9810,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9810,by decide⟩ = (⟨30834779507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9810,by decide⟩ = (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9810_0_0j0
  · exact n9810_0_0j1
  · exact n9810_0_0j2
  · exact n9810_0_0j3
  · exact n9810_0_0j4
  · exact n9810_0_0j5
  · exact n9810_0_0j6
  · exact n9810_0_0j7
  · exact n9810_0_0j8
  · exact n9810_0_0j9
  · exact n9810_0_0j10
private theorem n9811_0_0j0 : SpanFeatureComponent (atomOwner ⟨9811,by decide⟩) 136 (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9811_0_0v (by simp) n9811_0_0t0
private theorem n9811_0_0j1 : SpanFeatureComponent (atomOwner ⟨9811,by decide⟩) 136 (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9811_0_0v (by simp) n9811_0_0t1
private theorem n9811_0_0j2 : SpanFeatureComponent (atomOwner ⟨9811,by decide⟩) 136 (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9811_0_0v (by simp) n9811_0_0t2
private theorem n9811_0_0j3 : SpanFeatureComponent (atomOwner ⟨9811,by decide⟩) 136 (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9811_0_0v (by simp) n9811_0_0t3
private theorem n9811_0_0j5 : SpanFeatureComponent (atomOwner ⟨9811,by decide⟩) 136 (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9811_0_0v (by simp) n9811_0_0t5
private theorem n9811_0_0j6 : SpanFeatureComponent (atomOwner ⟨9811,by decide⟩) 136 (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9811_0_0v (fun _ => activeSpan136) n9811_0_0t6
private theorem n9811_0_0j7 : SpanFeatureComponent (atomOwner ⟨9811,by decide⟩) 136 (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9811_0_0v (by simp) n9811_0_0t7
private theorem n9811_0_0j8 : SpanFeatureComponent (atomOwner ⟨9811,by decide⟩) 136 (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9811_0_0v (by simp) n9811_0_0t8
private theorem n9811_0_0j9 : SpanFeatureComponent (atomOwner ⟨9811,by decide⟩) 136 (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9811_0_0v (by simp) n9811_0_0t9
private theorem n9811_0_0j4 : SpanFeatureComponent (atomOwner ⟨9811,by decide⟩) 136 (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9811_valid endpointValue9812_valid endpointPass9811_4
private theorem n9811_0_0j10 : SpanFeatureComponent (atomOwner ⟨9811,by decide⟩) 136 (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9811_valid endpointValue9812_valid endpointPass9811_10
theorem atomReplay9811 : Numerics.SpanFeatureBounds (atomOwner ⟨9811,by decide⟩) (atomSpan ⟨9811,by decide⟩) (atomLeft ⟨9811,by decide⟩) (atomRight ⟨9811,by decide⟩) := by
  have hs : atomSpan ⟨9811,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9811,by decide⟩ = (⟨3854387357,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9811,by decide⟩ = (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9811_0_0j0
  · exact n9811_0_0j1
  · exact n9811_0_0j2
  · exact n9811_0_0j3
  · exact n9811_0_0j4
  · exact n9811_0_0j5
  · exact n9811_0_0j6
  · exact n9811_0_0j7
  · exact n9811_0_0j8
  · exact n9811_0_0j9
  · exact n9811_0_0j10
private theorem n9812_0_0j0 : SpanFeatureComponent (atomOwner ⟨9812,by decide⟩) 136 (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) (⟨60226057,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9812_0_0v (by simp) n9812_0_0t0
private theorem n9812_0_0j1 : SpanFeatureComponent (atomOwner ⟨9812,by decide⟩) 136 (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) (⟨60226057,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9812_0_0v (by simp) n9812_0_0t1
private theorem n9812_0_0j2 : SpanFeatureComponent (atomOwner ⟨9812,by decide⟩) 136 (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) (⟨60226057,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9812_0_0v (by simp) n9812_0_0t2
private theorem n9812_0_0j3 : SpanFeatureComponent (atomOwner ⟨9812,by decide⟩) 136 (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) (⟨60226057,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9812_0_0v (by simp) n9812_0_0t3
private theorem n9812_0_0j5 : SpanFeatureComponent (atomOwner ⟨9812,by decide⟩) 136 (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) (⟨60226057,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9812_0_0v (by simp) n9812_0_0t5
private theorem n9812_0_0j6 : SpanFeatureComponent (atomOwner ⟨9812,by decide⟩) 136 (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) (⟨60226057,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9812_0_0v (fun _ => activeSpan136) n9812_0_0t6
private theorem n9812_0_0j7 : SpanFeatureComponent (atomOwner ⟨9812,by decide⟩) 136 (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) (⟨60226057,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9812_0_0v (by simp) n9812_0_0t7
private theorem n9812_0_0j8 : SpanFeatureComponent (atomOwner ⟨9812,by decide⟩) 136 (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) (⟨60226057,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9812_0_0v (by simp) n9812_0_0t8
private theorem n9812_0_0j9 : SpanFeatureComponent (atomOwner ⟨9812,by decide⟩) 136 (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) (⟨60226057,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9812_0_0v (by simp) n9812_0_0t9
private theorem n9812_0_0j4 : SpanFeatureComponent (atomOwner ⟨9812,by decide⟩) 136 (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) (⟨60226057,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9812_valid endpointValue9813_valid endpointPass9812_4
private theorem n9812_0_0j10 : SpanFeatureComponent (atomOwner ⟨9812,by decide⟩) 136 (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) (⟨60226057,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9812_valid endpointValue9813_valid endpointPass9812_10
theorem atomReplay9812 : Numerics.SpanFeatureBounds (atomOwner ⟨9812,by decide⟩) (atomSpan ⟨9812,by decide⟩) (atomLeft ⟨9812,by decide⟩) (atomRight ⟨9812,by decide⟩) := by
  have hs : atomSpan ⟨9812,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9812,by decide⟩ = (⟨1142052571,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9812,by decide⟩ = (⟨60226057,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9812_0_0j0
  · exact n9812_0_0j1
  · exact n9812_0_0j2
  · exact n9812_0_0j3
  · exact n9812_0_0j4
  · exact n9812_0_0j5
  · exact n9812_0_0j6
  · exact n9812_0_0j7
  · exact n9812_0_0j8
  · exact n9812_0_0j9
  · exact n9812_0_0j10
private theorem n9813_0_0j0 : SpanFeatureComponent (atomOwner ⟨9813,by decide⟩) 136 (⟨60226057,88473600,by decide,by decide⟩ : ℚ) (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9813_0_0v (by simp) n9813_0_0t0
private theorem n9813_0_0j1 : SpanFeatureComponent (atomOwner ⟨9813,by decide⟩) 136 (⟨60226057,88473600,by decide,by decide⟩ : ℚ) (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9813_0_0v (by simp) n9813_0_0t1
private theorem n9813_0_0j2 : SpanFeatureComponent (atomOwner ⟨9813,by decide⟩) 136 (⟨60226057,88473600,by decide,by decide⟩ : ℚ) (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9813_0_0v (by simp) n9813_0_0t2
private theorem n9813_0_0j3 : SpanFeatureComponent (atomOwner ⟨9813,by decide⟩) 136 (⟨60226057,88473600,by decide,by decide⟩ : ℚ) (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9813_0_0v (by simp) n9813_0_0t3
private theorem n9813_0_0j5 : SpanFeatureComponent (atomOwner ⟨9813,by decide⟩) 136 (⟨60226057,88473600,by decide,by decide⟩ : ℚ) (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9813_0_0v (by simp) n9813_0_0t5
private theorem n9813_0_0j6 : SpanFeatureComponent (atomOwner ⟨9813,by decide⟩) 136 (⟨60226057,88473600,by decide,by decide⟩ : ℚ) (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9813_0_0v (fun _ => activeSpan136) n9813_0_0t6
private theorem n9813_0_0j7 : SpanFeatureComponent (atomOwner ⟨9813,by decide⟩) 136 (⟨60226057,88473600,by decide,by decide⟩ : ℚ) (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9813_0_0v (by simp) n9813_0_0t7
private theorem n9813_0_0j8 : SpanFeatureComponent (atomOwner ⟨9813,by decide⟩) 136 (⟨60226057,88473600,by decide,by decide⟩ : ℚ) (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9813_0_0v (by simp) n9813_0_0t8
private theorem n9813_0_0j9 : SpanFeatureComponent (atomOwner ⟨9813,by decide⟩) 136 (⟨60226057,88473600,by decide,by decide⟩ : ℚ) (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9813_0_0v (by simp) n9813_0_0t9
private theorem n9813_0_0j4 : SpanFeatureComponent (atomOwner ⟨9813,by decide⟩) 136 (⟨60226057,88473600,by decide,by decide⟩ : ℚ) (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9813_valid endpointValue9814_valid endpointPass9813_4
private theorem n9813_0_0j10 : SpanFeatureComponent (atomOwner ⟨9813,by decide⟩) 136 (⟨60226057,88473600,by decide,by decide⟩ : ℚ) (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9813_valid endpointValue9814_valid endpointPass9813_10
theorem atomReplay9813 : Numerics.SpanFeatureBounds (atomOwner ⟨9813,by decide⟩) (atomSpan ⟨9813,by decide⟩) (atomLeft ⟨9813,by decide⟩) (atomRight ⟨9813,by decide⟩) := by
  have hs : atomSpan ⟨9813,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9813,by decide⟩ = (⟨60226057,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9813,by decide⟩ = (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9813_0_0j0
  · exact n9813_0_0j1
  · exact n9813_0_0j2
  · exact n9813_0_0j3
  · exact n9813_0_0j4
  · exact n9813_0_0j5
  · exact n9813_0_0j6
  · exact n9813_0_0j7
  · exact n9813_0_0j8
  · exact n9813_0_0j9
  · exact n9813_0_0j10
private theorem n9814_0_0j0 : SpanFeatureComponent (atomOwner ⟨9814,by decide⟩) 136 (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) (⟨142761057,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9814_0_0v (by simp) n9814_0_0t0
private theorem n9814_0_0j1 : SpanFeatureComponent (atomOwner ⟨9814,by decide⟩) 136 (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) (⟨142761057,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9814_0_0v (by simp) n9814_0_0t1
private theorem n9814_0_0j2 : SpanFeatureComponent (atomOwner ⟨9814,by decide⟩) 136 (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) (⟨142761057,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9814_0_0v (by simp) n9814_0_0t2
private theorem n9814_0_0j3 : SpanFeatureComponent (atomOwner ⟨9814,by decide⟩) 136 (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) (⟨142761057,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9814_0_0v (by simp) n9814_0_0t3
private theorem n9814_0_0j5 : SpanFeatureComponent (atomOwner ⟨9814,by decide⟩) 136 (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) (⟨142761057,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9814_0_0v (by simp) n9814_0_0t5
private theorem n9814_0_0j6 : SpanFeatureComponent (atomOwner ⟨9814,by decide⟩) 136 (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) (⟨142761057,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9814_0_0v (fun _ => activeSpan136) n9814_0_0t6
private theorem n9814_0_0j7 : SpanFeatureComponent (atomOwner ⟨9814,by decide⟩) 136 (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) (⟨142761057,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9814_0_0v (by simp) n9814_0_0t7
private theorem n9814_0_0j8 : SpanFeatureComponent (atomOwner ⟨9814,by decide⟩) 136 (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) (⟨142761057,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9814_0_0v (by simp) n9814_0_0t8
private theorem n9814_0_0j9 : SpanFeatureComponent (atomOwner ⟨9814,by decide⟩) 136 (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) (⟨142761057,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9814_0_0v (by simp) n9814_0_0t9
private theorem n9814_0_0j4 : SpanFeatureComponent (atomOwner ⟨9814,by decide⟩) 136 (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) (⟨142761057,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9814_valid endpointValue9815_valid endpointPass9814_4
private theorem n9814_0_0j10 : SpanFeatureComponent (atomOwner ⟨9814,by decide⟩) 136 (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) (⟨142761057,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9814_valid endpointValue9815_valid endpointPass9814_10
theorem atomReplay9814 : Numerics.SpanFeatureBounds (atomOwner ⟨9814,by decide⟩) (atomSpan ⟨9814,by decide⟩) (atomLeft ⟨9814,by decide⟩) (atomRight ⟨9814,by decide⟩) := by
  have hs : atomSpan ⟨9814,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9814,by decide⟩ = (⟨30836064151,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9814,by decide⟩ = (⟨142761057,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9814_0_0j0
  · exact n9814_0_0j1
  · exact n9814_0_0j2
  · exact n9814_0_0j3
  · exact n9814_0_0j4
  · exact n9814_0_0j5
  · exact n9814_0_0j6
  · exact n9814_0_0j7
  · exact n9814_0_0j8
  · exact n9814_0_0j9
  · exact n9814_0_0j10
private theorem n9815_0_0j0 : SpanFeatureComponent (atomOwner ⟨9815,by decide⟩) 136 (⟨142761057,209715200,by decide,by decide⟩ : ℚ) (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9815_0_0v (by simp) n9815_0_0t0
private theorem n9815_0_0j1 : SpanFeatureComponent (atomOwner ⟨9815,by decide⟩) 136 (⟨142761057,209715200,by decide,by decide⟩ : ℚ) (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9815_0_0v (by simp) n9815_0_0t1
private theorem n9815_0_0j2 : SpanFeatureComponent (atomOwner ⟨9815,by decide⟩) 136 (⟨142761057,209715200,by decide,by decide⟩ : ℚ) (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9815_0_0v (by simp) n9815_0_0t2
private theorem n9815_0_0j3 : SpanFeatureComponent (atomOwner ⟨9815,by decide⟩) 136 (⟨142761057,209715200,by decide,by decide⟩ : ℚ) (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9815_0_0v (by simp) n9815_0_0t3
private theorem n9815_0_0j5 : SpanFeatureComponent (atomOwner ⟨9815,by decide⟩) 136 (⟨142761057,209715200,by decide,by decide⟩ : ℚ) (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9815_0_0v (by simp) n9815_0_0t5
private theorem n9815_0_0j6 : SpanFeatureComponent (atomOwner ⟨9815,by decide⟩) 136 (⟨142761057,209715200,by decide,by decide⟩ : ℚ) (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9815_0_0v (fun _ => activeSpan136) n9815_0_0t6
private theorem n9815_0_0j7 : SpanFeatureComponent (atomOwner ⟨9815,by decide⟩) 136 (⟨142761057,209715200,by decide,by decide⟩ : ℚ) (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9815_0_0v (by simp) n9815_0_0t7
private theorem n9815_0_0j8 : SpanFeatureComponent (atomOwner ⟨9815,by decide⟩) 136 (⟨142761057,209715200,by decide,by decide⟩ : ℚ) (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9815_0_0v (by simp) n9815_0_0t8
private theorem n9815_0_0j9 : SpanFeatureComponent (atomOwner ⟨9815,by decide⟩) 136 (⟨142761057,209715200,by decide,by decide⟩ : ℚ) (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9815_0_0v (by simp) n9815_0_0t9
private theorem n9815_0_0j4 : SpanFeatureComponent (atomOwner ⟨9815,by decide⟩) 136 (⟨142761057,209715200,by decide,by decide⟩ : ℚ) (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9815_valid endpointValue9816_valid endpointPass9815_4
private theorem n9815_0_0j10 : SpanFeatureComponent (atomOwner ⟨9815,by decide⟩) 136 (⟨142761057,209715200,by decide,by decide⟩ : ℚ) (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9815_valid endpointValue9816_valid endpointPass9815_10
theorem atomReplay9815 : Numerics.SpanFeatureBounds (atomOwner ⟨9815,by decide⟩) (atomSpan ⟨9815,by decide⟩) (atomLeft ⟨9815,by decide⟩) (atomRight ⟨9815,by decide⟩) := by
  have hs : atomSpan ⟨9815,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9815,by decide⟩ = (⟨142761057,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9815,by decide⟩ = (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9815_0_0j0
  · exact n9815_0_0j1
  · exact n9815_0_0j2
  · exact n9815_0_0j3
  · exact n9815_0_0j4
  · exact n9815_0_0j5
  · exact n9815_0_0j6
  · exact n9815_0_0j7
  · exact n9815_0_0j8
  · exact n9815_0_0j9
  · exact n9815_0_0j10
private theorem n9816_0_0j0 : SpanFeatureComponent (atomOwner ⟨9816,by decide⟩) 136 (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) (⟨481828753,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9816_0_0v (by simp) n9816_0_0t0
private theorem n9816_0_0j1 : SpanFeatureComponent (atomOwner ⟨9816,by decide⟩) 136 (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) (⟨481828753,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9816_0_0v (by simp) n9816_0_0t1
private theorem n9816_0_0j2 : SpanFeatureComponent (atomOwner ⟨9816,by decide⟩) 136 (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) (⟨481828753,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9816_0_0v (by simp) n9816_0_0t2
private theorem n9816_0_0j3 : SpanFeatureComponent (atomOwner ⟨9816,by decide⟩) 136 (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) (⟨481828753,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9816_0_0v (by simp) n9816_0_0t3
private theorem n9816_0_0j5 : SpanFeatureComponent (atomOwner ⟨9816,by decide⟩) 136 (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) (⟨481828753,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9816_0_0v (by simp) n9816_0_0t5
private theorem n9816_0_0j6 : SpanFeatureComponent (atomOwner ⟨9816,by decide⟩) 136 (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) (⟨481828753,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9816_0_0v (fun _ => activeSpan136) n9816_0_0t6
private theorem n9816_0_0j7 : SpanFeatureComponent (atomOwner ⟨9816,by decide⟩) 136 (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) (⟨481828753,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9816_0_0v (by simp) n9816_0_0t7
private theorem n9816_0_0j8 : SpanFeatureComponent (atomOwner ⟨9816,by decide⟩) 136 (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) (⟨481828753,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9816_0_0v (by simp) n9816_0_0t8
private theorem n9816_0_0j9 : SpanFeatureComponent (atomOwner ⟨9816,by decide⟩) 136 (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) (⟨481828753,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9816_0_0v (by simp) n9816_0_0t9
private theorem n9816_0_0j4 : SpanFeatureComponent (atomOwner ⟨9816,by decide⟩) 136 (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) (⟨481828753,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9816_valid endpointValue9817_valid endpointPass9816_4
private theorem n9816_0_0j10 : SpanFeatureComponent (atomOwner ⟨9816,by decide⟩) 136 (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) (⟨481828753,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9816_valid endpointValue9817_valid endpointPass9816_10
theorem atomReplay9816 : Numerics.SpanFeatureBounds (atomOwner ⟨9816,by decide⟩) (atomSpan ⟨9816,by decide⟩) (atomLeft ⟨9816,by decide⟩) (atomRight ⟨9816,by decide⟩) := by
  have hs : atomSpan ⟨9816,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9816,by decide⟩ = (⟨30836713661,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9816,by decide⟩ = (⟨481828753,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9816_0_0j0
  · exact n9816_0_0j1
  · exact n9816_0_0j2
  · exact n9816_0_0j3
  · exact n9816_0_0j4
  · exact n9816_0_0j5
  · exact n9816_0_0j6
  · exact n9816_0_0j7
  · exact n9816_0_0j8
  · exact n9816_0_0j9
  · exact n9816_0_0j10
private theorem n9817_0_0j0 : SpanFeatureComponent (atomOwner ⟨9817,by decide⟩) 136 (⟨481828753,707788800,by decide,by decide⟩ : ℚ) (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9817_0_0v (by simp) n9817_0_0t0
private theorem n9817_0_0j1 : SpanFeatureComponent (atomOwner ⟨9817,by decide⟩) 136 (⟨481828753,707788800,by decide,by decide⟩ : ℚ) (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9817_0_0v (by simp) n9817_0_0t1
private theorem n9817_0_0j2 : SpanFeatureComponent (atomOwner ⟨9817,by decide⟩) 136 (⟨481828753,707788800,by decide,by decide⟩ : ℚ) (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9817_0_0v (by simp) n9817_0_0t2
private theorem n9817_0_0j3 : SpanFeatureComponent (atomOwner ⟨9817,by decide⟩) 136 (⟨481828753,707788800,by decide,by decide⟩ : ℚ) (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9817_0_0v (by simp) n9817_0_0t3
private theorem n9817_0_0j5 : SpanFeatureComponent (atomOwner ⟨9817,by decide⟩) 136 (⟨481828753,707788800,by decide,by decide⟩ : ℚ) (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9817_0_0v (by simp) n9817_0_0t5
private theorem n9817_0_0j6 : SpanFeatureComponent (atomOwner ⟨9817,by decide⟩) 136 (⟨481828753,707788800,by decide,by decide⟩ : ℚ) (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9817_0_0v (fun _ => activeSpan136) n9817_0_0t6
private theorem n9817_0_0j7 : SpanFeatureComponent (atomOwner ⟨9817,by decide⟩) 136 (⟨481828753,707788800,by decide,by decide⟩ : ℚ) (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9817_0_0v (by simp) n9817_0_0t7
private theorem n9817_0_0j8 : SpanFeatureComponent (atomOwner ⟨9817,by decide⟩) 136 (⟨481828753,707788800,by decide,by decide⟩ : ℚ) (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9817_0_0v (by simp) n9817_0_0t8
private theorem n9817_0_0j9 : SpanFeatureComponent (atomOwner ⟨9817,by decide⟩) 136 (⟨481828753,707788800,by decide,by decide⟩ : ℚ) (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9817_0_0v (by simp) n9817_0_0t9
private theorem n9817_0_0j4 : SpanFeatureComponent (atomOwner ⟨9817,by decide⟩) 136 (⟨481828753,707788800,by decide,by decide⟩ : ℚ) (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9817_valid endpointValue9818_valid endpointPass9817_4
private theorem n9817_0_0j10 : SpanFeatureComponent (atomOwner ⟨9817,by decide⟩) 136 (⟨481828753,707788800,by decide,by decide⟩ : ℚ) (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9817_valid endpointValue9818_valid endpointPass9817_10
theorem atomReplay9817 : Numerics.SpanFeatureBounds (atomOwner ⟨9817,by decide⟩) (atomSpan ⟨9817,by decide⟩) (atomLeft ⟨9817,by decide⟩) (atomRight ⟨9817,by decide⟩) := by
  have hs : atomSpan ⟨9817,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9817,by decide⟩ = (⟨481828753,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9817,by decide⟩ = (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9817_0_0j0
  · exact n9817_0_0j1
  · exact n9817_0_0j2
  · exact n9817_0_0j3
  · exact n9817_0_0j4
  · exact n9817_0_0j5
  · exact n9817_0_0j6
  · exact n9817_0_0j7
  · exact n9817_0_0j8
  · exact n9817_0_0j9
  · exact n9817_0_0j10
private theorem n9818_0_0j0 : SpanFeatureComponent (atomOwner ⟨9818,by decide⟩) 136 (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9818_0_0v (by simp) n9818_0_0t0
private theorem n9818_0_0j1 : SpanFeatureComponent (atomOwner ⟨9818,by decide⟩) 136 (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9818_0_0v (by simp) n9818_0_0t1
private theorem n9818_0_0j2 : SpanFeatureComponent (atomOwner ⟨9818,by decide⟩) 136 (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9818_0_0v (by simp) n9818_0_0t2
private theorem n9818_0_0j3 : SpanFeatureComponent (atomOwner ⟨9818,by decide⟩) 136 (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9818_0_0v (by simp) n9818_0_0t3
private theorem n9818_0_0j5 : SpanFeatureComponent (atomOwner ⟨9818,by decide⟩) 136 (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9818_0_0v (by simp) n9818_0_0t5
private theorem n9818_0_0j6 : SpanFeatureComponent (atomOwner ⟨9818,by decide⟩) 136 (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9818_0_0v (fun _ => activeSpan136) n9818_0_0t6
private theorem n9818_0_0j7 : SpanFeatureComponent (atomOwner ⟨9818,by decide⟩) 136 (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9818_0_0v (by simp) n9818_0_0t7
private theorem n9818_0_0j8 : SpanFeatureComponent (atomOwner ⟨9818,by decide⟩) 136 (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9818_0_0v (by simp) n9818_0_0t8
private theorem n9818_0_0j9 : SpanFeatureComponent (atomOwner ⟨9818,by decide⟩) 136 (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9818_0_0v (by simp) n9818_0_0t9
private theorem n9818_0_0j4 : SpanFeatureComponent (atomOwner ⟨9818,by decide⟩) 136 (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9818_valid endpointValue9819_valid endpointPass9818_4
private theorem n9818_0_0j10 : SpanFeatureComponent (atomOwner ⟨9818,by decide⟩) 136 (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9818_valid endpointValue9819_valid endpointPass9818_10
theorem atomReplay9818 : Numerics.SpanFeatureBounds (atomOwner ⟨9818,by decide⟩) (atomSpan ⟨9818,by decide⟩) (atomLeft ⟨9818,by decide⟩) (atomRight ⟨9818,by decide⟩) := by
  have hs : atomSpan ⟨9818,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9818,by decide⟩ = (⟨1142124737,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9818,by decide⟩ = (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9818_0_0j0
  · exact n9818_0_0j1
  · exact n9818_0_0j2
  · exact n9818_0_0j3
  · exact n9818_0_0j4
  · exact n9818_0_0j5
  · exact n9818_0_0j6
  · exact n9818_0_0j7
  · exact n9818_0_0j8
  · exact n9818_0_0j9
  · exact n9818_0_0j10
private theorem n9819_0_0j0 : SpanFeatureComponent (atomOwner ⟨9819,by decide⟩) 136 (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9819_0_0v (by simp) n9819_0_0t0
private theorem n9819_0_0j1 : SpanFeatureComponent (atomOwner ⟨9819,by decide⟩) 136 (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9819_0_0v (by simp) n9819_0_0t1
private theorem n9819_0_0j2 : SpanFeatureComponent (atomOwner ⟨9819,by decide⟩) 136 (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9819_0_0v (by simp) n9819_0_0t2
private theorem n9819_0_0j3 : SpanFeatureComponent (atomOwner ⟨9819,by decide⟩) 136 (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9819_0_0v (by simp) n9819_0_0t3
private theorem n9819_0_0j5 : SpanFeatureComponent (atomOwner ⟨9819,by decide⟩) 136 (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9819_0_0v (by simp) n9819_0_0t5
private theorem n9819_0_0j6 : SpanFeatureComponent (atomOwner ⟨9819,by decide⟩) 136 (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9819_0_0v (fun _ => activeSpan136) n9819_0_0t6
private theorem n9819_0_0j7 : SpanFeatureComponent (atomOwner ⟨9819,by decide⟩) 136 (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9819_0_0v (by simp) n9819_0_0t7
private theorem n9819_0_0j8 : SpanFeatureComponent (atomOwner ⟨9819,by decide⟩) 136 (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9819_0_0v (by simp) n9819_0_0t8
private theorem n9819_0_0j9 : SpanFeatureComponent (atomOwner ⟨9819,by decide⟩) 136 (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9819_0_0v (by simp) n9819_0_0t9
private theorem n9819_0_0j4 : SpanFeatureComponent (atomOwner ⟨9819,by decide⟩) 136 (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9819_valid endpointValue9820_valid endpointPass9819_4
private theorem n9819_0_0j10 : SpanFeatureComponent (atomOwner ⟨9819,by decide⟩) 136 (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9819_valid endpointValue9820_valid endpointPass9819_10
theorem atomReplay9819 : Numerics.SpanFeatureBounds (atomOwner ⟨9819,by decide⟩) (atomSpan ⟨9819,by decide⟩) (atomLeft ⟨9819,by decide⟩) (atomRight ⟨9819,by decide⟩) := by
  have hs : atomSpan ⟨9819,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9819,by decide⟩ = (⟨3854712097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9819,by decide⟩ = (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9819_0_0j0
  · exact n9819_0_0j1
  · exact n9819_0_0j2
  · exact n9819_0_0j3
  · exact n9819_0_0j4
  · exact n9819_0_0j5
  · exact n9819_0_0j6
  · exact n9819_0_0j7
  · exact n9819_0_0j8
  · exact n9819_0_0j9
  · exact n9819_0_0j10
private theorem n9820_0_0j0 : SpanFeatureComponent (atomOwner ⟨9820,by decide⟩) 136 (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) (⟨4357,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9820_0_0v (by simp) n9820_0_0t0
private theorem n9820_0_0j1 : SpanFeatureComponent (atomOwner ⟨9820,by decide⟩) 136 (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) (⟨4357,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9820_0_0v (by simp) n9820_0_0t1
private theorem n9820_0_0j2 : SpanFeatureComponent (atomOwner ⟨9820,by decide⟩) 136 (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) (⟨4357,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9820_0_0v (by simp) n9820_0_0t2
private theorem n9820_0_0j3 : SpanFeatureComponent (atomOwner ⟨9820,by decide⟩) 136 (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) (⟨4357,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9820_0_0v (by simp) n9820_0_0t3
private theorem n9820_0_0j5 : SpanFeatureComponent (atomOwner ⟨9820,by decide⟩) 136 (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) (⟨4357,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9820_0_0v (by simp) n9820_0_0t5
private theorem n9820_0_0j6 : SpanFeatureComponent (atomOwner ⟨9820,by decide⟩) 136 (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) (⟨4357,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9820_0_0v (fun _ => activeSpan136) n9820_0_0t6
private theorem n9820_0_0j7 : SpanFeatureComponent (atomOwner ⟨9820,by decide⟩) 136 (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) (⟨4357,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9820_0_0v (by simp) n9820_0_0t7
private theorem n9820_0_0j8 : SpanFeatureComponent (atomOwner ⟨9820,by decide⟩) 136 (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) (⟨4357,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9820_0_0v (by simp) n9820_0_0t8
private theorem n9820_0_0j9 : SpanFeatureComponent (atomOwner ⟨9820,by decide⟩) 136 (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) (⟨4357,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9820_0_0v (by simp) n9820_0_0t9
private theorem n9820_0_0j4 : SpanFeatureComponent (atomOwner ⟨9820,by decide⟩) 136 (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) (⟨4357,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9820_valid endpointValue9821_valid endpointPass9820_4
private theorem n9820_0_0j10 : SpanFeatureComponent (atomOwner ⟨9820,by decide⟩) 136 (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) (⟨4357,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9820_valid endpointValue9821_valid endpointPass9820_10
theorem atomReplay9820 : Numerics.SpanFeatureBounds (atomOwner ⟨9820,by decide⟩) (atomSpan ⟨9820,by decide⟩) (atomLeft ⟨9820,by decide⟩) (atomRight ⟨9820,by decide⟩) := by
  have hs : atomSpan ⟨9820,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9820,by decide⟩ = (⟨30838026817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9820,by decide⟩ = (⟨4357,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9820_0_0j0
  · exact n9820_0_0j1
  · exact n9820_0_0j2
  · exact n9820_0_0j3
  · exact n9820_0_0j4
  · exact n9820_0_0j5
  · exact n9820_0_0j6
  · exact n9820_0_0j7
  · exact n9820_0_0j8
  · exact n9820_0_0j9
  · exact n9820_0_0j10
private theorem n9821_0_0j0 : SpanFeatureComponent (atomOwner ⟨9821,by decide⟩) 136 (⟨4357,6400,by decide,by decide⟩ : ℚ) (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9821_0_0v (by simp) n9821_0_0t0
private theorem n9821_0_0j1 : SpanFeatureComponent (atomOwner ⟨9821,by decide⟩) 136 (⟨4357,6400,by decide,by decide⟩ : ℚ) (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9821_0_0v (by simp) n9821_0_0t1
private theorem n9821_0_0j2 : SpanFeatureComponent (atomOwner ⟨9821,by decide⟩) 136 (⟨4357,6400,by decide,by decide⟩ : ℚ) (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9821_0_0v (by simp) n9821_0_0t2
private theorem n9821_0_0j3 : SpanFeatureComponent (atomOwner ⟨9821,by decide⟩) 136 (⟨4357,6400,by decide,by decide⟩ : ℚ) (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9821_0_0v (by simp) n9821_0_0t3
private theorem n9821_0_0j5 : SpanFeatureComponent (atomOwner ⟨9821,by decide⟩) 136 (⟨4357,6400,by decide,by decide⟩ : ℚ) (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9821_0_0v (by simp) n9821_0_0t5
private theorem n9821_0_0j6 : SpanFeatureComponent (atomOwner ⟨9821,by decide⟩) 136 (⟨4357,6400,by decide,by decide⟩ : ℚ) (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9821_0_0v (fun _ => activeSpan136) n9821_0_0t6
private theorem n9821_0_0j7 : SpanFeatureComponent (atomOwner ⟨9821,by decide⟩) 136 (⟨4357,6400,by decide,by decide⟩ : ℚ) (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9821_0_0v (by simp) n9821_0_0t7
private theorem n9821_0_0j8 : SpanFeatureComponent (atomOwner ⟨9821,by decide⟩) 136 (⟨4357,6400,by decide,by decide⟩ : ℚ) (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9821_0_0v (by simp) n9821_0_0t8
private theorem n9821_0_0j9 : SpanFeatureComponent (atomOwner ⟨9821,by decide⟩) 136 (⟨4357,6400,by decide,by decide⟩ : ℚ) (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9821_0_0v (by simp) n9821_0_0t9
private theorem n9821_0_0j4 : SpanFeatureComponent (atomOwner ⟨9821,by decide⟩) 136 (⟨4357,6400,by decide,by decide⟩ : ℚ) (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9821_valid endpointValue9822_valid endpointPass9821_4
private theorem n9821_0_0j10 : SpanFeatureComponent (atomOwner ⟨9821,by decide⟩) 136 (⟨4357,6400,by decide,by decide⟩ : ℚ) (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9821_valid endpointValue9822_valid endpointPass9821_10
theorem atomReplay9821 : Numerics.SpanFeatureBounds (atomOwner ⟨9821,by decide⟩) (atomSpan ⟨9821,by decide⟩) (atomLeft ⟨9821,by decide⟩) (atomRight ⟨9821,by decide⟩) := by
  have hs : atomSpan ⟨9821,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9821,by decide⟩ = (⟨4357,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9821,by decide⟩ = (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9821_0_0j0
  · exact n9821_0_0j1
  · exact n9821_0_0j2
  · exact n9821_0_0j3
  · exact n9821_0_0j4
  · exact n9821_0_0j5
  · exact n9821_0_0j6
  · exact n9821_0_0j7
  · exact n9821_0_0j8
  · exact n9821_0_0j9
  · exact n9821_0_0j10
private theorem n9822_0_0j0 : SpanFeatureComponent (atomOwner ⟨9822,by decide⟩) 136 (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9822_0_0v (by simp) n9822_0_0t0
private theorem n9822_0_0j1 : SpanFeatureComponent (atomOwner ⟨9822,by decide⟩) 136 (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9822_0_0v (by simp) n9822_0_0t1
private theorem n9822_0_0j2 : SpanFeatureComponent (atomOwner ⟨9822,by decide⟩) 136 (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9822_0_0v (by simp) n9822_0_0t2
private theorem n9822_0_0j3 : SpanFeatureComponent (atomOwner ⟨9822,by decide⟩) 136 (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9822_0_0v (by simp) n9822_0_0t3
private theorem n9822_0_0j5 : SpanFeatureComponent (atomOwner ⟨9822,by decide⟩) 136 (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9822_0_0v (by simp) n9822_0_0t5
private theorem n9822_0_0j6 : SpanFeatureComponent (atomOwner ⟨9822,by decide⟩) 136 (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9822_0_0v (fun _ => activeSpan136) n9822_0_0t6
private theorem n9822_0_0j7 : SpanFeatureComponent (atomOwner ⟨9822,by decide⟩) 136 (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9822_0_0v (by simp) n9822_0_0t7
private theorem n9822_0_0j8 : SpanFeatureComponent (atomOwner ⟨9822,by decide⟩) 136 (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9822_0_0v (by simp) n9822_0_0t8
private theorem n9822_0_0j9 : SpanFeatureComponent (atomOwner ⟨9822,by decide⟩) 136 (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9822_0_0v (by simp) n9822_0_0t9
private theorem n9822_0_0j4 : SpanFeatureComponent (atomOwner ⟨9822,by decide⟩) 136 (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9822_valid endpointValue9823_valid endpointPass9822_4
private theorem n9822_0_0j10 : SpanFeatureComponent (atomOwner ⟨9822,by decide⟩) 136 (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9822_valid endpointValue9823_valid endpointPass9822_10
theorem atomReplay9822 : Numerics.SpanFeatureBounds (atomOwner ⟨9822,by decide⟩) (atomSpan ⟨9822,by decide⟩) (atomLeft ⟨9822,by decide⟩) (atomRight ⟨9822,by decide⟩) := by
  have hs : atomSpan ⟨9822,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9822,by decide⟩ = (⟨30838690367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9822,by decide⟩ = (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9822_0_0j0
  · exact n9822_0_0j1
  · exact n9822_0_0j2
  · exact n9822_0_0j3
  · exact n9822_0_0j4
  · exact n9822_0_0j5
  · exact n9822_0_0j6
  · exact n9822_0_0j7
  · exact n9822_0_0j8
  · exact n9822_0_0j9
  · exact n9822_0_0j10
private theorem n9823_0_0j0 : SpanFeatureComponent (atomOwner ⟨9823,by decide⟩) 136 (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9823_0_0v (by simp) n9823_0_0t0
private theorem n9823_0_0j1 : SpanFeatureComponent (atomOwner ⟨9823,by decide⟩) 136 (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9823_0_0v (by simp) n9823_0_0t1
private theorem n9823_0_0j2 : SpanFeatureComponent (atomOwner ⟨9823,by decide⟩) 136 (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9823_0_0v (by simp) n9823_0_0t2
private theorem n9823_0_0j3 : SpanFeatureComponent (atomOwner ⟨9823,by decide⟩) 136 (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9823_0_0v (by simp) n9823_0_0t3
private theorem n9823_0_0j5 : SpanFeatureComponent (atomOwner ⟨9823,by decide⟩) 136 (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9823_0_0v (by simp) n9823_0_0t5
private theorem n9823_0_0j6 : SpanFeatureComponent (atomOwner ⟨9823,by decide⟩) 136 (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9823_0_0v (fun _ => activeSpan136) n9823_0_0t6
private theorem n9823_0_0j7 : SpanFeatureComponent (atomOwner ⟨9823,by decide⟩) 136 (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9823_0_0v (by simp) n9823_0_0t7
private theorem n9823_0_0j8 : SpanFeatureComponent (atomOwner ⟨9823,by decide⟩) 136 (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9823_0_0v (by simp) n9823_0_0t8
private theorem n9823_0_0j9 : SpanFeatureComponent (atomOwner ⟨9823,by decide⟩) 136 (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9823_0_0v (by simp) n9823_0_0t9
private theorem n9823_0_0j4 : SpanFeatureComponent (atomOwner ⟨9823,by decide⟩) 136 (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9823_valid endpointValue9824_valid endpointPass9823_4
private theorem n9823_0_0j10 : SpanFeatureComponent (atomOwner ⟨9823,by decide⟩) 136 (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9823_valid endpointValue9824_valid endpointPass9823_10
theorem atomReplay9823 : Numerics.SpanFeatureBounds (atomOwner ⟨9823,by decide⟩) (atomSpan ⟨9823,by decide⟩) (atomLeft ⟨9823,by decide⟩) (atomRight ⟨9823,by decide⟩) := by
  have hs : atomSpan ⟨9823,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9823,by decide⟩ = (⟨3854877983,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9823,by decide⟩ = (⟨1142198463,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9823_0_0j0
  · exact n9823_0_0j1
  · exact n9823_0_0j2
  · exact n9823_0_0j3
  · exact n9823_0_0j4
  · exact n9823_0_0j5
  · exact n9823_0_0j6
  · exact n9823_0_0j7
  · exact n9823_0_0j8
  · exact n9823_0_0j9
  · exact n9823_0_0j10

theorem replayPart306 : CoversIndices AtomReplayed 9792 9824 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9792 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9792
  · intro h
    exact atomReplay9793
  · intro h
    exact atomReplay9794
  · intro h
    exact atomReplay9795
  · intro h
    exact atomReplay9796
  · intro h
    exact atomReplay9797
  · intro h
    exact atomReplay9798
  · intro h
    exact atomReplay9799
  · intro h
    exact atomReplay9800
  · intro h
    exact atomReplay9801
  · intro h
    exact atomReplay9802
  · intro h
    exact atomReplay9803
  · intro h
    exact atomReplay9804
  · intro h
    exact atomReplay9805
  · intro h
    exact atomReplay9806
  · intro h
    exact atomReplay9807
  · intro h
    exact atomReplay9808
  · intro h
    exact atomReplay9809
  · intro h
    exact atomReplay9810
  · intro h
    exact atomReplay9811
  · intro h
    exact atomReplay9812
  · intro h
    exact atomReplay9813
  · intro h
    exact atomReplay9814
  · intro h
    exact atomReplay9815
  · intro h
    exact atomReplay9816
  · intro h
    exact atomReplay9817
  · intro h
    exact atomReplay9818
  · intro h
    exact atomReplay9819
  · intro h
    exact atomReplay9820
  · intro h
    exact atomReplay9821
  · intro h
    exact atomReplay9822
  · intro h
    exact atomReplay9823
end Frankl.CertificateFeature
