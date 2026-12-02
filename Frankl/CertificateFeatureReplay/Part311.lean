import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part311
import Frankl.CertificateFeatureReplay.Part309
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9952_0_0j0 : SpanFeatureComponent (atomOwner ⟨9952,by decide⟩) 136 (⟨60335191,88473600,by decide,by decide⟩ : ℚ) (⟨143020761,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9952_0_0v (by simp) n9952_0_0t0
private theorem n9952_0_0j1 : SpanFeatureComponent (atomOwner ⟨9952,by decide⟩) 136 (⟨60335191,88473600,by decide,by decide⟩ : ℚ) (⟨143020761,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9952_0_0v (by simp) n9952_0_0t1
private theorem n9952_0_0j2 : SpanFeatureComponent (atomOwner ⟨9952,by decide⟩) 136 (⟨60335191,88473600,by decide,by decide⟩ : ℚ) (⟨143020761,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9952_0_0v (by simp) n9952_0_0t2
private theorem n9952_0_0j3 : SpanFeatureComponent (atomOwner ⟨9952,by decide⟩) 136 (⟨60335191,88473600,by decide,by decide⟩ : ℚ) (⟨143020761,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9952_0_0v (by simp) n9952_0_0t3
private theorem n9952_0_0j5 : SpanFeatureComponent (atomOwner ⟨9952,by decide⟩) 136 (⟨60335191,88473600,by decide,by decide⟩ : ℚ) (⟨143020761,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9952_0_0v (by simp) n9952_0_0t5
private theorem n9952_0_0j6 : SpanFeatureComponent (atomOwner ⟨9952,by decide⟩) 136 (⟨60335191,88473600,by decide,by decide⟩ : ℚ) (⟨143020761,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9952_0_0v (fun _ => activeSpan136) n9952_0_0t6
private theorem n9952_0_0j7 : SpanFeatureComponent (atomOwner ⟨9952,by decide⟩) 136 (⟨60335191,88473600,by decide,by decide⟩ : ℚ) (⟨143020761,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9952_0_0v (by simp) n9952_0_0t7
private theorem n9952_0_0j8 : SpanFeatureComponent (atomOwner ⟨9952,by decide⟩) 136 (⟨60335191,88473600,by decide,by decide⟩ : ℚ) (⟨143020761,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9952_0_0v (by simp) n9952_0_0t8
private theorem n9952_0_0j9 : SpanFeatureComponent (atomOwner ⟨9952,by decide⟩) 136 (⟨60335191,88473600,by decide,by decide⟩ : ℚ) (⟨143020761,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9952_0_0v (by simp) n9952_0_0t9
private theorem n9952_0_0j4 : SpanFeatureComponent (atomOwner ⟨9952,by decide⟩) 136 (⟨60335191,88473600,by decide,by decide⟩ : ℚ) (⟨143020761,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9952_valid endpointValue9953_valid endpointPass9952_4
private theorem n9952_0_0j10 : SpanFeatureComponent (atomOwner ⟨9952,by decide⟩) 136 (⟨60335191,88473600,by decide,by decide⟩ : ℚ) (⟨143020761,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9952_valid endpointValue9953_valid endpointPass9952_10
theorem atomReplay9952 : Numerics.SpanFeatureBounds (atomOwner ⟨9952,by decide⟩) (atomSpan ⟨9952,by decide⟩) (atomLeft ⟨9952,by decide⟩) (atomRight ⟨9952,by decide⟩) := by
  have hs : atomSpan ⟨9952,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9952,by decide⟩ = (⟨60335191,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9952,by decide⟩ = (⟨143020761,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9952_0_0j0
  · exact n9952_0_0j1
  · exact n9952_0_0j2
  · exact n9952_0_0j3
  · exact n9952_0_0j4
  · exact n9952_0_0j5
  · exact n9952_0_0j6
  · exact n9952_0_0j7
  · exact n9952_0_0j8
  · exact n9952_0_0j9
  · exact n9952_0_0j10
private theorem n9953_0_0j0 : SpanFeatureComponent (atomOwner ⟨9953,by decide⟩) 136 (⟨143020761,209715200,by decide,by decide⟩ : ℚ) (⟨482708629,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9953_0_0v (by simp) n9953_0_0t0
private theorem n9953_0_0j1 : SpanFeatureComponent (atomOwner ⟨9953,by decide⟩) 136 (⟨143020761,209715200,by decide,by decide⟩ : ℚ) (⟨482708629,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9953_0_0v (by simp) n9953_0_0t1
private theorem n9953_0_0j2 : SpanFeatureComponent (atomOwner ⟨9953,by decide⟩) 136 (⟨143020761,209715200,by decide,by decide⟩ : ℚ) (⟨482708629,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9953_0_0v (by simp) n9953_0_0t2
private theorem n9953_0_0j3 : SpanFeatureComponent (atomOwner ⟨9953,by decide⟩) 136 (⟨143020761,209715200,by decide,by decide⟩ : ℚ) (⟨482708629,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9953_0_0v (by simp) n9953_0_0t3
private theorem n9953_0_0j5 : SpanFeatureComponent (atomOwner ⟨9953,by decide⟩) 136 (⟨143020761,209715200,by decide,by decide⟩ : ℚ) (⟨482708629,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9953_0_0v (by simp) n9953_0_0t5
private theorem n9953_0_0j6 : SpanFeatureComponent (atomOwner ⟨9953,by decide⟩) 136 (⟨143020761,209715200,by decide,by decide⟩ : ℚ) (⟨482708629,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9953_0_0v (fun _ => activeSpan136) n9953_0_0t6
private theorem n9953_0_0j7 : SpanFeatureComponent (atomOwner ⟨9953,by decide⟩) 136 (⟨143020761,209715200,by decide,by decide⟩ : ℚ) (⟨482708629,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9953_0_0v (by simp) n9953_0_0t7
private theorem n9953_0_0j8 : SpanFeatureComponent (atomOwner ⟨9953,by decide⟩) 136 (⟨143020761,209715200,by decide,by decide⟩ : ℚ) (⟨482708629,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9953_0_0v (by simp) n9953_0_0t8
private theorem n9953_0_0j9 : SpanFeatureComponent (atomOwner ⟨9953,by decide⟩) 136 (⟨143020761,209715200,by decide,by decide⟩ : ℚ) (⟨482708629,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9953_0_0v (by simp) n9953_0_0t9
private theorem n9953_0_0j4 : SpanFeatureComponent (atomOwner ⟨9953,by decide⟩) 136 (⟨143020761,209715200,by decide,by decide⟩ : ℚ) (⟨482708629,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9953_valid endpointValue9954_valid endpointPass9953_4
private theorem n9953_0_0j10 : SpanFeatureComponent (atomOwner ⟨9953,by decide⟩) 136 (⟨143020761,209715200,by decide,by decide⟩ : ℚ) (⟨482708629,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9953_valid endpointValue9954_valid endpointPass9953_10
theorem atomReplay9953 : Numerics.SpanFeatureBounds (atomOwner ⟨9953,by decide⟩) (atomSpan ⟨9953,by decide⟩) (atomLeft ⟨9953,by decide⟩) (atomRight ⟨9953,by decide⟩) := by
  have hs : atomSpan ⟨9953,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9953,by decide⟩ = (⟨143020761,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9953,by decide⟩ = (⟨482708629,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9953_0_0j0
  · exact n9953_0_0j1
  · exact n9953_0_0j2
  · exact n9953_0_0j3
  · exact n9953_0_0j4
  · exact n9953_0_0j5
  · exact n9953_0_0j6
  · exact n9953_0_0j7
  · exact n9953_0_0j8
  · exact n9953_0_0j9
  · exact n9953_0_0j10
private theorem n9954_0_0j0 : SpanFeatureComponent (atomOwner ⟨9954,by decide⟩) 136 (⟨482708629,707788800,by decide,by decide⟩ : ℚ) (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9954_0_0v (by simp) n9954_0_0t0
private theorem n9954_0_0j1 : SpanFeatureComponent (atomOwner ⟨9954,by decide⟩) 136 (⟨482708629,707788800,by decide,by decide⟩ : ℚ) (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9954_0_0v (by simp) n9954_0_0t1
private theorem n9954_0_0j2 : SpanFeatureComponent (atomOwner ⟨9954,by decide⟩) 136 (⟨482708629,707788800,by decide,by decide⟩ : ℚ) (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9954_0_0v (by simp) n9954_0_0t2
private theorem n9954_0_0j3 : SpanFeatureComponent (atomOwner ⟨9954,by decide⟩) 136 (⟨482708629,707788800,by decide,by decide⟩ : ℚ) (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9954_0_0v (by simp) n9954_0_0t3
private theorem n9954_0_0j5 : SpanFeatureComponent (atomOwner ⟨9954,by decide⟩) 136 (⟨482708629,707788800,by decide,by decide⟩ : ℚ) (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9954_0_0v (by simp) n9954_0_0t5
private theorem n9954_0_0j6 : SpanFeatureComponent (atomOwner ⟨9954,by decide⟩) 136 (⟨482708629,707788800,by decide,by decide⟩ : ℚ) (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9954_0_0v (fun _ => activeSpan136) n9954_0_0t6
private theorem n9954_0_0j7 : SpanFeatureComponent (atomOwner ⟨9954,by decide⟩) 136 (⟨482708629,707788800,by decide,by decide⟩ : ℚ) (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9954_0_0v (by simp) n9954_0_0t7
private theorem n9954_0_0j8 : SpanFeatureComponent (atomOwner ⟨9954,by decide⟩) 136 (⟨482708629,707788800,by decide,by decide⟩ : ℚ) (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9954_0_0v (by simp) n9954_0_0t8
private theorem n9954_0_0j9 : SpanFeatureComponent (atomOwner ⟨9954,by decide⟩) 136 (⟨482708629,707788800,by decide,by decide⟩ : ℚ) (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9954_0_0v (by simp) n9954_0_0t9
private theorem n9954_0_0j4 : SpanFeatureComponent (atomOwner ⟨9954,by decide⟩) 136 (⟨482708629,707788800,by decide,by decide⟩ : ℚ) (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9954_valid endpointValue9955_valid endpointPass9954_4
private theorem n9954_0_0j10 : SpanFeatureComponent (atomOwner ⟨9954,by decide⟩) 136 (⟨482708629,707788800,by decide,by decide⟩ : ℚ) (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9954_valid endpointValue9955_valid endpointPass9954_10
theorem atomReplay9954 : Numerics.SpanFeatureBounds (atomOwner ⟨9954,by decide⟩) (atomSpan ⟨9954,by decide⟩) (atomLeft ⟨9954,by decide⟩) (atomRight ⟨9954,by decide⟩) := by
  have hs : atomSpan ⟨9954,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9954,by decide⟩ = (⟨482708629,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9954,by decide⟩ = (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9954_0_0j0
  · exact n9954_0_0j1
  · exact n9954_0_0j2
  · exact n9954_0_0j3
  · exact n9954_0_0j4
  · exact n9954_0_0j5
  · exact n9954_0_0j6
  · exact n9954_0_0j7
  · exact n9954_0_0j8
  · exact n9954_0_0j9
  · exact n9954_0_0j10
private theorem n9955_0_0j0 : SpanFeatureComponent (atomOwner ⟨9955,by decide⟩) 136 (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) (⟨279361,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9955_0_0v (by simp) n9955_0_0t0
private theorem n9955_0_0j1 : SpanFeatureComponent (atomOwner ⟨9955,by decide⟩) 136 (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) (⟨279361,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9955_0_0v (by simp) n9955_0_0t1
private theorem n9955_0_0j2 : SpanFeatureComponent (atomOwner ⟨9955,by decide⟩) 136 (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) (⟨279361,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9955_0_0v (by simp) n9955_0_0t2
private theorem n9955_0_0j3 : SpanFeatureComponent (atomOwner ⟨9955,by decide⟩) 136 (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) (⟨279361,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9955_0_0v (by simp) n9955_0_0t3
private theorem n9955_0_0j5 : SpanFeatureComponent (atomOwner ⟨9955,by decide⟩) 136 (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) (⟨279361,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9955_0_0v (by simp) n9955_0_0t5
private theorem n9955_0_0j6 : SpanFeatureComponent (atomOwner ⟨9955,by decide⟩) 136 (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) (⟨279361,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9955_0_0v (fun _ => activeSpan136) n9955_0_0t6
private theorem n9955_0_0j7 : SpanFeatureComponent (atomOwner ⟨9955,by decide⟩) 136 (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) (⟨279361,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9955_0_0v (by simp) n9955_0_0t7
private theorem n9955_0_0j8 : SpanFeatureComponent (atomOwner ⟨9955,by decide⟩) 136 (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) (⟨279361,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9955_0_0v (by simp) n9955_0_0t8
private theorem n9955_0_0j9 : SpanFeatureComponent (atomOwner ⟨9955,by decide⟩) 136 (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) (⟨279361,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9955_0_0v (by simp) n9955_0_0t9
private theorem n9955_0_0j4 : SpanFeatureComponent (atomOwner ⟨9955,by decide⟩) 136 (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) (⟨279361,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9955_valid endpointValue9956_valid endpointPass9955_4
private theorem n9955_0_0j10 : SpanFeatureComponent (atomOwner ⟨9955,by decide⟩) 136 (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) (⟨279361,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9955_valid endpointValue9956_valid endpointPass9955_10
theorem atomReplay9955 : Numerics.SpanFeatureBounds (atomOwner ⟨9955,by decide⟩) (atomSpan ⟨9955,by decide⟩) (atomLeft ⟨9955,by decide⟩) (atomRight ⟨9955,by decide⟩) := by
  have hs : atomSpan ⟨9955,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9955,by decide⟩ = (⟨3861777673,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9955,by decide⟩ = (⟨279361,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9955_0_0j0
  · exact n9955_0_0j1
  · exact n9955_0_0j2
  · exact n9955_0_0j3
  · exact n9955_0_0j4
  · exact n9955_0_0j5
  · exact n9955_0_0j6
  · exact n9955_0_0j7
  · exact n9955_0_0j8
  · exact n9955_0_0j9
  · exact n9955_0_0j10
private theorem n9956_0_0j0 : SpanFeatureComponent (atomOwner ⟨9956,by decide⟩) 136 (⟨279361,409600,by decide,by decide⟩ : ℚ) (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9956_0_0v (by simp) n9956_0_0t0
private theorem n9956_0_0j1 : SpanFeatureComponent (atomOwner ⟨9956,by decide⟩) 136 (⟨279361,409600,by decide,by decide⟩ : ℚ) (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9956_0_0v (by simp) n9956_0_0t1
private theorem n9956_0_0j2 : SpanFeatureComponent (atomOwner ⟨9956,by decide⟩) 136 (⟨279361,409600,by decide,by decide⟩ : ℚ) (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9956_0_0v (by simp) n9956_0_0t2
private theorem n9956_0_0j3 : SpanFeatureComponent (atomOwner ⟨9956,by decide⟩) 136 (⟨279361,409600,by decide,by decide⟩ : ℚ) (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9956_0_0v (by simp) n9956_0_0t3
private theorem n9956_0_0j5 : SpanFeatureComponent (atomOwner ⟨9956,by decide⟩) 136 (⟨279361,409600,by decide,by decide⟩ : ℚ) (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9956_0_0v (by simp) n9956_0_0t5
private theorem n9956_0_0j6 : SpanFeatureComponent (atomOwner ⟨9956,by decide⟩) 136 (⟨279361,409600,by decide,by decide⟩ : ℚ) (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9956_0_0v (fun _ => activeSpan136) n9956_0_0t6
private theorem n9956_0_0j7 : SpanFeatureComponent (atomOwner ⟨9956,by decide⟩) 136 (⟨279361,409600,by decide,by decide⟩ : ℚ) (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9956_0_0v (by simp) n9956_0_0t7
private theorem n9956_0_0j8 : SpanFeatureComponent (atomOwner ⟨9956,by decide⟩) 136 (⟨279361,409600,by decide,by decide⟩ : ℚ) (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9956_0_0v (by simp) n9956_0_0t8
private theorem n9956_0_0j9 : SpanFeatureComponent (atomOwner ⟨9956,by decide⟩) 136 (⟨279361,409600,by decide,by decide⟩ : ℚ) (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9956_0_0v (by simp) n9956_0_0t9
private theorem n9956_0_0j4 : SpanFeatureComponent (atomOwner ⟨9956,by decide⟩) 136 (⟨279361,409600,by decide,by decide⟩ : ℚ) (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9956_valid endpointValue9957_valid endpointPass9956_4
private theorem n9956_0_0j10 : SpanFeatureComponent (atomOwner ⟨9956,by decide⟩) 136 (⟨279361,409600,by decide,by decide⟩ : ℚ) (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9956_valid endpointValue9957_valid endpointPass9956_10
theorem atomReplay9956 : Numerics.SpanFeatureBounds (atomOwner ⟨9956,by decide⟩) (atomSpan ⟨9956,by decide⟩) (atomLeft ⟨9956,by decide⟩) (atomRight ⟨9956,by decide⟩) := by
  have hs : atomSpan ⟨9956,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9956,by decide⟩ = (⟨279361,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9956,by decide⟩ = (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9956_0_0j0
  · exact n9956_0_0j1
  · exact n9956_0_0j2
  · exact n9956_0_0j3
  · exact n9956_0_0j4
  · exact n9956_0_0j5
  · exact n9956_0_0j6
  · exact n9956_0_0j7
  · exact n9956_0_0j8
  · exact n9956_0_0j9
  · exact n9956_0_0j10
private theorem n9957_0_0j0 : SpanFeatureComponent (atomOwner ⟨9957,by decide⟩) 136 (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) (⟨482763059,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9957_0_0v (by simp) n9957_0_0t0
private theorem n9957_0_0j1 : SpanFeatureComponent (atomOwner ⟨9957,by decide⟩) 136 (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) (⟨482763059,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9957_0_0v (by simp) n9957_0_0t1
private theorem n9957_0_0j2 : SpanFeatureComponent (atomOwner ⟨9957,by decide⟩) 136 (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) (⟨482763059,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9957_0_0v (by simp) n9957_0_0t2
private theorem n9957_0_0j3 : SpanFeatureComponent (atomOwner ⟨9957,by decide⟩) 136 (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) (⟨482763059,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9957_0_0v (by simp) n9957_0_0t3
private theorem n9957_0_0j5 : SpanFeatureComponent (atomOwner ⟨9957,by decide⟩) 136 (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) (⟨482763059,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9957_0_0v (by simp) n9957_0_0t5
private theorem n9957_0_0j6 : SpanFeatureComponent (atomOwner ⟨9957,by decide⟩) 136 (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) (⟨482763059,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9957_0_0v (fun _ => activeSpan136) n9957_0_0t6
private theorem n9957_0_0j7 : SpanFeatureComponent (atomOwner ⟨9957,by decide⟩) 136 (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) (⟨482763059,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9957_0_0v (by simp) n9957_0_0t7
private theorem n9957_0_0j8 : SpanFeatureComponent (atomOwner ⟨9957,by decide⟩) 136 (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) (⟨482763059,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9957_0_0v (by simp) n9957_0_0t8
private theorem n9957_0_0j9 : SpanFeatureComponent (atomOwner ⟨9957,by decide⟩) 136 (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) (⟨482763059,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9957_0_0v (by simp) n9957_0_0t9
private theorem n9957_0_0j4 : SpanFeatureComponent (atomOwner ⟨9957,by decide⟩) 136 (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) (⟨482763059,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9957_valid endpointValue9958_valid endpointPass9957_4
private theorem n9957_0_0j10 : SpanFeatureComponent (atomOwner ⟨9957,by decide⟩) 136 (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) (⟨482763059,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9957_valid endpointValue9958_valid endpointPass9957_10
theorem atomReplay9957 : Numerics.SpanFeatureBounds (atomOwner ⟨9957,by decide⟩) (atomSpan ⟨9957,by decide⟩) (atomLeft ⟨9957,by decide⟩) (atomRight ⟨9957,by decide⟩) := by
  have hs : atomSpan ⟨9957,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9957,by decide⟩ = (⟨3861995399,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9957,by decide⟩ = (⟨482763059,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9957_0_0j0
  · exact n9957_0_0j1
  · exact n9957_0_0j2
  · exact n9957_0_0j3
  · exact n9957_0_0j4
  · exact n9957_0_0j5
  · exact n9957_0_0j6
  · exact n9957_0_0j7
  · exact n9957_0_0j8
  · exact n9957_0_0j9
  · exact n9957_0_0j10
private theorem n9958_0_0j0 : SpanFeatureComponent (atomOwner ⟨9958,by decide⟩) 136 (⟨482763059,707788800,by decide,by decide⟩ : ℚ) (⟨143044951,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9958_0_0v (by simp) n9958_0_0t0
private theorem n9958_0_0j1 : SpanFeatureComponent (atomOwner ⟨9958,by decide⟩) 136 (⟨482763059,707788800,by decide,by decide⟩ : ℚ) (⟨143044951,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9958_0_0v (by simp) n9958_0_0t1
private theorem n9958_0_0j2 : SpanFeatureComponent (atomOwner ⟨9958,by decide⟩) 136 (⟨482763059,707788800,by decide,by decide⟩ : ℚ) (⟨143044951,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9958_0_0v (by simp) n9958_0_0t2
private theorem n9958_0_0j3 : SpanFeatureComponent (atomOwner ⟨9958,by decide⟩) 136 (⟨482763059,707788800,by decide,by decide⟩ : ℚ) (⟨143044951,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9958_0_0v (by simp) n9958_0_0t3
private theorem n9958_0_0j5 : SpanFeatureComponent (atomOwner ⟨9958,by decide⟩) 136 (⟨482763059,707788800,by decide,by decide⟩ : ℚ) (⟨143044951,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9958_0_0v (by simp) n9958_0_0t5
private theorem n9958_0_0j6 : SpanFeatureComponent (atomOwner ⟨9958,by decide⟩) 136 (⟨482763059,707788800,by decide,by decide⟩ : ℚ) (⟨143044951,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9958_0_0v (fun _ => activeSpan136) n9958_0_0t6
private theorem n9958_0_0j7 : SpanFeatureComponent (atomOwner ⟨9958,by decide⟩) 136 (⟨482763059,707788800,by decide,by decide⟩ : ℚ) (⟨143044951,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9958_0_0v (by simp) n9958_0_0t7
private theorem n9958_0_0j8 : SpanFeatureComponent (atomOwner ⟨9958,by decide⟩) 136 (⟨482763059,707788800,by decide,by decide⟩ : ℚ) (⟨143044951,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9958_0_0v (by simp) n9958_0_0t8
private theorem n9958_0_0j9 : SpanFeatureComponent (atomOwner ⟨9958,by decide⟩) 136 (⟨482763059,707788800,by decide,by decide⟩ : ℚ) (⟨143044951,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9958_0_0v (by simp) n9958_0_0t9
private theorem n9958_0_0j4 : SpanFeatureComponent (atomOwner ⟨9958,by decide⟩) 136 (⟨482763059,707788800,by decide,by decide⟩ : ℚ) (⟨143044951,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9958_valid endpointValue9959_valid endpointPass9958_4
private theorem n9958_0_0j10 : SpanFeatureComponent (atomOwner ⟨9958,by decide⟩) 136 (⟨482763059,707788800,by decide,by decide⟩ : ℚ) (⟨143044951,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9958_valid endpointValue9959_valid endpointPass9958_10
theorem atomReplay9958 : Numerics.SpanFeatureBounds (atomOwner ⟨9958,by decide⟩) (atomSpan ⟨9958,by decide⟩) (atomLeft ⟨9958,by decide⟩) (atomRight ⟨9958,by decide⟩) := by
  have hs : atomSpan ⟨9958,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9958,by decide⟩ = (⟨482763059,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9958,by decide⟩ = (⟨143044951,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9958_0_0j0
  · exact n9958_0_0j1
  · exact n9958_0_0j2
  · exact n9958_0_0j3
  · exact n9958_0_0j4
  · exact n9958_0_0j5
  · exact n9958_0_0j6
  · exact n9958_0_0j7
  · exact n9958_0_0j8
  · exact n9958_0_0j9
  · exact n9958_0_0j10
private theorem n9959_0_0j0 : SpanFeatureComponent (atomOwner ⟨9959,by decide⟩) 136 (⟨143044951,209715200,by decide,by decide⟩ : ℚ) (⟨60348797,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9959_0_0v (by simp) n9959_0_0t0
private theorem n9959_0_0j1 : SpanFeatureComponent (atomOwner ⟨9959,by decide⟩) 136 (⟨143044951,209715200,by decide,by decide⟩ : ℚ) (⟨60348797,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9959_0_0v (by simp) n9959_0_0t1
private theorem n9959_0_0j2 : SpanFeatureComponent (atomOwner ⟨9959,by decide⟩) 136 (⟨143044951,209715200,by decide,by decide⟩ : ℚ) (⟨60348797,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9959_0_0v (by simp) n9959_0_0t2
private theorem n9959_0_0j3 : SpanFeatureComponent (atomOwner ⟨9959,by decide⟩) 136 (⟨143044951,209715200,by decide,by decide⟩ : ℚ) (⟨60348797,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9959_0_0v (by simp) n9959_0_0t3
private theorem n9959_0_0j5 : SpanFeatureComponent (atomOwner ⟨9959,by decide⟩) 136 (⟨143044951,209715200,by decide,by decide⟩ : ℚ) (⟨60348797,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9959_0_0v (by simp) n9959_0_0t5
private theorem n9959_0_0j6 : SpanFeatureComponent (atomOwner ⟨9959,by decide⟩) 136 (⟨143044951,209715200,by decide,by decide⟩ : ℚ) (⟨60348797,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9959_0_0v (fun _ => activeSpan136) n9959_0_0t6
private theorem n9959_0_0j7 : SpanFeatureComponent (atomOwner ⟨9959,by decide⟩) 136 (⟨143044951,209715200,by decide,by decide⟩ : ℚ) (⟨60348797,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9959_0_0v (by simp) n9959_0_0t7
private theorem n9959_0_0j8 : SpanFeatureComponent (atomOwner ⟨9959,by decide⟩) 136 (⟨143044951,209715200,by decide,by decide⟩ : ℚ) (⟨60348797,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9959_0_0v (by simp) n9959_0_0t8
private theorem n9959_0_0j9 : SpanFeatureComponent (atomOwner ⟨9959,by decide⟩) 136 (⟨143044951,209715200,by decide,by decide⟩ : ℚ) (⟨60348797,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9959_0_0v (by simp) n9959_0_0t9
private theorem n9959_0_0j4 : SpanFeatureComponent (atomOwner ⟨9959,by decide⟩) 136 (⟨143044951,209715200,by decide,by decide⟩ : ℚ) (⟨60348797,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9959_valid endpointValue9960_valid endpointPass9959_4
private theorem n9959_0_0j10 : SpanFeatureComponent (atomOwner ⟨9959,by decide⟩) 136 (⟨143044951,209715200,by decide,by decide⟩ : ℚ) (⟨60348797,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9959_valid endpointValue9960_valid endpointPass9959_10
theorem atomReplay9959 : Numerics.SpanFeatureBounds (atomOwner ⟨9959,by decide⟩) (atomSpan ⟨9959,by decide⟩) (atomLeft ⟨9959,by decide⟩) (atomRight ⟨9959,by decide⟩) := by
  have hs : atomSpan ⟨9959,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9959,by decide⟩ = (⟨143044951,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9959,by decide⟩ = (⟨60348797,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9959_0_0j0
  · exact n9959_0_0j1
  · exact n9959_0_0j2
  · exact n9959_0_0j3
  · exact n9959_0_0j4
  · exact n9959_0_0j5
  · exact n9959_0_0j6
  · exact n9959_0_0j7
  · exact n9959_0_0j8
  · exact n9959_0_0j9
  · exact n9959_0_0j10
private theorem n9960_0_0j0 : SpanFeatureComponent (atomOwner ⟨9960,by decide⟩) 136 (⟨60348797,88473600,by decide,by decide⟩ : ℚ) (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9960_0_0v (by simp) n9960_0_0t0
private theorem n9960_0_0j1 : SpanFeatureComponent (atomOwner ⟨9960,by decide⟩) 136 (⟨60348797,88473600,by decide,by decide⟩ : ℚ) (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9960_0_0v (by simp) n9960_0_0t1
private theorem n9960_0_0j2 : SpanFeatureComponent (atomOwner ⟨9960,by decide⟩) 136 (⟨60348797,88473600,by decide,by decide⟩ : ℚ) (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9960_0_0v (by simp) n9960_0_0t2
private theorem n9960_0_0j3 : SpanFeatureComponent (atomOwner ⟨9960,by decide⟩) 136 (⟨60348797,88473600,by decide,by decide⟩ : ℚ) (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9960_0_0v (by simp) n9960_0_0t3
private theorem n9960_0_0j5 : SpanFeatureComponent (atomOwner ⟨9960,by decide⟩) 136 (⟨60348797,88473600,by decide,by decide⟩ : ℚ) (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9960_0_0v (by simp) n9960_0_0t5
private theorem n9960_0_0j6 : SpanFeatureComponent (atomOwner ⟨9960,by decide⟩) 136 (⟨60348797,88473600,by decide,by decide⟩ : ℚ) (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9960_0_0v (fun _ => activeSpan136) n9960_0_0t6
private theorem n9960_0_0j7 : SpanFeatureComponent (atomOwner ⟨9960,by decide⟩) 136 (⟨60348797,88473600,by decide,by decide⟩ : ℚ) (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9960_0_0v (by simp) n9960_0_0t7
private theorem n9960_0_0j8 : SpanFeatureComponent (atomOwner ⟨9960,by decide⟩) 136 (⟨60348797,88473600,by decide,by decide⟩ : ℚ) (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9960_0_0v (by simp) n9960_0_0t8
private theorem n9960_0_0j9 : SpanFeatureComponent (atomOwner ⟨9960,by decide⟩) 136 (⟨60348797,88473600,by decide,by decide⟩ : ℚ) (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9960_0_0v (by simp) n9960_0_0t9
private theorem n9960_0_0j4 : SpanFeatureComponent (atomOwner ⟨9960,by decide⟩) 136 (⟨60348797,88473600,by decide,by decide⟩ : ℚ) (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9960_valid endpointValue9961_valid endpointPass9960_4
private theorem n9960_0_0j10 : SpanFeatureComponent (atomOwner ⟨9960,by decide⟩) 136 (⟨60348797,88473600,by decide,by decide⟩ : ℚ) (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9960_valid endpointValue9961_valid endpointPass9960_10
theorem atomReplay9960 : Numerics.SpanFeatureBounds (atomOwner ⟨9960,by decide⟩) (atomSpan ⟨9960,by decide⟩) (atomLeft ⟨9960,by decide⟩) (atomRight ⟨9960,by decide⟩) := by
  have hs : atomSpan ⟨9960,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9960,by decide⟩ = (⟨60348797,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9960,by decide⟩ = (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9960_0_0j0
  · exact n9960_0_0j1
  · exact n9960_0_0j2
  · exact n9960_0_0j3
  · exact n9960_0_0j4
  · exact n9960_0_0j5
  · exact n9960_0_0j6
  · exact n9960_0_0j7
  · exact n9960_0_0j8
  · exact n9960_0_0j9
  · exact n9960_0_0j10
private theorem n9961_0_0j0 : SpanFeatureComponent (atomOwner ⟨9961,by decide⟩) 136 (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) (⟨17882139,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9961_0_0v (by simp) n9961_0_0t0
private theorem n9961_0_0j1 : SpanFeatureComponent (atomOwner ⟨9961,by decide⟩) 136 (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) (⟨17882139,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9961_0_0v (by simp) n9961_0_0t1
private theorem n9961_0_0j2 : SpanFeatureComponent (atomOwner ⟨9961,by decide⟩) 136 (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) (⟨17882139,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9961_0_0v (by simp) n9961_0_0t2
private theorem n9961_0_0j3 : SpanFeatureComponent (atomOwner ⟨9961,by decide⟩) 136 (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) (⟨17882139,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9961_0_0v (by simp) n9961_0_0t3
private theorem n9961_0_0j5 : SpanFeatureComponent (atomOwner ⟨9961,by decide⟩) 136 (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) (⟨17882139,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9961_0_0v (by simp) n9961_0_0t5
private theorem n9961_0_0j6 : SpanFeatureComponent (atomOwner ⟨9961,by decide⟩) 136 (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) (⟨17882139,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9961_0_0v (fun _ => activeSpan136) n9961_0_0t6
private theorem n9961_0_0j7 : SpanFeatureComponent (atomOwner ⟨9961,by decide⟩) 136 (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) (⟨17882139,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9961_0_0v (by simp) n9961_0_0t7
private theorem n9961_0_0j8 : SpanFeatureComponent (atomOwner ⟨9961,by decide⟩) 136 (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) (⟨17882139,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9961_0_0v (by simp) n9961_0_0t8
private theorem n9961_0_0j9 : SpanFeatureComponent (atomOwner ⟨9961,by decide⟩) 136 (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) (⟨17882139,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9961_0_0v (by simp) n9961_0_0t9
private theorem n9961_0_0j4 : SpanFeatureComponent (atomOwner ⟨9961,by decide⟩) 136 (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) (⟨17882139,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9961_valid endpointValue9962_valid endpointPass9961_4
private theorem n9961_0_0j10 : SpanFeatureComponent (atomOwner ⟨9961,by decide⟩) 136 (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) (⟨17882139,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9961_valid endpointValue9962_valid endpointPass9961_10
theorem atomReplay9961 : Numerics.SpanFeatureBounds (atomOwner ⟨9961,by decide⟩) (atomSpan ⟨9961,by decide⟩) (atomLeft ⟨9961,by decide⟩) (atomRight ⟨9961,by decide⟩) := by
  have hs : atomSpan ⟨9961,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9961,by decide⟩ = (⟨3862432459,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9961,by decide⟩ = (⟨17882139,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9961_0_0j0
  · exact n9961_0_0j1
  · exact n9961_0_0j2
  · exact n9961_0_0j3
  · exact n9961_0_0j4
  · exact n9961_0_0j5
  · exact n9961_0_0j6
  · exact n9961_0_0j7
  · exact n9961_0_0j8
  · exact n9961_0_0j9
  · exact n9961_0_0j10
private theorem n9962_0_0j0 : SpanFeatureComponent (atomOwner ⟨9962,by decide⟩) 136 (⟨17882139,26214400,by decide,by decide⟩ : ℚ) (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9962_0_0v (by simp) n9962_0_0t0
private theorem n9962_0_0j1 : SpanFeatureComponent (atomOwner ⟨9962,by decide⟩) 136 (⟨17882139,26214400,by decide,by decide⟩ : ℚ) (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9962_0_0v (by simp) n9962_0_0t1
private theorem n9962_0_0j2 : SpanFeatureComponent (atomOwner ⟨9962,by decide⟩) 136 (⟨17882139,26214400,by decide,by decide⟩ : ℚ) (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9962_0_0v (by simp) n9962_0_0t2
private theorem n9962_0_0j3 : SpanFeatureComponent (atomOwner ⟨9962,by decide⟩) 136 (⟨17882139,26214400,by decide,by decide⟩ : ℚ) (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9962_0_0v (by simp) n9962_0_0t3
private theorem n9962_0_0j5 : SpanFeatureComponent (atomOwner ⟨9962,by decide⟩) 136 (⟨17882139,26214400,by decide,by decide⟩ : ℚ) (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9962_0_0v (by simp) n9962_0_0t5
private theorem n9962_0_0j6 : SpanFeatureComponent (atomOwner ⟨9962,by decide⟩) 136 (⟨17882139,26214400,by decide,by decide⟩ : ℚ) (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9962_0_0v (fun _ => activeSpan136) n9962_0_0t6
private theorem n9962_0_0j7 : SpanFeatureComponent (atomOwner ⟨9962,by decide⟩) 136 (⟨17882139,26214400,by decide,by decide⟩ : ℚ) (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9962_0_0v (by simp) n9962_0_0t7
private theorem n9962_0_0j8 : SpanFeatureComponent (atomOwner ⟨9962,by decide⟩) 136 (⟨17882139,26214400,by decide,by decide⟩ : ℚ) (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9962_0_0v (by simp) n9962_0_0t8
private theorem n9962_0_0j9 : SpanFeatureComponent (atomOwner ⟨9962,by decide⟩) 136 (⟨17882139,26214400,by decide,by decide⟩ : ℚ) (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9962_0_0v (by simp) n9962_0_0t9
private theorem n9962_0_0j4 : SpanFeatureComponent (atomOwner ⟨9962,by decide⟩) 136 (⟨17882139,26214400,by decide,by decide⟩ : ℚ) (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9962_valid endpointValue9963_valid endpointPass9962_4
private theorem n9962_0_0j10 : SpanFeatureComponent (atomOwner ⟨9962,by decide⟩) 136 (⟨17882139,26214400,by decide,by decide⟩ : ℚ) (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9962_valid endpointValue9963_valid endpointPass9962_10
theorem atomReplay9962 : Numerics.SpanFeatureBounds (atomOwner ⟨9962,by decide⟩) (atomSpan ⟨9962,by decide⟩) (atomLeft ⟨9962,by decide⟩) (atomRight ⟨9962,by decide⟩) := by
  have hs : atomSpan ⟨9962,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9962,by decide⟩ = (⟨17882139,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9962,by decide⟩ = (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9962_0_0j0
  · exact n9962_0_0j1
  · exact n9962_0_0j2
  · exact n9962_0_0j3
  · exact n9962_0_0j4
  · exact n9962_0_0j5
  · exact n9962_0_0j6
  · exact n9962_0_0j7
  · exact n9962_0_0j8
  · exact n9962_0_0j9
  · exact n9962_0_0j10
private theorem n9963_0_0j0 : SpanFeatureComponent (atomOwner ⟨9963,by decide⟩) 136 (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) (⟨943057,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9963_0_0v (by simp) n9963_0_0t0
private theorem n9963_0_0j1 : SpanFeatureComponent (atomOwner ⟨9963,by decide⟩) 136 (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) (⟨943057,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9963_0_0v (by simp) n9963_0_0t1
private theorem n9963_0_0j2 : SpanFeatureComponent (atomOwner ⟨9963,by decide⟩) 136 (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) (⟨943057,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9963_0_0v (by simp) n9963_0_0t2
private theorem n9963_0_0j3 : SpanFeatureComponent (atomOwner ⟨9963,by decide⟩) 136 (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) (⟨943057,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9963_0_0v (by simp) n9963_0_0t3
private theorem n9963_0_0j5 : SpanFeatureComponent (atomOwner ⟨9963,by decide⟩) 136 (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) (⟨943057,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9963_0_0v (by simp) n9963_0_0t5
private theorem n9963_0_0j6 : SpanFeatureComponent (atomOwner ⟨9963,by decide⟩) 136 (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) (⟨943057,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9963_0_0v (fun _ => activeSpan136) n9963_0_0t6
private theorem n9963_0_0j7 : SpanFeatureComponent (atomOwner ⟨9963,by decide⟩) 136 (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) (⟨943057,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9963_0_0v (by simp) n9963_0_0t7
private theorem n9963_0_0j8 : SpanFeatureComponent (atomOwner ⟨9963,by decide⟩) 136 (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) (⟨943057,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9963_0_0v (by simp) n9963_0_0t8
private theorem n9963_0_0j9 : SpanFeatureComponent (atomOwner ⟨9963,by decide⟩) 136 (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) (⟨943057,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9963_0_0v (by simp) n9963_0_0t9
private theorem n9963_0_0j4 : SpanFeatureComponent (atomOwner ⟨9963,by decide⟩) 136 (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) (⟨943057,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9963_valid endpointValue9964_valid endpointPass9963_4
private theorem n9963_0_0j10 : SpanFeatureComponent (atomOwner ⟨9963,by decide⟩) 136 (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) (⟨943057,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9963_valid endpointValue9964_valid endpointPass9963_10
theorem atomReplay9963 : Numerics.SpanFeatureBounds (atomOwner ⟨9963,by decide⟩) (atomSpan ⟨9963,by decide⟩) (atomLeft ⟨9963,by decide⟩) (atomRight ⟨9963,by decide⟩) := by
  have hs : atomSpan ⟨9963,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9963,by decide⟩ = (⟨3862651697,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9963,by decide⟩ = (⟨943057,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9963_0_0j0
  · exact n9963_0_0j1
  · exact n9963_0_0j2
  · exact n9963_0_0j3
  · exact n9963_0_0j4
  · exact n9963_0_0j5
  · exact n9963_0_0j6
  · exact n9963_0_0j7
  · exact n9963_0_0j8
  · exact n9963_0_0j9
  · exact n9963_0_0j10
private theorem n9964_0_0j0 : SpanFeatureComponent (atomOwner ⟨9964,by decide⟩) 136 (⟨943057,1382400,by decide,by decide⟩ : ℚ) (⟨143069309,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9964_0_0v (by simp) n9964_0_0t0
private theorem n9964_0_0j1 : SpanFeatureComponent (atomOwner ⟨9964,by decide⟩) 136 (⟨943057,1382400,by decide,by decide⟩ : ℚ) (⟨143069309,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9964_0_0v (by simp) n9964_0_0t1
private theorem n9964_0_0j2 : SpanFeatureComponent (atomOwner ⟨9964,by decide⟩) 136 (⟨943057,1382400,by decide,by decide⟩ : ℚ) (⟨143069309,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9964_0_0v (by simp) n9964_0_0t2
private theorem n9964_0_0j3 : SpanFeatureComponent (atomOwner ⟨9964,by decide⟩) 136 (⟨943057,1382400,by decide,by decide⟩ : ℚ) (⟨143069309,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9964_0_0v (by simp) n9964_0_0t3
private theorem n9964_0_0j5 : SpanFeatureComponent (atomOwner ⟨9964,by decide⟩) 136 (⟨943057,1382400,by decide,by decide⟩ : ℚ) (⟨143069309,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9964_0_0v (by simp) n9964_0_0t5
private theorem n9964_0_0j6 : SpanFeatureComponent (atomOwner ⟨9964,by decide⟩) 136 (⟨943057,1382400,by decide,by decide⟩ : ℚ) (⟨143069309,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9964_0_0v (fun _ => activeSpan136) n9964_0_0t6
private theorem n9964_0_0j7 : SpanFeatureComponent (atomOwner ⟨9964,by decide⟩) 136 (⟨943057,1382400,by decide,by decide⟩ : ℚ) (⟨143069309,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9964_0_0v (by simp) n9964_0_0t7
private theorem n9964_0_0j8 : SpanFeatureComponent (atomOwner ⟨9964,by decide⟩) 136 (⟨943057,1382400,by decide,by decide⟩ : ℚ) (⟨143069309,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9964_0_0v (by simp) n9964_0_0t8
private theorem n9964_0_0j9 : SpanFeatureComponent (atomOwner ⟨9964,by decide⟩) 136 (⟨943057,1382400,by decide,by decide⟩ : ℚ) (⟨143069309,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9964_0_0v (by simp) n9964_0_0t9
private theorem n9964_0_0j4 : SpanFeatureComponent (atomOwner ⟨9964,by decide⟩) 136 (⟨943057,1382400,by decide,by decide⟩ : ℚ) (⟨143069309,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9964_valid endpointValue9965_valid endpointPass9964_4
private theorem n9964_0_0j10 : SpanFeatureComponent (atomOwner ⟨9964,by decide⟩) 136 (⟨943057,1382400,by decide,by decide⟩ : ℚ) (⟨143069309,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9964_valid endpointValue9965_valid endpointPass9964_10
theorem atomReplay9964 : Numerics.SpanFeatureBounds (atomOwner ⟨9964,by decide⟩) (atomSpan ⟨9964,by decide⟩) (atomLeft ⟨9964,by decide⟩) (atomRight ⟨9964,by decide⟩) := by
  have hs : atomSpan ⟨9964,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9964,by decide⟩ = (⟨943057,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9964,by decide⟩ = (⟨143069309,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9964_0_0j0
  · exact n9964_0_0j1
  · exact n9964_0_0j2
  · exact n9964_0_0j3
  · exact n9964_0_0j4
  · exact n9964_0_0j5
  · exact n9964_0_0j6
  · exact n9964_0_0j7
  · exact n9964_0_0j8
  · exact n9964_0_0j9
  · exact n9964_0_0j10
private theorem n9965_0_0j0 : SpanFeatureComponent (atomOwner ⟨9965,by decide⟩) 136 (⟨143069309,209715200,by decide,by decide⟩ : ℚ) (⟨482872663,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9965_0_0v (by simp) n9965_0_0t0
private theorem n9965_0_0j1 : SpanFeatureComponent (atomOwner ⟨9965,by decide⟩) 136 (⟨143069309,209715200,by decide,by decide⟩ : ℚ) (⟨482872663,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9965_0_0v (by simp) n9965_0_0t1
private theorem n9965_0_0j2 : SpanFeatureComponent (atomOwner ⟨9965,by decide⟩) 136 (⟨143069309,209715200,by decide,by decide⟩ : ℚ) (⟨482872663,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9965_0_0v (by simp) n9965_0_0t2
private theorem n9965_0_0j3 : SpanFeatureComponent (atomOwner ⟨9965,by decide⟩) 136 (⟨143069309,209715200,by decide,by decide⟩ : ℚ) (⟨482872663,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9965_0_0v (by simp) n9965_0_0t3
private theorem n9965_0_0j5 : SpanFeatureComponent (atomOwner ⟨9965,by decide⟩) 136 (⟨143069309,209715200,by decide,by decide⟩ : ℚ) (⟨482872663,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9965_0_0v (by simp) n9965_0_0t5
private theorem n9965_0_0j6 : SpanFeatureComponent (atomOwner ⟨9965,by decide⟩) 136 (⟨143069309,209715200,by decide,by decide⟩ : ℚ) (⟨482872663,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9965_0_0v (fun _ => activeSpan136) n9965_0_0t6
private theorem n9965_0_0j7 : SpanFeatureComponent (atomOwner ⟨9965,by decide⟩) 136 (⟨143069309,209715200,by decide,by decide⟩ : ℚ) (⟨482872663,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9965_0_0v (by simp) n9965_0_0t7
private theorem n9965_0_0j8 : SpanFeatureComponent (atomOwner ⟨9965,by decide⟩) 136 (⟨143069309,209715200,by decide,by decide⟩ : ℚ) (⟨482872663,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9965_0_0v (by simp) n9965_0_0t8
private theorem n9965_0_0j9 : SpanFeatureComponent (atomOwner ⟨9965,by decide⟩) 136 (⟨143069309,209715200,by decide,by decide⟩ : ℚ) (⟨482872663,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9965_0_0v (by simp) n9965_0_0t9
private theorem n9965_0_0j4 : SpanFeatureComponent (atomOwner ⟨9965,by decide⟩) 136 (⟨143069309,209715200,by decide,by decide⟩ : ℚ) (⟨482872663,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9965_valid endpointValue9966_valid endpointPass9965_4
private theorem n9965_0_0j10 : SpanFeatureComponent (atomOwner ⟨9965,by decide⟩) 136 (⟨143069309,209715200,by decide,by decide⟩ : ℚ) (⟨482872663,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9965_valid endpointValue9966_valid endpointPass9965_10
theorem atomReplay9965 : Numerics.SpanFeatureBounds (atomOwner ⟨9965,by decide⟩) (atomSpan ⟨9965,by decide⟩) (atomLeft ⟨9965,by decide⟩) (atomRight ⟨9965,by decide⟩) := by
  have hs : atomSpan ⟨9965,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9965,by decide⟩ = (⟨143069309,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9965,by decide⟩ = (⟨482872663,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9965_0_0j0
  · exact n9965_0_0j1
  · exact n9965_0_0j2
  · exact n9965_0_0j3
  · exact n9965_0_0j4
  · exact n9965_0_0j5
  · exact n9965_0_0j6
  · exact n9965_0_0j7
  · exact n9965_0_0j8
  · exact n9965_0_0j9
  · exact n9965_0_0j10
private theorem n9966_0_0j0 : SpanFeatureComponent (atomOwner ⟨9966,by decide⟩) 136 (⟨482872663,707788800,by decide,by decide⟩ : ℚ) (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9966_0_0v (by simp) n9966_0_0t0
private theorem n9966_0_0j1 : SpanFeatureComponent (atomOwner ⟨9966,by decide⟩) 136 (⟨482872663,707788800,by decide,by decide⟩ : ℚ) (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9966_0_0v (by simp) n9966_0_0t1
private theorem n9966_0_0j2 : SpanFeatureComponent (atomOwner ⟨9966,by decide⟩) 136 (⟨482872663,707788800,by decide,by decide⟩ : ℚ) (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9966_0_0v (by simp) n9966_0_0t2
private theorem n9966_0_0j3 : SpanFeatureComponent (atomOwner ⟨9966,by decide⟩) 136 (⟨482872663,707788800,by decide,by decide⟩ : ℚ) (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9966_0_0v (by simp) n9966_0_0t3
private theorem n9966_0_0j5 : SpanFeatureComponent (atomOwner ⟨9966,by decide⟩) 136 (⟨482872663,707788800,by decide,by decide⟩ : ℚ) (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9966_0_0v (by simp) n9966_0_0t5
private theorem n9966_0_0j6 : SpanFeatureComponent (atomOwner ⟨9966,by decide⟩) 136 (⟨482872663,707788800,by decide,by decide⟩ : ℚ) (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9966_0_0v (fun _ => activeSpan136) n9966_0_0t6
private theorem n9966_0_0j7 : SpanFeatureComponent (atomOwner ⟨9966,by decide⟩) 136 (⟨482872663,707788800,by decide,by decide⟩ : ℚ) (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9966_0_0v (by simp) n9966_0_0t7
private theorem n9966_0_0j8 : SpanFeatureComponent (atomOwner ⟨9966,by decide⟩) 136 (⟨482872663,707788800,by decide,by decide⟩ : ℚ) (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9966_0_0v (by simp) n9966_0_0t8
private theorem n9966_0_0j9 : SpanFeatureComponent (atomOwner ⟨9966,by decide⟩) 136 (⟨482872663,707788800,by decide,by decide⟩ : ℚ) (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9966_0_0v (by simp) n9966_0_0t9
private theorem n9966_0_0j4 : SpanFeatureComponent (atomOwner ⟨9966,by decide⟩) 136 (⟨482872663,707788800,by decide,by decide⟩ : ℚ) (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9966_valid endpointValue9967_valid endpointPass9966_4
private theorem n9966_0_0j10 : SpanFeatureComponent (atomOwner ⟨9966,by decide⟩) 136 (⟨482872663,707788800,by decide,by decide⟩ : ℚ) (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9966_valid endpointValue9967_valid endpointPass9966_10
theorem atomReplay9966 : Numerics.SpanFeatureBounds (atomOwner ⟨9966,by decide⟩) (atomSpan ⟨9966,by decide⟩) (atomLeft ⟨9966,by decide⟩) (atomRight ⟨9966,by decide⟩) := by
  have hs : atomSpan ⟨9966,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9966,by decide⟩ = (⟨482872663,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9966,by decide⟩ = (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9966_0_0j0
  · exact n9966_0_0j1
  · exact n9966_0_0j2
  · exact n9966_0_0j3
  · exact n9966_0_0j4
  · exact n9966_0_0j5
  · exact n9966_0_0j6
  · exact n9966_0_0j7
  · exact n9966_0_0j8
  · exact n9966_0_0j9
  · exact n9966_0_0j10
private theorem n9967_0_0j0 : SpanFeatureComponent (atomOwner ⟨9967,by decide⟩) 136 (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) (⟨2235649,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9967_0_0v (by simp) n9967_0_0t0
private theorem n9967_0_0j1 : SpanFeatureComponent (atomOwner ⟨9967,by decide⟩) 136 (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) (⟨2235649,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9967_0_0v (by simp) n9967_0_0t1
private theorem n9967_0_0j2 : SpanFeatureComponent (atomOwner ⟨9967,by decide⟩) 136 (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) (⟨2235649,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9967_0_0v (by simp) n9967_0_0t2
private theorem n9967_0_0j3 : SpanFeatureComponent (atomOwner ⟨9967,by decide⟩) 136 (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) (⟨2235649,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9967_0_0v (by simp) n9967_0_0t3
private theorem n9967_0_0j5 : SpanFeatureComponent (atomOwner ⟨9967,by decide⟩) 136 (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) (⟨2235649,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9967_0_0v (by simp) n9967_0_0t5
private theorem n9967_0_0j6 : SpanFeatureComponent (atomOwner ⟨9967,by decide⟩) 136 (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) (⟨2235649,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9967_0_0v (fun _ => activeSpan136) n9967_0_0t6
private theorem n9967_0_0j7 : SpanFeatureComponent (atomOwner ⟨9967,by decide⟩) 136 (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) (⟨2235649,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9967_0_0v (by simp) n9967_0_0t7
private theorem n9967_0_0j8 : SpanFeatureComponent (atomOwner ⟨9967,by decide⟩) 136 (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) (⟨2235649,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9967_0_0v (by simp) n9967_0_0t8
private theorem n9967_0_0j9 : SpanFeatureComponent (atomOwner ⟨9967,by decide⟩) 136 (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) (⟨2235649,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9967_0_0v (by simp) n9967_0_0t9
private theorem n9967_0_0j4 : SpanFeatureComponent (atomOwner ⟨9967,by decide⟩) 136 (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) (⟨2235649,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9967_valid endpointValue9968_valid endpointPass9967_4
private theorem n9967_0_0j10 : SpanFeatureComponent (atomOwner ⟨9967,by decide⟩) 136 (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) (⟨2235649,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9967_valid endpointValue9968_valid endpointPass9967_10
theorem atomReplay9967 : Numerics.SpanFeatureBounds (atomOwner ⟨9967,by decide⟩) (atomSpan ⟨9967,by decide⟩) (atomLeft ⟨9967,by decide⟩) (atomRight ⟨9967,by decide⟩) := by
  have hs : atomSpan ⟨9967,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9967,by decide⟩ = (⟨3863091349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9967,by decide⟩ = (⟨2235649,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9967_0_0j0
  · exact n9967_0_0j1
  · exact n9967_0_0j2
  · exact n9967_0_0j3
  · exact n9967_0_0j4
  · exact n9967_0_0j5
  · exact n9967_0_0j6
  · exact n9967_0_0j7
  · exact n9967_0_0j8
  · exact n9967_0_0j9
  · exact n9967_0_0j10
private theorem n9968_0_0j0 : SpanFeatureComponent (atomOwner ⟨9968,by decide⟩) 136 (⟨2235649,3276800,by decide,by decide⟩ : ℚ) (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9968_0_0v (by simp) n9968_0_0t0
private theorem n9968_0_0j1 : SpanFeatureComponent (atomOwner ⟨9968,by decide⟩) 136 (⟨2235649,3276800,by decide,by decide⟩ : ℚ) (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9968_0_0v (by simp) n9968_0_0t1
private theorem n9968_0_0j2 : SpanFeatureComponent (atomOwner ⟨9968,by decide⟩) 136 (⟨2235649,3276800,by decide,by decide⟩ : ℚ) (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9968_0_0v (by simp) n9968_0_0t2
private theorem n9968_0_0j3 : SpanFeatureComponent (atomOwner ⟨9968,by decide⟩) 136 (⟨2235649,3276800,by decide,by decide⟩ : ℚ) (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9968_0_0v (by simp) n9968_0_0t3
private theorem n9968_0_0j5 : SpanFeatureComponent (atomOwner ⟨9968,by decide⟩) 136 (⟨2235649,3276800,by decide,by decide⟩ : ℚ) (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9968_0_0v (by simp) n9968_0_0t5
private theorem n9968_0_0j6 : SpanFeatureComponent (atomOwner ⟨9968,by decide⟩) 136 (⟨2235649,3276800,by decide,by decide⟩ : ℚ) (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9968_0_0v (fun _ => activeSpan136) n9968_0_0t6
private theorem n9968_0_0j7 : SpanFeatureComponent (atomOwner ⟨9968,by decide⟩) 136 (⟨2235649,3276800,by decide,by decide⟩ : ℚ) (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9968_0_0v (by simp) n9968_0_0t7
private theorem n9968_0_0j8 : SpanFeatureComponent (atomOwner ⟨9968,by decide⟩) 136 (⟨2235649,3276800,by decide,by decide⟩ : ℚ) (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9968_0_0v (by simp) n9968_0_0t8
private theorem n9968_0_0j9 : SpanFeatureComponent (atomOwner ⟨9968,by decide⟩) 136 (⟨2235649,3276800,by decide,by decide⟩ : ℚ) (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9968_0_0v (by simp) n9968_0_0t9
private theorem n9968_0_0j4 : SpanFeatureComponent (atomOwner ⟨9968,by decide⟩) 136 (⟨2235649,3276800,by decide,by decide⟩ : ℚ) (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9968_valid endpointValue9969_valid endpointPass9968_4
private theorem n9968_0_0j10 : SpanFeatureComponent (atomOwner ⟨9968,by decide⟩) 136 (⟨2235649,3276800,by decide,by decide⟩ : ℚ) (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9968_valid endpointValue9969_valid endpointPass9968_10
theorem atomReplay9968 : Numerics.SpanFeatureBounds (atomOwner ⟨9968,by decide⟩) (atomSpan ⟨9968,by decide⟩) (atomLeft ⟨9968,by decide⟩) (atomRight ⟨9968,by decide⟩) := by
  have hs : atomSpan ⟨9968,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9968,by decide⟩ = (⟨2235649,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9968,by decide⟩ = (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9968_0_0j0
  · exact n9968_0_0j1
  · exact n9968_0_0j2
  · exact n9968_0_0j3
  · exact n9968_0_0j4
  · exact n9968_0_0j5
  · exact n9968_0_0j6
  · exact n9968_0_0j7
  · exact n9968_0_0j8
  · exact n9968_0_0j9
  · exact n9968_0_0j10
private theorem n9969_0_0j0 : SpanFeatureComponent (atomOwner ⟨9969,by decide⟩) 136 (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) (⟨482927741,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9969_0_0v (by simp) n9969_0_0t0
private theorem n9969_0_0j1 : SpanFeatureComponent (atomOwner ⟨9969,by decide⟩) 136 (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) (⟨482927741,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9969_0_0v (by simp) n9969_0_0t1
private theorem n9969_0_0j2 : SpanFeatureComponent (atomOwner ⟨9969,by decide⟩) 136 (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) (⟨482927741,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9969_0_0v (by simp) n9969_0_0t2
private theorem n9969_0_0j3 : SpanFeatureComponent (atomOwner ⟨9969,by decide⟩) 136 (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) (⟨482927741,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9969_0_0v (by simp) n9969_0_0t3
private theorem n9969_0_0j5 : SpanFeatureComponent (atomOwner ⟨9969,by decide⟩) 136 (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) (⟨482927741,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9969_0_0v (by simp) n9969_0_0t5
private theorem n9969_0_0j6 : SpanFeatureComponent (atomOwner ⟨9969,by decide⟩) 136 (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) (⟨482927741,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9969_0_0v (fun _ => activeSpan136) n9969_0_0t6
private theorem n9969_0_0j7 : SpanFeatureComponent (atomOwner ⟨9969,by decide⟩) 136 (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) (⟨482927741,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9969_0_0v (by simp) n9969_0_0t7
private theorem n9969_0_0j8 : SpanFeatureComponent (atomOwner ⟨9969,by decide⟩) 136 (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) (⟨482927741,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9969_0_0v (by simp) n9969_0_0t8
private theorem n9969_0_0j9 : SpanFeatureComponent (atomOwner ⟨9969,by decide⟩) 136 (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) (⟨482927741,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9969_0_0v (by simp) n9969_0_0t9
private theorem n9969_0_0j4 : SpanFeatureComponent (atomOwner ⟨9969,by decide⟩) 136 (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) (⟨482927741,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9969_valid endpointValue9970_valid endpointPass9969_4
private theorem n9969_0_0j10 : SpanFeatureComponent (atomOwner ⟨9969,by decide⟩) 136 (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) (⟨482927741,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9969_valid endpointValue9970_valid endpointPass9969_10
theorem atomReplay9969 : Numerics.SpanFeatureBounds (atomOwner ⟨9969,by decide⟩) (atomSpan ⟨9969,by decide⟩) (atomLeft ⟨9969,by decide⟩) (atomRight ⟨9969,by decide⟩) := by
  have hs : atomSpan ⟨9969,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9969,by decide⟩ = (⟨3863311667,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9969,by decide⟩ = (⟨482927741,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9969_0_0j0
  · exact n9969_0_0j1
  · exact n9969_0_0j2
  · exact n9969_0_0j3
  · exact n9969_0_0j4
  · exact n9969_0_0j5
  · exact n9969_0_0j6
  · exact n9969_0_0j7
  · exact n9969_0_0j8
  · exact n9969_0_0j9
  · exact n9969_0_0j10
private theorem n9970_0_0j0 : SpanFeatureComponent (atomOwner ⟨9970,by decide⟩) 136 (⟨482927741,707788800,by decide,by decide⟩ : ℚ) (⟨143093787,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9970_0_0v (by simp) n9970_0_0t0
private theorem n9970_0_0j1 : SpanFeatureComponent (atomOwner ⟨9970,by decide⟩) 136 (⟨482927741,707788800,by decide,by decide⟩ : ℚ) (⟨143093787,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9970_0_0v (by simp) n9970_0_0t1
private theorem n9970_0_0j2 : SpanFeatureComponent (atomOwner ⟨9970,by decide⟩) 136 (⟨482927741,707788800,by decide,by decide⟩ : ℚ) (⟨143093787,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9970_0_0v (by simp) n9970_0_0t2
private theorem n9970_0_0j3 : SpanFeatureComponent (atomOwner ⟨9970,by decide⟩) 136 (⟨482927741,707788800,by decide,by decide⟩ : ℚ) (⟨143093787,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9970_0_0v (by simp) n9970_0_0t3
private theorem n9970_0_0j5 : SpanFeatureComponent (atomOwner ⟨9970,by decide⟩) 136 (⟨482927741,707788800,by decide,by decide⟩ : ℚ) (⟨143093787,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9970_0_0v (by simp) n9970_0_0t5
private theorem n9970_0_0j6 : SpanFeatureComponent (atomOwner ⟨9970,by decide⟩) 136 (⟨482927741,707788800,by decide,by decide⟩ : ℚ) (⟨143093787,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9970_0_0v (fun _ => activeSpan136) n9970_0_0t6
private theorem n9970_0_0j7 : SpanFeatureComponent (atomOwner ⟨9970,by decide⟩) 136 (⟨482927741,707788800,by decide,by decide⟩ : ℚ) (⟨143093787,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9970_0_0v (by simp) n9970_0_0t7
private theorem n9970_0_0j8 : SpanFeatureComponent (atomOwner ⟨9970,by decide⟩) 136 (⟨482927741,707788800,by decide,by decide⟩ : ℚ) (⟨143093787,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9970_0_0v (by simp) n9970_0_0t8
private theorem n9970_0_0j9 : SpanFeatureComponent (atomOwner ⟨9970,by decide⟩) 136 (⟨482927741,707788800,by decide,by decide⟩ : ℚ) (⟨143093787,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9970_0_0v (by simp) n9970_0_0t9
private theorem n9970_0_0j4 : SpanFeatureComponent (atomOwner ⟨9970,by decide⟩) 136 (⟨482927741,707788800,by decide,by decide⟩ : ℚ) (⟨143093787,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9970_valid endpointValue9971_valid endpointPass9970_4
private theorem n9970_0_0j10 : SpanFeatureComponent (atomOwner ⟨9970,by decide⟩) 136 (⟨482927741,707788800,by decide,by decide⟩ : ℚ) (⟨143093787,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9970_valid endpointValue9971_valid endpointPass9970_10
theorem atomReplay9970 : Numerics.SpanFeatureBounds (atomOwner ⟨9970,by decide⟩) (atomSpan ⟨9970,by decide⟩) (atomLeft ⟨9970,by decide⟩) (atomRight ⟨9970,by decide⟩) := by
  have hs : atomSpan ⟨9970,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9970,by decide⟩ = (⟨482927741,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9970,by decide⟩ = (⟨143093787,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9970_0_0j0
  · exact n9970_0_0j1
  · exact n9970_0_0j2
  · exact n9970_0_0j3
  · exact n9970_0_0j4
  · exact n9970_0_0j5
  · exact n9970_0_0j6
  · exact n9970_0_0j7
  · exact n9970_0_0j8
  · exact n9970_0_0j9
  · exact n9970_0_0j10
private theorem n9971_0_0j0 : SpanFeatureComponent (atomOwner ⟨9971,by decide⟩) 136 (⟨143093787,209715200,by decide,by decide⟩ : ℚ) (⟨7546177,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9971_0_0v (by simp) n9971_0_0t0
private theorem n9971_0_0j1 : SpanFeatureComponent (atomOwner ⟨9971,by decide⟩) 136 (⟨143093787,209715200,by decide,by decide⟩ : ℚ) (⟨7546177,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9971_0_0v (by simp) n9971_0_0t1
private theorem n9971_0_0j2 : SpanFeatureComponent (atomOwner ⟨9971,by decide⟩) 136 (⟨143093787,209715200,by decide,by decide⟩ : ℚ) (⟨7546177,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9971_0_0v (by simp) n9971_0_0t2
private theorem n9971_0_0j3 : SpanFeatureComponent (atomOwner ⟨9971,by decide⟩) 136 (⟨143093787,209715200,by decide,by decide⟩ : ℚ) (⟨7546177,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9971_0_0v (by simp) n9971_0_0t3
private theorem n9971_0_0j5 : SpanFeatureComponent (atomOwner ⟨9971,by decide⟩) 136 (⟨143093787,209715200,by decide,by decide⟩ : ℚ) (⟨7546177,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9971_0_0v (by simp) n9971_0_0t5
private theorem n9971_0_0j6 : SpanFeatureComponent (atomOwner ⟨9971,by decide⟩) 136 (⟨143093787,209715200,by decide,by decide⟩ : ℚ) (⟨7546177,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9971_0_0v (fun _ => activeSpan136) n9971_0_0t6
private theorem n9971_0_0j7 : SpanFeatureComponent (atomOwner ⟨9971,by decide⟩) 136 (⟨143093787,209715200,by decide,by decide⟩ : ℚ) (⟨7546177,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9971_0_0v (by simp) n9971_0_0t7
private theorem n9971_0_0j8 : SpanFeatureComponent (atomOwner ⟨9971,by decide⟩) 136 (⟨143093787,209715200,by decide,by decide⟩ : ℚ) (⟨7546177,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9971_0_0v (by simp) n9971_0_0t8
private theorem n9971_0_0j9 : SpanFeatureComponent (atomOwner ⟨9971,by decide⟩) 136 (⟨143093787,209715200,by decide,by decide⟩ : ℚ) (⟨7546177,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9971_0_0v (by simp) n9971_0_0t9
private theorem n9971_0_0j4 : SpanFeatureComponent (atomOwner ⟨9971,by decide⟩) 136 (⟨143093787,209715200,by decide,by decide⟩ : ℚ) (⟨7546177,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9971_valid endpointValue9972_valid endpointPass9971_4
private theorem n9971_0_0j10 : SpanFeatureComponent (atomOwner ⟨9971,by decide⟩) 136 (⟨143093787,209715200,by decide,by decide⟩ : ℚ) (⟨7546177,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9971_valid endpointValue9972_valid endpointPass9971_10
theorem atomReplay9971 : Numerics.SpanFeatureBounds (atomOwner ⟨9971,by decide⟩) (atomSpan ⟨9971,by decide⟩) (atomLeft ⟨9971,by decide⟩) (atomRight ⟨9971,by decide⟩) := by
  have hs : atomSpan ⟨9971,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9971,by decide⟩ = (⟨143093787,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9971,by decide⟩ = (⟨7546177,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9971_0_0j0
  · exact n9971_0_0j1
  · exact n9971_0_0j2
  · exact n9971_0_0j3
  · exact n9971_0_0j4
  · exact n9971_0_0j5
  · exact n9971_0_0j6
  · exact n9971_0_0j7
  · exact n9971_0_0j8
  · exact n9971_0_0j9
  · exact n9971_0_0j10
private theorem n9972_0_0j0 : SpanFeatureComponent (atomOwner ⟨9972,by decide⟩) 136 (⟨7546177,11059200,by decide,by decide⟩ : ℚ) (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9972_0_0v (by simp) n9972_0_0t0
private theorem n9972_0_0j1 : SpanFeatureComponent (atomOwner ⟨9972,by decide⟩) 136 (⟨7546177,11059200,by decide,by decide⟩ : ℚ) (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9972_0_0v (by simp) n9972_0_0t1
private theorem n9972_0_0j2 : SpanFeatureComponent (atomOwner ⟨9972,by decide⟩) 136 (⟨7546177,11059200,by decide,by decide⟩ : ℚ) (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9972_0_0v (by simp) n9972_0_0t2
private theorem n9972_0_0j3 : SpanFeatureComponent (atomOwner ⟨9972,by decide⟩) 136 (⟨7546177,11059200,by decide,by decide⟩ : ℚ) (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9972_0_0v (by simp) n9972_0_0t3
private theorem n9972_0_0j5 : SpanFeatureComponent (atomOwner ⟨9972,by decide⟩) 136 (⟨7546177,11059200,by decide,by decide⟩ : ℚ) (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9972_0_0v (by simp) n9972_0_0t5
private theorem n9972_0_0j6 : SpanFeatureComponent (atomOwner ⟨9972,by decide⟩) 136 (⟨7546177,11059200,by decide,by decide⟩ : ℚ) (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9972_0_0v (fun _ => activeSpan136) n9972_0_0t6
private theorem n9972_0_0j7 : SpanFeatureComponent (atomOwner ⟨9972,by decide⟩) 136 (⟨7546177,11059200,by decide,by decide⟩ : ℚ) (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9972_0_0v (by simp) n9972_0_0t7
private theorem n9972_0_0j8 : SpanFeatureComponent (atomOwner ⟨9972,by decide⟩) 136 (⟨7546177,11059200,by decide,by decide⟩ : ℚ) (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9972_0_0v (by simp) n9972_0_0t8
private theorem n9972_0_0j9 : SpanFeatureComponent (atomOwner ⟨9972,by decide⟩) 136 (⟨7546177,11059200,by decide,by decide⟩ : ℚ) (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9972_0_0v (by simp) n9972_0_0t9
private theorem n9972_0_0j4 : SpanFeatureComponent (atomOwner ⟨9972,by decide⟩) 136 (⟨7546177,11059200,by decide,by decide⟩ : ℚ) (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9972_valid endpointValue9973_valid endpointPass9972_4
private theorem n9972_0_0j10 : SpanFeatureComponent (atomOwner ⟨9972,by decide⟩) 136 (⟨7546177,11059200,by decide,by decide⟩ : ℚ) (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9972_valid endpointValue9973_valid endpointPass9972_10
theorem atomReplay9972 : Numerics.SpanFeatureBounds (atomOwner ⟨9972,by decide⟩) (atomSpan ⟨9972,by decide⟩) (atomLeft ⟨9972,by decide⟩) (atomRight ⟨9972,by decide⟩) := by
  have hs : atomSpan ⟨9972,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9972,by decide⟩ = (⟨7546177,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9972,by decide⟩ = (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9972_0_0j0
  · exact n9972_0_0j1
  · exact n9972_0_0j2
  · exact n9972_0_0j3
  · exact n9972_0_0j4
  · exact n9972_0_0j5
  · exact n9972_0_0j6
  · exact n9972_0_0j7
  · exact n9972_0_0j8
  · exact n9972_0_0j9
  · exact n9972_0_0j10
private theorem n9973_0_0j0 : SpanFeatureComponent (atomOwner ⟨9973,by decide⟩) 136 (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) (⟨17888257,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9973_0_0v (by simp) n9973_0_0t0
private theorem n9973_0_0j1 : SpanFeatureComponent (atomOwner ⟨9973,by decide⟩) 136 (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) (⟨17888257,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9973_0_0v (by simp) n9973_0_0t1
private theorem n9973_0_0j2 : SpanFeatureComponent (atomOwner ⟨9973,by decide⟩) 136 (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) (⟨17888257,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9973_0_0v (by simp) n9973_0_0t2
private theorem n9973_0_0j3 : SpanFeatureComponent (atomOwner ⟨9973,by decide⟩) 136 (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) (⟨17888257,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9973_0_0v (by simp) n9973_0_0t3
private theorem n9973_0_0j5 : SpanFeatureComponent (atomOwner ⟨9973,by decide⟩) 136 (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) (⟨17888257,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9973_0_0v (by simp) n9973_0_0t5
private theorem n9973_0_0j6 : SpanFeatureComponent (atomOwner ⟨9973,by decide⟩) 136 (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) (⟨17888257,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9973_0_0v (fun _ => activeSpan136) n9973_0_0t6
private theorem n9973_0_0j7 : SpanFeatureComponent (atomOwner ⟨9973,by decide⟩) 136 (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) (⟨17888257,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9973_0_0v (by simp) n9973_0_0t7
private theorem n9973_0_0j8 : SpanFeatureComponent (atomOwner ⟨9973,by decide⟩) 136 (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) (⟨17888257,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9973_0_0v (by simp) n9973_0_0t8
private theorem n9973_0_0j9 : SpanFeatureComponent (atomOwner ⟨9973,by decide⟩) 136 (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) (⟨17888257,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9973_0_0v (by simp) n9973_0_0t9
private theorem n9973_0_0j4 : SpanFeatureComponent (atomOwner ⟨9973,by decide⟩) 136 (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) (⟨17888257,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9973_valid endpointValue9974_valid endpointPass9973_4
private theorem n9973_0_0j10 : SpanFeatureComponent (atomOwner ⟨9973,by decide⟩) 136 (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) (⟨17888257,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9973_valid endpointValue9974_valid endpointPass9973_10
theorem atomReplay9973 : Numerics.SpanFeatureBounds (atomOwner ⟨9973,by decide⟩) (atomSpan ⟨9973,by decide⟩) (atomLeft ⟨9973,by decide⟩) (atomRight ⟨9973,by decide⟩) := by
  have hs : atomSpan ⟨9973,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9973,by decide⟩ = (⟨3863753047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9973,by decide⟩ = (⟨17888257,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9973_0_0j0
  · exact n9973_0_0j1
  · exact n9973_0_0j2
  · exact n9973_0_0j3
  · exact n9973_0_0j4
  · exact n9973_0_0j5
  · exact n9973_0_0j6
  · exact n9973_0_0j7
  · exact n9973_0_0j8
  · exact n9973_0_0j9
  · exact n9973_0_0j10
private theorem n9974_0_0j0 : SpanFeatureComponent (atomOwner ⟨9974,by decide⟩) 136 (⟨17888257,26214400,by decide,by decide⟩ : ℚ) (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9974_0_0v (by simp) n9974_0_0t0
private theorem n9974_0_0j1 : SpanFeatureComponent (atomOwner ⟨9974,by decide⟩) 136 (⟨17888257,26214400,by decide,by decide⟩ : ℚ) (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9974_0_0v (by simp) n9974_0_0t1
private theorem n9974_0_0j2 : SpanFeatureComponent (atomOwner ⟨9974,by decide⟩) 136 (⟨17888257,26214400,by decide,by decide⟩ : ℚ) (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9974_0_0v (by simp) n9974_0_0t2
private theorem n9974_0_0j3 : SpanFeatureComponent (atomOwner ⟨9974,by decide⟩) 136 (⟨17888257,26214400,by decide,by decide⟩ : ℚ) (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9974_0_0v (by simp) n9974_0_0t3
private theorem n9974_0_0j5 : SpanFeatureComponent (atomOwner ⟨9974,by decide⟩) 136 (⟨17888257,26214400,by decide,by decide⟩ : ℚ) (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9974_0_0v (by simp) n9974_0_0t5
private theorem n9974_0_0j6 : SpanFeatureComponent (atomOwner ⟨9974,by decide⟩) 136 (⟨17888257,26214400,by decide,by decide⟩ : ℚ) (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9974_0_0v (fun _ => activeSpan136) n9974_0_0t6
private theorem n9974_0_0j7 : SpanFeatureComponent (atomOwner ⟨9974,by decide⟩) 136 (⟨17888257,26214400,by decide,by decide⟩ : ℚ) (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9974_0_0v (by simp) n9974_0_0t7
private theorem n9974_0_0j8 : SpanFeatureComponent (atomOwner ⟨9974,by decide⟩) 136 (⟨17888257,26214400,by decide,by decide⟩ : ℚ) (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9974_0_0v (by simp) n9974_0_0t8
private theorem n9974_0_0j9 : SpanFeatureComponent (atomOwner ⟨9974,by decide⟩) 136 (⟨17888257,26214400,by decide,by decide⟩ : ℚ) (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9974_0_0v (by simp) n9974_0_0t9
private theorem n9974_0_0j4 : SpanFeatureComponent (atomOwner ⟨9974,by decide⟩) 136 (⟨17888257,26214400,by decide,by decide⟩ : ℚ) (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9974_valid endpointValue9975_valid endpointPass9974_4
private theorem n9974_0_0j10 : SpanFeatureComponent (atomOwner ⟨9974,by decide⟩) 136 (⟨17888257,26214400,by decide,by decide⟩ : ℚ) (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9974_valid endpointValue9975_valid endpointPass9974_10
theorem atomReplay9974 : Numerics.SpanFeatureBounds (atomOwner ⟨9974,by decide⟩) (atomSpan ⟨9974,by decide⟩) (atomLeft ⟨9974,by decide⟩) (atomRight ⟨9974,by decide⟩) := by
  have hs : atomSpan ⟨9974,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9974,by decide⟩ = (⟨17888257,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9974,by decide⟩ = (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9974_0_0j0
  · exact n9974_0_0j1
  · exact n9974_0_0j2
  · exact n9974_0_0j3
  · exact n9974_0_0j4
  · exact n9974_0_0j5
  · exact n9974_0_0j6
  · exact n9974_0_0j7
  · exact n9974_0_0j8
  · exact n9974_0_0j9
  · exact n9974_0_0j10
private theorem n9975_0_0j0 : SpanFeatureComponent (atomOwner ⟨9975,by decide⟩) 136 (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) (⟨60376321,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9975_0_0v (by simp) n9975_0_0t0
private theorem n9975_0_0j1 : SpanFeatureComponent (atomOwner ⟨9975,by decide⟩) 136 (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) (⟨60376321,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9975_0_0v (by simp) n9975_0_0t1
private theorem n9975_0_0j2 : SpanFeatureComponent (atomOwner ⟨9975,by decide⟩) 136 (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) (⟨60376321,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9975_0_0v (by simp) n9975_0_0t2
private theorem n9975_0_0j3 : SpanFeatureComponent (atomOwner ⟨9975,by decide⟩) 136 (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) (⟨60376321,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9975_0_0v (by simp) n9975_0_0t3
private theorem n9975_0_0j5 : SpanFeatureComponent (atomOwner ⟨9975,by decide⟩) 136 (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) (⟨60376321,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9975_0_0v (by simp) n9975_0_0t5
private theorem n9975_0_0j6 : SpanFeatureComponent (atomOwner ⟨9975,by decide⟩) 136 (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) (⟨60376321,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9975_0_0v (fun _ => activeSpan136) n9975_0_0t6
private theorem n9975_0_0j7 : SpanFeatureComponent (atomOwner ⟨9975,by decide⟩) 136 (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) (⟨60376321,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9975_0_0v (by simp) n9975_0_0t7
private theorem n9975_0_0j8 : SpanFeatureComponent (atomOwner ⟨9975,by decide⟩) 136 (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) (⟨60376321,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9975_0_0v (by simp) n9975_0_0t8
private theorem n9975_0_0j9 : SpanFeatureComponent (atomOwner ⟨9975,by decide⟩) 136 (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) (⟨60376321,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9975_0_0v (by simp) n9975_0_0t9
private theorem n9975_0_0j4 : SpanFeatureComponent (atomOwner ⟨9975,by decide⟩) 136 (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) (⟨60376321,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9975_valid endpointValue9976_valid endpointPass9975_4
private theorem n9975_0_0j10 : SpanFeatureComponent (atomOwner ⟨9975,by decide⟩) 136 (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) (⟨60376321,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9975_valid endpointValue9976_valid endpointPass9975_10
theorem atomReplay9975 : Numerics.SpanFeatureBounds (atomOwner ⟨9975,by decide⟩) (atomSpan ⟨9975,by decide⟩) (atomLeft ⟨9975,by decide⟩) (atomRight ⟨9975,by decide⟩) := by
  have hs : atomSpan ⟨9975,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9975,by decide⟩ = (⟨3863974013,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9975,by decide⟩ = (⟨60376321,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9975_0_0j0
  · exact n9975_0_0j1
  · exact n9975_0_0j2
  · exact n9975_0_0j3
  · exact n9975_0_0j4
  · exact n9975_0_0j5
  · exact n9975_0_0j6
  · exact n9975_0_0j7
  · exact n9975_0_0j8
  · exact n9975_0_0j9
  · exact n9975_0_0j10
private theorem n9976_0_0j0 : SpanFeatureComponent (atomOwner ⟨9976,by decide⟩) 136 (⟨60376321,88473600,by decide,by decide⟩ : ℚ) (⟨143118337,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9976_0_0v (by simp) n9976_0_0t0
private theorem n9976_0_0j1 : SpanFeatureComponent (atomOwner ⟨9976,by decide⟩) 136 (⟨60376321,88473600,by decide,by decide⟩ : ℚ) (⟨143118337,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9976_0_0v (by simp) n9976_0_0t1
private theorem n9976_0_0j2 : SpanFeatureComponent (atomOwner ⟨9976,by decide⟩) 136 (⟨60376321,88473600,by decide,by decide⟩ : ℚ) (⟨143118337,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9976_0_0v (by simp) n9976_0_0t2
private theorem n9976_0_0j3 : SpanFeatureComponent (atomOwner ⟨9976,by decide⟩) 136 (⟨60376321,88473600,by decide,by decide⟩ : ℚ) (⟨143118337,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9976_0_0v (by simp) n9976_0_0t3
private theorem n9976_0_0j5 : SpanFeatureComponent (atomOwner ⟨9976,by decide⟩) 136 (⟨60376321,88473600,by decide,by decide⟩ : ℚ) (⟨143118337,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9976_0_0v (by simp) n9976_0_0t5
private theorem n9976_0_0j6 : SpanFeatureComponent (atomOwner ⟨9976,by decide⟩) 136 (⟨60376321,88473600,by decide,by decide⟩ : ℚ) (⟨143118337,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9976_0_0v (fun _ => activeSpan136) n9976_0_0t6
private theorem n9976_0_0j7 : SpanFeatureComponent (atomOwner ⟨9976,by decide⟩) 136 (⟨60376321,88473600,by decide,by decide⟩ : ℚ) (⟨143118337,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9976_0_0v (by simp) n9976_0_0t7
private theorem n9976_0_0j8 : SpanFeatureComponent (atomOwner ⟨9976,by decide⟩) 136 (⟨60376321,88473600,by decide,by decide⟩ : ℚ) (⟨143118337,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9976_0_0v (by simp) n9976_0_0t8
private theorem n9976_0_0j9 : SpanFeatureComponent (atomOwner ⟨9976,by decide⟩) 136 (⟨60376321,88473600,by decide,by decide⟩ : ℚ) (⟨143118337,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9976_0_0v (by simp) n9976_0_0t9
private theorem n9976_0_0j4 : SpanFeatureComponent (atomOwner ⟨9976,by decide⟩) 136 (⟨60376321,88473600,by decide,by decide⟩ : ℚ) (⟨143118337,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9976_valid endpointValue9977_valid endpointPass9976_4
private theorem n9976_0_0j10 : SpanFeatureComponent (atomOwner ⟨9976,by decide⟩) 136 (⟨60376321,88473600,by decide,by decide⟩ : ℚ) (⟨143118337,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9976_valid endpointValue9977_valid endpointPass9976_10
theorem atomReplay9976 : Numerics.SpanFeatureBounds (atomOwner ⟨9976,by decide⟩) (atomSpan ⟨9976,by decide⟩) (atomLeft ⟨9976,by decide⟩) (atomRight ⟨9976,by decide⟩) := by
  have hs : atomSpan ⟨9976,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9976,by decide⟩ = (⟨60376321,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9976,by decide⟩ = (⟨143118337,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9976_0_0j0
  · exact n9976_0_0j1
  · exact n9976_0_0j2
  · exact n9976_0_0j3
  · exact n9976_0_0j4
  · exact n9976_0_0j5
  · exact n9976_0_0j6
  · exact n9976_0_0j7
  · exact n9976_0_0j8
  · exact n9976_0_0j9
  · exact n9976_0_0j10
private theorem n9977_0_0j0 : SpanFeatureComponent (atomOwner ⟨9977,by decide⟩) 136 (⟨143118337,209715200,by decide,by decide⟩ : ℚ) (⟨483038209,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9977_0_0v (by simp) n9977_0_0t0
private theorem n9977_0_0j1 : SpanFeatureComponent (atomOwner ⟨9977,by decide⟩) 136 (⟨143118337,209715200,by decide,by decide⟩ : ℚ) (⟨483038209,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9977_0_0v (by simp) n9977_0_0t1
private theorem n9977_0_0j2 : SpanFeatureComponent (atomOwner ⟨9977,by decide⟩) 136 (⟨143118337,209715200,by decide,by decide⟩ : ℚ) (⟨483038209,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9977_0_0v (by simp) n9977_0_0t2
private theorem n9977_0_0j3 : SpanFeatureComponent (atomOwner ⟨9977,by decide⟩) 136 (⟨143118337,209715200,by decide,by decide⟩ : ℚ) (⟨483038209,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9977_0_0v (by simp) n9977_0_0t3
private theorem n9977_0_0j5 : SpanFeatureComponent (atomOwner ⟨9977,by decide⟩) 136 (⟨143118337,209715200,by decide,by decide⟩ : ℚ) (⟨483038209,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9977_0_0v (by simp) n9977_0_0t5
private theorem n9977_0_0j6 : SpanFeatureComponent (atomOwner ⟨9977,by decide⟩) 136 (⟨143118337,209715200,by decide,by decide⟩ : ℚ) (⟨483038209,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9977_0_0v (fun _ => activeSpan136) n9977_0_0t6
private theorem n9977_0_0j7 : SpanFeatureComponent (atomOwner ⟨9977,by decide⟩) 136 (⟨143118337,209715200,by decide,by decide⟩ : ℚ) (⟨483038209,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9977_0_0v (by simp) n9977_0_0t7
private theorem n9977_0_0j8 : SpanFeatureComponent (atomOwner ⟨9977,by decide⟩) 136 (⟨143118337,209715200,by decide,by decide⟩ : ℚ) (⟨483038209,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9977_0_0v (by simp) n9977_0_0t8
private theorem n9977_0_0j9 : SpanFeatureComponent (atomOwner ⟨9977,by decide⟩) 136 (⟨143118337,209715200,by decide,by decide⟩ : ℚ) (⟨483038209,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9977_0_0v (by simp) n9977_0_0t9
private theorem n9977_0_0j4 : SpanFeatureComponent (atomOwner ⟨9977,by decide⟩) 136 (⟨143118337,209715200,by decide,by decide⟩ : ℚ) (⟨483038209,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9977_valid endpointValue9978_valid endpointPass9977_4
private theorem n9977_0_0j10 : SpanFeatureComponent (atomOwner ⟨9977,by decide⟩) 136 (⟨143118337,209715200,by decide,by decide⟩ : ℚ) (⟨483038209,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9977_valid endpointValue9978_valid endpointPass9977_10
theorem atomReplay9977 : Numerics.SpanFeatureBounds (atomOwner ⟨9977,by decide⟩) (atomSpan ⟨9977,by decide⟩) (atomLeft ⟨9977,by decide⟩) (atomRight ⟨9977,by decide⟩) := by
  have hs : atomSpan ⟨9977,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9977,by decide⟩ = (⟨143118337,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9977,by decide⟩ = (⟨483038209,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9977_0_0j0
  · exact n9977_0_0j1
  · exact n9977_0_0j2
  · exact n9977_0_0j3
  · exact n9977_0_0j4
  · exact n9977_0_0j5
  · exact n9977_0_0j6
  · exact n9977_0_0j7
  · exact n9977_0_0j8
  · exact n9977_0_0j9
  · exact n9977_0_0j10
private theorem n9978_0_0j0 : SpanFeatureComponent (atomOwner ⟨9978,by decide⟩) 136 (⟨483038209,707788800,by decide,by decide⟩ : ℚ) (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9978_0_0v (by simp) n9978_0_0t0
private theorem n9978_0_0j1 : SpanFeatureComponent (atomOwner ⟨9978,by decide⟩) 136 (⟨483038209,707788800,by decide,by decide⟩ : ℚ) (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9978_0_0v (by simp) n9978_0_0t1
private theorem n9978_0_0j2 : SpanFeatureComponent (atomOwner ⟨9978,by decide⟩) 136 (⟨483038209,707788800,by decide,by decide⟩ : ℚ) (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9978_0_0v (by simp) n9978_0_0t2
private theorem n9978_0_0j3 : SpanFeatureComponent (atomOwner ⟨9978,by decide⟩) 136 (⟨483038209,707788800,by decide,by decide⟩ : ℚ) (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9978_0_0v (by simp) n9978_0_0t3
private theorem n9978_0_0j5 : SpanFeatureComponent (atomOwner ⟨9978,by decide⟩) 136 (⟨483038209,707788800,by decide,by decide⟩ : ℚ) (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9978_0_0v (by simp) n9978_0_0t5
private theorem n9978_0_0j6 : SpanFeatureComponent (atomOwner ⟨9978,by decide⟩) 136 (⟨483038209,707788800,by decide,by decide⟩ : ℚ) (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9978_0_0v (fun _ => activeSpan136) n9978_0_0t6
private theorem n9978_0_0j7 : SpanFeatureComponent (atomOwner ⟨9978,by decide⟩) 136 (⟨483038209,707788800,by decide,by decide⟩ : ℚ) (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9978_0_0v (by simp) n9978_0_0t7
private theorem n9978_0_0j8 : SpanFeatureComponent (atomOwner ⟨9978,by decide⟩) 136 (⟨483038209,707788800,by decide,by decide⟩ : ℚ) (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9978_0_0v (by simp) n9978_0_0t8
private theorem n9978_0_0j9 : SpanFeatureComponent (atomOwner ⟨9978,by decide⟩) 136 (⟨483038209,707788800,by decide,by decide⟩ : ℚ) (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9978_0_0v (by simp) n9978_0_0t9
private theorem n9978_0_0j4 : SpanFeatureComponent (atomOwner ⟨9978,by decide⟩) 136 (⟨483038209,707788800,by decide,by decide⟩ : ℚ) (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9978_valid endpointValue9979_valid endpointPass9978_4
private theorem n9978_0_0j10 : SpanFeatureComponent (atomOwner ⟨9978,by decide⟩) 136 (⟨483038209,707788800,by decide,by decide⟩ : ℚ) (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9978_valid endpointValue9979_valid endpointPass9978_10
theorem atomReplay9978 : Numerics.SpanFeatureBounds (atomOwner ⟨9978,by decide⟩) (atomSpan ⟨9978,by decide⟩) (atomLeft ⟨9978,by decide⟩) (atomRight ⟨9978,by decide⟩) := by
  have hs : atomSpan ⟨9978,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9978,by decide⟩ = (⟨483038209,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9978,by decide⟩ = (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9978_0_0j0
  · exact n9978_0_0j1
  · exact n9978_0_0j2
  · exact n9978_0_0j3
  · exact n9978_0_0j4
  · exact n9978_0_0j5
  · exact n9978_0_0j6
  · exact n9978_0_0j7
  · exact n9978_0_0j8
  · exact n9978_0_0j9
  · exact n9978_0_0j10
private theorem n9979_0_0j0 : SpanFeatureComponent (atomOwner ⟨9979,by decide⟩) 136 (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) (⟨273,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9979_0_0v (by simp) n9979_0_0t0
private theorem n9979_0_0j1 : SpanFeatureComponent (atomOwner ⟨9979,by decide⟩) 136 (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) (⟨273,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9979_0_0v (by simp) n9979_0_0t1
private theorem n9979_0_0j2 : SpanFeatureComponent (atomOwner ⟨9979,by decide⟩) 136 (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) (⟨273,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9979_0_0v (by simp) n9979_0_0t2
private theorem n9979_0_0j3 : SpanFeatureComponent (atomOwner ⟨9979,by decide⟩) 136 (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) (⟨273,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9979_0_0v (by simp) n9979_0_0t3
private theorem n9979_0_0j5 : SpanFeatureComponent (atomOwner ⟨9979,by decide⟩) 136 (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) (⟨273,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9979_0_0v (by simp) n9979_0_0t5
private theorem n9979_0_0j6 : SpanFeatureComponent (atomOwner ⟨9979,by decide⟩) 136 (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) (⟨273,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9979_0_0v (fun _ => activeSpan136) n9979_0_0t6
private theorem n9979_0_0j7 : SpanFeatureComponent (atomOwner ⟨9979,by decide⟩) 136 (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) (⟨273,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9979_0_0v (by simp) n9979_0_0t7
private theorem n9979_0_0j8 : SpanFeatureComponent (atomOwner ⟨9979,by decide⟩) 136 (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) (⟨273,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9979_0_0v (by simp) n9979_0_0t8
private theorem n9979_0_0j9 : SpanFeatureComponent (atomOwner ⟨9979,by decide⟩) 136 (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) (⟨273,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9979_0_0v (by simp) n9979_0_0t9
private theorem n9979_0_0j4 : SpanFeatureComponent (atomOwner ⟨9979,by decide⟩) 136 (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) (⟨273,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9979_valid endpointValue9980_valid endpointPass9979_4
private theorem n9979_0_0j10 : SpanFeatureComponent (atomOwner ⟨9979,by decide⟩) 136 (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) (⟨273,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9979_valid endpointValue9980_valid endpointPass9979_10
theorem atomReplay9979 : Numerics.SpanFeatureBounds (atomOwner ⟨9979,by decide⟩) (atomSpan ⟨9979,by decide⟩) (atomLeft ⟨9979,by decide⟩) (atomRight ⟨9979,by decide⟩) := by
  have hs : atomSpan ⟨9979,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9979,by decide⟩ = (⟨3864416257,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9979,by decide⟩ = (⟨273,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9979_0_0j0
  · exact n9979_0_0j1
  · exact n9979_0_0j2
  · exact n9979_0_0j3
  · exact n9979_0_0j4
  · exact n9979_0_0j5
  · exact n9979_0_0j6
  · exact n9979_0_0j7
  · exact n9979_0_0j8
  · exact n9979_0_0j9
  · exact n9979_0_0j10
private theorem n9980_0_0j0 : SpanFeatureComponent (atomOwner ⟨9980,by decide⟩) 136 (⟨273,400,by decide,by decide⟩ : ℚ) (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9980_0_0v (by simp) n9980_0_0t0
private theorem n9980_0_0j1 : SpanFeatureComponent (atomOwner ⟨9980,by decide⟩) 136 (⟨273,400,by decide,by decide⟩ : ℚ) (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9980_0_0v (by simp) n9980_0_0t1
private theorem n9980_0_0j2 : SpanFeatureComponent (atomOwner ⟨9980,by decide⟩) 136 (⟨273,400,by decide,by decide⟩ : ℚ) (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9980_0_0v (by simp) n9980_0_0t2
private theorem n9980_0_0j3 : SpanFeatureComponent (atomOwner ⟨9980,by decide⟩) 136 (⟨273,400,by decide,by decide⟩ : ℚ) (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9980_0_0v (by simp) n9980_0_0t3
private theorem n9980_0_0j5 : SpanFeatureComponent (atomOwner ⟨9980,by decide⟩) 136 (⟨273,400,by decide,by decide⟩ : ℚ) (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9980_0_0v (by simp) n9980_0_0t5
private theorem n9980_0_0j6 : SpanFeatureComponent (atomOwner ⟨9980,by decide⟩) 136 (⟨273,400,by decide,by decide⟩ : ℚ) (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9980_0_0v (fun _ => activeSpan136) n9980_0_0t6
private theorem n9980_0_0j7 : SpanFeatureComponent (atomOwner ⟨9980,by decide⟩) 136 (⟨273,400,by decide,by decide⟩ : ℚ) (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9980_0_0v (by simp) n9980_0_0t7
private theorem n9980_0_0j8 : SpanFeatureComponent (atomOwner ⟨9980,by decide⟩) 136 (⟨273,400,by decide,by decide⟩ : ℚ) (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9980_0_0v (by simp) n9980_0_0t8
private theorem n9980_0_0j9 : SpanFeatureComponent (atomOwner ⟨9980,by decide⟩) 136 (⟨273,400,by decide,by decide⟩ : ℚ) (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9980_0_0v (by simp) n9980_0_0t9
private theorem n9980_0_0j4 : SpanFeatureComponent (atomOwner ⟨9980,by decide⟩) 136 (⟨273,400,by decide,by decide⟩ : ℚ) (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9980_valid endpointValue9981_valid endpointPass9980_4
private theorem n9980_0_0j10 : SpanFeatureComponent (atomOwner ⟨9980,by decide⟩) 136 (⟨273,400,by decide,by decide⟩ : ℚ) (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9980_valid endpointValue9981_valid endpointPass9980_10
theorem atomReplay9980 : Numerics.SpanFeatureBounds (atomOwner ⟨9980,by decide⟩) (atomSpan ⟨9980,by decide⟩) (atomLeft ⟨9980,by decide⟩) (atomRight ⟨9980,by decide⟩) := by
  have hs : atomSpan ⟨9980,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9980,by decide⟩ = (⟨273,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9980,by decide⟩ = (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9980_0_0j0
  · exact n9980_0_0j1
  · exact n9980_0_0j2
  · exact n9980_0_0j3
  · exact n9980_0_0j4
  · exact n9980_0_0j5
  · exact n9980_0_0j6
  · exact n9980_0_0j7
  · exact n9980_0_0j8
  · exact n9980_0_0j9
  · exact n9980_0_0j10
private theorem n9981_0_0j0 : SpanFeatureComponent (atomOwner ⟨9981,by decide⟩) 136 (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) (⟨483093503,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9981_0_0v (by simp) n9981_0_0t0
private theorem n9981_0_0j1 : SpanFeatureComponent (atomOwner ⟨9981,by decide⟩) 136 (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) (⟨483093503,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9981_0_0v (by simp) n9981_0_0t1
private theorem n9981_0_0j2 : SpanFeatureComponent (atomOwner ⟨9981,by decide⟩) 136 (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) (⟨483093503,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9981_0_0v (by simp) n9981_0_0t2
private theorem n9981_0_0j3 : SpanFeatureComponent (atomOwner ⟨9981,by decide⟩) 136 (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) (⟨483093503,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9981_0_0v (by simp) n9981_0_0t3
private theorem n9981_0_0j5 : SpanFeatureComponent (atomOwner ⟨9981,by decide⟩) 136 (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) (⟨483093503,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9981_0_0v (by simp) n9981_0_0t5
private theorem n9981_0_0j6 : SpanFeatureComponent (atomOwner ⟨9981,by decide⟩) 136 (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) (⟨483093503,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9981_0_0v (fun _ => activeSpan136) n9981_0_0t6
private theorem n9981_0_0j7 : SpanFeatureComponent (atomOwner ⟨9981,by decide⟩) 136 (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) (⟨483093503,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9981_0_0v (by simp) n9981_0_0t7
private theorem n9981_0_0j8 : SpanFeatureComponent (atomOwner ⟨9981,by decide⟩) 136 (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) (⟨483093503,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9981_0_0v (by simp) n9981_0_0t8
private theorem n9981_0_0j9 : SpanFeatureComponent (atomOwner ⟨9981,by decide⟩) 136 (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) (⟨483093503,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9981_0_0v (by simp) n9981_0_0t9
private theorem n9981_0_0j4 : SpanFeatureComponent (atomOwner ⟨9981,by decide⟩) 136 (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) (⟨483093503,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9981_valid endpointValue9982_valid endpointPass9981_4
private theorem n9981_0_0j10 : SpanFeatureComponent (atomOwner ⟨9981,by decide⟩) 136 (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) (⟨483093503,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9981_valid endpointValue9982_valid endpointPass9981_10
theorem atomReplay9981 : Numerics.SpanFeatureBounds (atomOwner ⟨9981,by decide⟩) (atomSpan ⟨9981,by decide⟩) (atomLeft ⟨9981,by decide⟩) (atomRight ⟨9981,by decide⟩) := by
  have hs : atomSpan ⟨9981,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9981,by decide⟩ = (⟨3864637439,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9981,by decide⟩ = (⟨483093503,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9981_0_0j0
  · exact n9981_0_0j1
  · exact n9981_0_0j2
  · exact n9981_0_0j3
  · exact n9981_0_0j4
  · exact n9981_0_0j5
  · exact n9981_0_0j6
  · exact n9981_0_0j7
  · exact n9981_0_0j8
  · exact n9981_0_0j9
  · exact n9981_0_0j10
private theorem n9982_0_0j0 : SpanFeatureComponent (atomOwner ⟨9982,by decide⟩) 136 (⟨483093503,707788800,by decide,by decide⟩ : ℚ) (⟨143142911,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9982_0_0v (by simp) n9982_0_0t0
private theorem n9982_0_0j1 : SpanFeatureComponent (atomOwner ⟨9982,by decide⟩) 136 (⟨483093503,707788800,by decide,by decide⟩ : ℚ) (⟨143142911,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9982_0_0v (by simp) n9982_0_0t1
private theorem n9982_0_0j2 : SpanFeatureComponent (atomOwner ⟨9982,by decide⟩) 136 (⟨483093503,707788800,by decide,by decide⟩ : ℚ) (⟨143142911,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9982_0_0v (by simp) n9982_0_0t2
private theorem n9982_0_0j3 : SpanFeatureComponent (atomOwner ⟨9982,by decide⟩) 136 (⟨483093503,707788800,by decide,by decide⟩ : ℚ) (⟨143142911,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9982_0_0v (by simp) n9982_0_0t3
private theorem n9982_0_0j5 : SpanFeatureComponent (atomOwner ⟨9982,by decide⟩) 136 (⟨483093503,707788800,by decide,by decide⟩ : ℚ) (⟨143142911,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9982_0_0v (by simp) n9982_0_0t5
private theorem n9982_0_0j6 : SpanFeatureComponent (atomOwner ⟨9982,by decide⟩) 136 (⟨483093503,707788800,by decide,by decide⟩ : ℚ) (⟨143142911,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9982_0_0v (fun _ => activeSpan136) n9982_0_0t6
private theorem n9982_0_0j7 : SpanFeatureComponent (atomOwner ⟨9982,by decide⟩) 136 (⟨483093503,707788800,by decide,by decide⟩ : ℚ) (⟨143142911,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9982_0_0v (by simp) n9982_0_0t7
private theorem n9982_0_0j8 : SpanFeatureComponent (atomOwner ⟨9982,by decide⟩) 136 (⟨483093503,707788800,by decide,by decide⟩ : ℚ) (⟨143142911,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9982_0_0v (by simp) n9982_0_0t8
private theorem n9982_0_0j9 : SpanFeatureComponent (atomOwner ⟨9982,by decide⟩) 136 (⟨483093503,707788800,by decide,by decide⟩ : ℚ) (⟨143142911,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9982_0_0v (by simp) n9982_0_0t9
private theorem n9982_0_0j4 : SpanFeatureComponent (atomOwner ⟨9982,by decide⟩) 136 (⟨483093503,707788800,by decide,by decide⟩ : ℚ) (⟨143142911,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9982_valid endpointValue9983_valid endpointPass9982_4
private theorem n9982_0_0j10 : SpanFeatureComponent (atomOwner ⟨9982,by decide⟩) 136 (⟨483093503,707788800,by decide,by decide⟩ : ℚ) (⟨143142911,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9982_valid endpointValue9983_valid endpointPass9982_10
theorem atomReplay9982 : Numerics.SpanFeatureBounds (atomOwner ⟨9982,by decide⟩) (atomSpan ⟨9982,by decide⟩) (atomLeft ⟨9982,by decide⟩) (atomRight ⟨9982,by decide⟩) := by
  have hs : atomSpan ⟨9982,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9982,by decide⟩ = (⟨483093503,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9982,by decide⟩ = (⟨143142911,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9982_0_0j0
  · exact n9982_0_0j1
  · exact n9982_0_0j2
  · exact n9982_0_0j3
  · exact n9982_0_0j4
  · exact n9982_0_0j5
  · exact n9982_0_0j6
  · exact n9982_0_0j7
  · exact n9982_0_0j8
  · exact n9982_0_0j9
  · exact n9982_0_0j10
private theorem n9983_0_0j0 : SpanFeatureComponent (atomOwner ⟨9983,by decide⟩) 136 (⟨143142911,209715200,by decide,by decide⟩ : ℚ) (⟨60390143,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9983_0_0v (by simp) n9983_0_0t0
private theorem n9983_0_0j1 : SpanFeatureComponent (atomOwner ⟨9983,by decide⟩) 136 (⟨143142911,209715200,by decide,by decide⟩ : ℚ) (⟨60390143,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9983_0_0v (by simp) n9983_0_0t1
private theorem n9983_0_0j2 : SpanFeatureComponent (atomOwner ⟨9983,by decide⟩) 136 (⟨143142911,209715200,by decide,by decide⟩ : ℚ) (⟨60390143,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9983_0_0v (by simp) n9983_0_0t2
private theorem n9983_0_0j3 : SpanFeatureComponent (atomOwner ⟨9983,by decide⟩) 136 (⟨143142911,209715200,by decide,by decide⟩ : ℚ) (⟨60390143,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9983_0_0v (by simp) n9983_0_0t3
private theorem n9983_0_0j5 : SpanFeatureComponent (atomOwner ⟨9983,by decide⟩) 136 (⟨143142911,209715200,by decide,by decide⟩ : ℚ) (⟨60390143,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9983_0_0v (by simp) n9983_0_0t5
private theorem n9983_0_0j6 : SpanFeatureComponent (atomOwner ⟨9983,by decide⟩) 136 (⟨143142911,209715200,by decide,by decide⟩ : ℚ) (⟨60390143,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9983_0_0v (fun _ => activeSpan136) n9983_0_0t6
private theorem n9983_0_0j7 : SpanFeatureComponent (atomOwner ⟨9983,by decide⟩) 136 (⟨143142911,209715200,by decide,by decide⟩ : ℚ) (⟨60390143,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9983_0_0v (by simp) n9983_0_0t7
private theorem n9983_0_0j8 : SpanFeatureComponent (atomOwner ⟨9983,by decide⟩) 136 (⟨143142911,209715200,by decide,by decide⟩ : ℚ) (⟨60390143,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9983_0_0v (by simp) n9983_0_0t8
private theorem n9983_0_0j9 : SpanFeatureComponent (atomOwner ⟨9983,by decide⟩) 136 (⟨143142911,209715200,by decide,by decide⟩ : ℚ) (⟨60390143,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9983_0_0v (by simp) n9983_0_0t9
private theorem n9983_0_0j4 : SpanFeatureComponent (atomOwner ⟨9983,by decide⟩) 136 (⟨143142911,209715200,by decide,by decide⟩ : ℚ) (⟨60390143,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9983_valid endpointValue9984_valid endpointPass9983_4
private theorem n9983_0_0j10 : SpanFeatureComponent (atomOwner ⟨9983,by decide⟩) 136 (⟨143142911,209715200,by decide,by decide⟩ : ℚ) (⟨60390143,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9983_valid endpointValue9984_valid endpointPass9983_10
theorem atomReplay9983 : Numerics.SpanFeatureBounds (atomOwner ⟨9983,by decide⟩) (atomSpan ⟨9983,by decide⟩) (atomLeft ⟨9983,by decide⟩) (atomRight ⟨9983,by decide⟩) := by
  have hs : atomSpan ⟨9983,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9983,by decide⟩ = (⟨143142911,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9983,by decide⟩ = (⟨60390143,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9983_0_0j0
  · exact n9983_0_0j1
  · exact n9983_0_0j2
  · exact n9983_0_0j3
  · exact n9983_0_0j4
  · exact n9983_0_0j5
  · exact n9983_0_0j6
  · exact n9983_0_0j7
  · exact n9983_0_0j8
  · exact n9983_0_0j9
  · exact n9983_0_0j10

theorem replayPart311 : CoversIndices AtomReplayed 9952 9984 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9952 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9952
  · intro h
    exact atomReplay9953
  · intro h
    exact atomReplay9954
  · intro h
    exact atomReplay9955
  · intro h
    exact atomReplay9956
  · intro h
    exact atomReplay9957
  · intro h
    exact atomReplay9958
  · intro h
    exact atomReplay9959
  · intro h
    exact atomReplay9960
  · intro h
    exact atomReplay9961
  · intro h
    exact atomReplay9962
  · intro h
    exact atomReplay9963
  · intro h
    exact atomReplay9964
  · intro h
    exact atomReplay9965
  · intro h
    exact atomReplay9966
  · intro h
    exact atomReplay9967
  · intro h
    exact atomReplay9968
  · intro h
    exact atomReplay9969
  · intro h
    exact atomReplay9970
  · intro h
    exact atomReplay9971
  · intro h
    exact atomReplay9972
  · intro h
    exact atomReplay9973
  · intro h
    exact atomReplay9974
  · intro h
    exact atomReplay9975
  · intro h
    exact atomReplay9976
  · intro h
    exact atomReplay9977
  · intro h
    exact atomReplay9978
  · intro h
    exact atomReplay9979
  · intro h
    exact atomReplay9980
  · intro h
    exact atomReplay9981
  · intro h
    exact atomReplay9982
  · intro h
    exact atomReplay9983
end Frankl.CertificateFeature
