import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part380
import Frankl.CertificateFeatureReplay.Part378
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12160_0_0j0 : SpanFeatureComponent (atomOwner ⟨12160,by decide⟩) 140 (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12160_0_0v (by simp) n12160_0_0t0
private theorem n12160_0_0j1 : SpanFeatureComponent (atomOwner ⟨12160,by decide⟩) 140 (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12160_0_0v (by simp) n12160_0_0t1
private theorem n12160_0_0j2 : SpanFeatureComponent (atomOwner ⟨12160,by decide⟩) 140 (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12160_0_0v (by simp) n12160_0_0t2
private theorem n12160_0_0j3 : SpanFeatureComponent (atomOwner ⟨12160,by decide⟩) 140 (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12160_0_0v (by simp) n12160_0_0t3
private theorem n12160_0_0j5 : SpanFeatureComponent (atomOwner ⟨12160,by decide⟩) 140 (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12160_0_0v (by simp) n12160_0_0t5
private theorem n12160_0_0j6 : SpanFeatureComponent (atomOwner ⟨12160,by decide⟩) 140 (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12160_0_0v (fun _ => activeSpan140) n12160_0_0t6
private theorem n12160_0_0j7 : SpanFeatureComponent (atomOwner ⟨12160,by decide⟩) 140 (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12160_0_0v (by simp) n12160_0_0t7
private theorem n12160_0_0j8 : SpanFeatureComponent (atomOwner ⟨12160,by decide⟩) 140 (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12160_0_0v (by simp) n12160_0_0t8
private theorem n12160_0_0j9 : SpanFeatureComponent (atomOwner ⟨12160,by decide⟩) 140 (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12160_0_0v (by simp) n12160_0_0t9
private theorem n12160_0_0j4 : SpanFeatureComponent (atomOwner ⟨12160,by decide⟩) 140 (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12160_valid endpointValue12161_valid endpointPass12160_4
private theorem n12160_0_0j10 : SpanFeatureComponent (atomOwner ⟨12160,by decide⟩) 140 (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12160_valid endpointValue12161_valid endpointPass12160_10
theorem atomReplay12160 : Numerics.SpanFeatureBounds (atomOwner ⟨12160,by decide⟩) (atomSpan ⟨12160,by decide⟩) (atomLeft ⟨12160,by decide⟩) (atomRight ⟨12160,by decide⟩) := by
  have hs : atomSpan ⟨12160,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12160,by decide⟩ = (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12160,by decide⟩ = (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12160_0_0j0
  · exact n12160_0_0j1
  · exact n12160_0_0j2
  · exact n12160_0_0j3
  · exact n12160_0_0j4
  · exact n12160_0_0j5
  · exact n12160_0_0j6
  · exact n12160_0_0j7
  · exact n12160_0_0j8
  · exact n12160_0_0j9
  · exact n12160_0_0j10
private theorem n12161_0_0j0 : SpanFeatureComponent (atomOwner ⟨12161,by decide⟩) 140 (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) (⟨99691747,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12161_0_0v (by simp) n12161_0_0t0
private theorem n12161_0_0j1 : SpanFeatureComponent (atomOwner ⟨12161,by decide⟩) 140 (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) (⟨99691747,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12161_0_0v (by simp) n12161_0_0t1
private theorem n12161_0_0j2 : SpanFeatureComponent (atomOwner ⟨12161,by decide⟩) 140 (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) (⟨99691747,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12161_0_0v (by simp) n12161_0_0t2
private theorem n12161_0_0j3 : SpanFeatureComponent (atomOwner ⟨12161,by decide⟩) 140 (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) (⟨99691747,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12161_0_0v (by simp) n12161_0_0t3
private theorem n12161_0_0j5 : SpanFeatureComponent (atomOwner ⟨12161,by decide⟩) 140 (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) (⟨99691747,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12161_0_0v (by simp) n12161_0_0t5
private theorem n12161_0_0j6 : SpanFeatureComponent (atomOwner ⟨12161,by decide⟩) 140 (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) (⟨99691747,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12161_0_0v (fun _ => activeSpan140) n12161_0_0t6
private theorem n12161_0_0j7 : SpanFeatureComponent (atomOwner ⟨12161,by decide⟩) 140 (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) (⟨99691747,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12161_0_0v (by simp) n12161_0_0t7
private theorem n12161_0_0j8 : SpanFeatureComponent (atomOwner ⟨12161,by decide⟩) 140 (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) (⟨99691747,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12161_0_0v (by simp) n12161_0_0t8
private theorem n12161_0_0j9 : SpanFeatureComponent (atomOwner ⟨12161,by decide⟩) 140 (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) (⟨99691747,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12161_0_0v (by simp) n12161_0_0t9
private theorem n12161_0_0j4 : SpanFeatureComponent (atomOwner ⟨12161,by decide⟩) 140 (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) (⟨99691747,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12161_valid endpointValue12162_valid endpointPass12161_4
private theorem n12161_0_0j10 : SpanFeatureComponent (atomOwner ⟨12161,by decide⟩) 140 (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) (⟨99691747,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12161_valid endpointValue12162_valid endpointPass12161_10
theorem atomReplay12161 : Numerics.SpanFeatureBounds (atomOwner ⟨12161,by decide⟩) (atomSpan ⟨12161,by decide⟩) (atomLeft ⟨12161,by decide⟩) (atomRight ⟨12161,by decide⟩) := by
  have hs : atomSpan ⟨12161,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12161,by decide⟩ = (⟨1181519679,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12161,by decide⟩ = (⟨99691747,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12161_0_0j0
  · exact n12161_0_0j1
  · exact n12161_0_0j2
  · exact n12161_0_0j3
  · exact n12161_0_0j4
  · exact n12161_0_0j5
  · exact n12161_0_0j6
  · exact n12161_0_0j7
  · exact n12161_0_0j8
  · exact n12161_0_0j9
  · exact n12161_0_0j10
private theorem n12162_0_0j0 : SpanFeatureComponent (atomOwner ⟨12162,by decide⟩) 140 (⟨99691747,141557760,by decide,by decide⟩ : ℚ) (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12162_0_0v (by simp) n12162_0_0t0
private theorem n12162_0_0j1 : SpanFeatureComponent (atomOwner ⟨12162,by decide⟩) 140 (⟨99691747,141557760,by decide,by decide⟩ : ℚ) (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12162_0_0v (by simp) n12162_0_0t1
private theorem n12162_0_0j2 : SpanFeatureComponent (atomOwner ⟨12162,by decide⟩) 140 (⟨99691747,141557760,by decide,by decide⟩ : ℚ) (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12162_0_0v (by simp) n12162_0_0t2
private theorem n12162_0_0j3 : SpanFeatureComponent (atomOwner ⟨12162,by decide⟩) 140 (⟨99691747,141557760,by decide,by decide⟩ : ℚ) (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12162_0_0v (by simp) n12162_0_0t3
private theorem n12162_0_0j5 : SpanFeatureComponent (atomOwner ⟨12162,by decide⟩) 140 (⟨99691747,141557760,by decide,by decide⟩ : ℚ) (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12162_0_0v (by simp) n12162_0_0t5
private theorem n12162_0_0j6 : SpanFeatureComponent (atomOwner ⟨12162,by decide⟩) 140 (⟨99691747,141557760,by decide,by decide⟩ : ℚ) (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12162_0_0v (fun _ => activeSpan140) n12162_0_0t6
private theorem n12162_0_0j7 : SpanFeatureComponent (atomOwner ⟨12162,by decide⟩) 140 (⟨99691747,141557760,by decide,by decide⟩ : ℚ) (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12162_0_0v (by simp) n12162_0_0t7
private theorem n12162_0_0j8 : SpanFeatureComponent (atomOwner ⟨12162,by decide⟩) 140 (⟨99691747,141557760,by decide,by decide⟩ : ℚ) (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12162_0_0v (by simp) n12162_0_0t8
private theorem n12162_0_0j9 : SpanFeatureComponent (atomOwner ⟨12162,by decide⟩) 140 (⟨99691747,141557760,by decide,by decide⟩ : ℚ) (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12162_0_0v (by simp) n12162_0_0t9
private theorem n12162_0_0j4 : SpanFeatureComponent (atomOwner ⟨12162,by decide⟩) 140 (⟨99691747,141557760,by decide,by decide⟩ : ℚ) (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12162_valid endpointValue12163_valid endpointPass12162_4
private theorem n12162_0_0j10 : SpanFeatureComponent (atomOwner ⟨12162,by decide⟩) 140 (⟨99691747,141557760,by decide,by decide⟩ : ℚ) (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12162_valid endpointValue12163_valid endpointPass12162_10
theorem atomReplay12162 : Numerics.SpanFeatureBounds (atomOwner ⟨12162,by decide⟩) (atomSpan ⟨12162,by decide⟩) (atomLeft ⟨12162,by decide⟩) (atomRight ⟨12162,by decide⟩) := by
  have hs : atomSpan ⟨12162,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12162,by decide⟩ = (⟨99691747,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12162,by decide⟩ = (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12162_0_0j0
  · exact n12162_0_0j1
  · exact n12162_0_0j2
  · exact n12162_0_0j3
  · exact n12162_0_0j4
  · exact n12162_0_0j5
  · exact n12162_0_0j6
  · exact n12162_0_0j7
  · exact n12162_0_0j8
  · exact n12162_0_0j9
  · exact n12162_0_0j10
private theorem n12163_0_0j0 : SpanFeatureComponent (atomOwner ⟨12163,by decide⟩) 140 (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) (⟨29538899,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12163_0_0v (by simp) n12163_0_0t0
private theorem n12163_0_0j1 : SpanFeatureComponent (atomOwner ⟨12163,by decide⟩) 140 (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) (⟨29538899,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12163_0_0v (by simp) n12163_0_0t1
private theorem n12163_0_0j2 : SpanFeatureComponent (atomOwner ⟨12163,by decide⟩) 140 (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) (⟨29538899,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12163_0_0v (by simp) n12163_0_0t2
private theorem n12163_0_0j3 : SpanFeatureComponent (atomOwner ⟨12163,by decide⟩) 140 (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) (⟨29538899,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12163_0_0v (by simp) n12163_0_0t3
private theorem n12163_0_0j5 : SpanFeatureComponent (atomOwner ⟨12163,by decide⟩) 140 (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) (⟨29538899,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12163_0_0v (by simp) n12163_0_0t5
private theorem n12163_0_0j6 : SpanFeatureComponent (atomOwner ⟨12163,by decide⟩) 140 (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) (⟨29538899,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12163_0_0v (fun _ => activeSpan140) n12163_0_0t6
private theorem n12163_0_0j7 : SpanFeatureComponent (atomOwner ⟨12163,by decide⟩) 140 (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) (⟨29538899,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12163_0_0v (by simp) n12163_0_0t7
private theorem n12163_0_0j8 : SpanFeatureComponent (atomOwner ⟨12163,by decide⟩) 140 (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) (⟨29538899,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12163_0_0v (by simp) n12163_0_0t8
private theorem n12163_0_0j9 : SpanFeatureComponent (atomOwner ⟨12163,by decide⟩) 140 (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) (⟨29538899,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12163_0_0v (by simp) n12163_0_0t9
private theorem n12163_0_0j4 : SpanFeatureComponent (atomOwner ⟨12163,by decide⟩) 140 (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) (⟨29538899,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12163_valid endpointValue12164_valid endpointPass12163_4
private theorem n12163_0_0j10 : SpanFeatureComponent (atomOwner ⟨12163,by decide⟩) 140 (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) (⟨29538899,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12163_valid endpointValue12164_valid endpointPass12163_10
theorem atomReplay12163 : Numerics.SpanFeatureBounds (atomOwner ⟨12163,by decide⟩) (atomSpan ⟨12163,by decide⟩) (atomLeft ⟨12163,by decide⟩) (atomRight ⟨12163,by decide⟩) := by
  have hs : atomSpan ⟨12163,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12163,by decide⟩ = (⟨31901685571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12163,by decide⟩ = (⟨29538899,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12163_0_0j0
  · exact n12163_0_0j1
  · exact n12163_0_0j2
  · exact n12163_0_0j3
  · exact n12163_0_0j4
  · exact n12163_0_0j5
  · exact n12163_0_0j6
  · exact n12163_0_0j7
  · exact n12163_0_0j8
  · exact n12163_0_0j9
  · exact n12163_0_0j10
private theorem n12164_0_0j0 : SpanFeatureComponent (atomOwner ⟨12164,by decide⟩) 140 (⟨29538899,41943040,by decide,by decide⟩ : ℚ) (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12164_0_0v (by simp) n12164_0_0t0
private theorem n12164_0_0j1 : SpanFeatureComponent (atomOwner ⟨12164,by decide⟩) 140 (⟨29538899,41943040,by decide,by decide⟩ : ℚ) (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12164_0_0v (by simp) n12164_0_0t1
private theorem n12164_0_0j2 : SpanFeatureComponent (atomOwner ⟨12164,by decide⟩) 140 (⟨29538899,41943040,by decide,by decide⟩ : ℚ) (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12164_0_0v (by simp) n12164_0_0t2
private theorem n12164_0_0j3 : SpanFeatureComponent (atomOwner ⟨12164,by decide⟩) 140 (⟨29538899,41943040,by decide,by decide⟩ : ℚ) (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12164_0_0v (by simp) n12164_0_0t3
private theorem n12164_0_0j5 : SpanFeatureComponent (atomOwner ⟨12164,by decide⟩) 140 (⟨29538899,41943040,by decide,by decide⟩ : ℚ) (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12164_0_0v (by simp) n12164_0_0t5
private theorem n12164_0_0j6 : SpanFeatureComponent (atomOwner ⟨12164,by decide⟩) 140 (⟨29538899,41943040,by decide,by decide⟩ : ℚ) (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12164_0_0v (fun _ => activeSpan140) n12164_0_0t6
private theorem n12164_0_0j7 : SpanFeatureComponent (atomOwner ⟨12164,by decide⟩) 140 (⟨29538899,41943040,by decide,by decide⟩ : ℚ) (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12164_0_0v (by simp) n12164_0_0t7
private theorem n12164_0_0j8 : SpanFeatureComponent (atomOwner ⟨12164,by decide⟩) 140 (⟨29538899,41943040,by decide,by decide⟩ : ℚ) (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12164_0_0v (by simp) n12164_0_0t8
private theorem n12164_0_0j9 : SpanFeatureComponent (atomOwner ⟨12164,by decide⟩) 140 (⟨29538899,41943040,by decide,by decide⟩ : ℚ) (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12164_0_0v (by simp) n12164_0_0t9
private theorem n12164_0_0j4 : SpanFeatureComponent (atomOwner ⟨12164,by decide⟩) 140 (⟨29538899,41943040,by decide,by decide⟩ : ℚ) (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12164_valid endpointValue12165_valid endpointPass12164_4
private theorem n12164_0_0j10 : SpanFeatureComponent (atomOwner ⟨12164,by decide⟩) 140 (⟨29538899,41943040,by decide,by decide⟩ : ℚ) (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12164_valid endpointValue12165_valid endpointPass12164_10
theorem atomReplay12164 : Numerics.SpanFeatureBounds (atomOwner ⟨12164,by decide⟩) (atomSpan ⟨12164,by decide⟩) (atomLeft ⟨12164,by decide⟩) (atomRight ⟨12164,by decide⟩) := by
  have hs : atomSpan ⟨12164,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12164,by decide⟩ = (⟨29538899,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12164,by decide⟩ = (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12164_0_0j0
  · exact n12164_0_0j1
  · exact n12164_0_0j2
  · exact n12164_0_0j3
  · exact n12164_0_0j4
  · exact n12164_0_0j5
  · exact n12164_0_0j6
  · exact n12164_0_0j7
  · exact n12164_0_0j8
  · exact n12164_0_0j9
  · exact n12164_0_0j10
private theorem n12165_0_0j0 : SpanFeatureComponent (atomOwner ⟨12165,by decide⟩) 140 (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) (⟨62309879,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12165_0_0v (by simp) n12165_0_0t0
private theorem n12165_0_0j1 : SpanFeatureComponent (atomOwner ⟨12165,by decide⟩) 140 (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) (⟨62309879,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12165_0_0v (by simp) n12165_0_0t1
private theorem n12165_0_0j2 : SpanFeatureComponent (atomOwner ⟨12165,by decide⟩) 140 (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) (⟨62309879,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12165_0_0v (by simp) n12165_0_0t2
private theorem n12165_0_0j3 : SpanFeatureComponent (atomOwner ⟨12165,by decide⟩) 140 (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) (⟨62309879,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12165_0_0v (by simp) n12165_0_0t3
private theorem n12165_0_0j5 : SpanFeatureComponent (atomOwner ⟨12165,by decide⟩) 140 (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) (⟨62309879,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12165_0_0v (by simp) n12165_0_0t5
private theorem n12165_0_0j6 : SpanFeatureComponent (atomOwner ⟨12165,by decide⟩) 140 (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) (⟨62309879,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12165_0_0v (fun _ => activeSpan140) n12165_0_0t6
private theorem n12165_0_0j7 : SpanFeatureComponent (atomOwner ⟨12165,by decide⟩) 140 (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) (⟨62309879,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12165_0_0v (by simp) n12165_0_0t7
private theorem n12165_0_0j8 : SpanFeatureComponent (atomOwner ⟨12165,by decide⟩) 140 (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) (⟨62309879,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12165_0_0v (by simp) n12165_0_0t8
private theorem n12165_0_0j9 : SpanFeatureComponent (atomOwner ⟨12165,by decide⟩) 140 (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) (⟨62309879,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12165_0_0v (by simp) n12165_0_0t9
private theorem n12165_0_0j4 : SpanFeatureComponent (atomOwner ⟨12165,by decide⟩) 140 (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) (⟨62309879,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12165_valid endpointValue12166_valid endpointPass12165_4
private theorem n12165_0_0j10 : SpanFeatureComponent (atomOwner ⟨12165,by decide⟩) 140 (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) (⟨62309879,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12165_valid endpointValue12166_valid endpointPass12165_10
theorem atomReplay12165 : Numerics.SpanFeatureBounds (atomOwner ⟨12165,by decide⟩) (atomSpan ⟨12165,by decide⟩) (atomLeft ⟨12165,by decide⟩) (atomRight ⟨12165,by decide⟩) := by
  have hs : atomSpan ⟨12165,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12165,by decide⟩ = (⟨31902335081,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12165,by decide⟩ = (⟨62309879,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12165_0_0j0
  · exact n12165_0_0j1
  · exact n12165_0_0j2
  · exact n12165_0_0j3
  · exact n12165_0_0j4
  · exact n12165_0_0j5
  · exact n12165_0_0j6
  · exact n12165_0_0j7
  · exact n12165_0_0j8
  · exact n12165_0_0j9
  · exact n12165_0_0j10
private theorem n12166_0_0j0 : SpanFeatureComponent (atomOwner ⟨12166,by decide⟩) 140 (⟨62309879,88473600,by decide,by decide⟩ : ℚ) (⟨236318369,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12166_0_0v (by simp) n12166_0_0t0
private theorem n12166_0_0j1 : SpanFeatureComponent (atomOwner ⟨12166,by decide⟩) 140 (⟨62309879,88473600,by decide,by decide⟩ : ℚ) (⟨236318369,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12166_0_0v (by simp) n12166_0_0t1
private theorem n12166_0_0j2 : SpanFeatureComponent (atomOwner ⟨12166,by decide⟩) 140 (⟨62309879,88473600,by decide,by decide⟩ : ℚ) (⟨236318369,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12166_0_0v (by simp) n12166_0_0t2
private theorem n12166_0_0j3 : SpanFeatureComponent (atomOwner ⟨12166,by decide⟩) 140 (⟨62309879,88473600,by decide,by decide⟩ : ℚ) (⟨236318369,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12166_0_0v (by simp) n12166_0_0t3
private theorem n12166_0_0j5 : SpanFeatureComponent (atomOwner ⟨12166,by decide⟩) 140 (⟨62309879,88473600,by decide,by decide⟩ : ℚ) (⟨236318369,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12166_0_0v (by simp) n12166_0_0t5
private theorem n12166_0_0j6 : SpanFeatureComponent (atomOwner ⟨12166,by decide⟩) 140 (⟨62309879,88473600,by decide,by decide⟩ : ℚ) (⟨236318369,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12166_0_0v (fun _ => activeSpan140) n12166_0_0t6
private theorem n12166_0_0j7 : SpanFeatureComponent (atomOwner ⟨12166,by decide⟩) 140 (⟨62309879,88473600,by decide,by decide⟩ : ℚ) (⟨236318369,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12166_0_0v (by simp) n12166_0_0t7
private theorem n12166_0_0j8 : SpanFeatureComponent (atomOwner ⟨12166,by decide⟩) 140 (⟨62309879,88473600,by decide,by decide⟩ : ℚ) (⟨236318369,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12166_0_0v (by simp) n12166_0_0t8
private theorem n12166_0_0j9 : SpanFeatureComponent (atomOwner ⟨12166,by decide⟩) 140 (⟨62309879,88473600,by decide,by decide⟩ : ℚ) (⟨236318369,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12166_0_0v (by simp) n12166_0_0t9
private theorem n12166_0_0j4 : SpanFeatureComponent (atomOwner ⟨12166,by decide⟩) 140 (⟨62309879,88473600,by decide,by decide⟩ : ℚ) (⟨236318369,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12166_valid endpointValue12167_valid endpointPass12166_4
private theorem n12166_0_0j10 : SpanFeatureComponent (atomOwner ⟨12166,by decide⟩) 140 (⟨62309879,88473600,by decide,by decide⟩ : ℚ) (⟨236318369,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12166_valid endpointValue12167_valid endpointPass12166_10
theorem atomReplay12166 : Numerics.SpanFeatureBounds (atomOwner ⟨12166,by decide⟩) (atomSpan ⟨12166,by decide⟩) (atomLeft ⟨12166,by decide⟩) (atomRight ⟨12166,by decide⟩) := by
  have hs : atomSpan ⟨12166,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12166,by decide⟩ = (⟨62309879,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12166,by decide⟩ = (⟨236318369,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12166_0_0j0
  · exact n12166_0_0j1
  · exact n12166_0_0j2
  · exact n12166_0_0j3
  · exact n12166_0_0j4
  · exact n12166_0_0j5
  · exact n12166_0_0j6
  · exact n12166_0_0j7
  · exact n12166_0_0j8
  · exact n12166_0_0j9
  · exact n12166_0_0j10
private theorem n12167_0_0j0 : SpanFeatureComponent (atomOwner ⟨12167,by decide⟩) 140 (⟨236318369,335544320,by decide,by decide⟩ : ℚ) (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12167_0_0v (by simp) n12167_0_0t0
private theorem n12167_0_0j1 : SpanFeatureComponent (atomOwner ⟨12167,by decide⟩) 140 (⟨236318369,335544320,by decide,by decide⟩ : ℚ) (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12167_0_0v (by simp) n12167_0_0t1
private theorem n12167_0_0j2 : SpanFeatureComponent (atomOwner ⟨12167,by decide⟩) 140 (⟨236318369,335544320,by decide,by decide⟩ : ℚ) (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12167_0_0v (by simp) n12167_0_0t2
private theorem n12167_0_0j3 : SpanFeatureComponent (atomOwner ⟨12167,by decide⟩) 140 (⟨236318369,335544320,by decide,by decide⟩ : ℚ) (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12167_0_0v (by simp) n12167_0_0t3
private theorem n12167_0_0j5 : SpanFeatureComponent (atomOwner ⟨12167,by decide⟩) 140 (⟨236318369,335544320,by decide,by decide⟩ : ℚ) (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12167_0_0v (by simp) n12167_0_0t5
private theorem n12167_0_0j6 : SpanFeatureComponent (atomOwner ⟨12167,by decide⟩) 140 (⟨236318369,335544320,by decide,by decide⟩ : ℚ) (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12167_0_0v (fun _ => activeSpan140) n12167_0_0t6
private theorem n12167_0_0j7 : SpanFeatureComponent (atomOwner ⟨12167,by decide⟩) 140 (⟨236318369,335544320,by decide,by decide⟩ : ℚ) (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12167_0_0v (by simp) n12167_0_0t7
private theorem n12167_0_0j8 : SpanFeatureComponent (atomOwner ⟨12167,by decide⟩) 140 (⟨236318369,335544320,by decide,by decide⟩ : ℚ) (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12167_0_0v (by simp) n12167_0_0t8
private theorem n12167_0_0j9 : SpanFeatureComponent (atomOwner ⟨12167,by decide⟩) 140 (⟨236318369,335544320,by decide,by decide⟩ : ℚ) (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12167_0_0v (by simp) n12167_0_0t9
private theorem n12167_0_0j4 : SpanFeatureComponent (atomOwner ⟨12167,by decide⟩) 140 (⟨236318369,335544320,by decide,by decide⟩ : ℚ) (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12167_valid endpointValue12168_valid endpointPass12167_4
private theorem n12167_0_0j10 : SpanFeatureComponent (atomOwner ⟨12167,by decide⟩) 140 (⟨236318369,335544320,by decide,by decide⟩ : ℚ) (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12167_valid endpointValue12168_valid endpointPass12167_10
theorem atomReplay12167 : Numerics.SpanFeatureBounds (atomOwner ⟨12167,by decide⟩) (atomSpan ⟨12167,by decide⟩) (atomLeft ⟨12167,by decide⟩) (atomRight ⟨12167,by decide⟩) := by
  have hs : atomSpan ⟨12167,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12167,by decide⟩ = (⟨236318369,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12167,by decide⟩ = (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12167_0_0j0
  · exact n12167_0_0j1
  · exact n12167_0_0j2
  · exact n12167_0_0j3
  · exact n12167_0_0j4
  · exact n12167_0_0j5
  · exact n12167_0_0j6
  · exact n12167_0_0j7
  · exact n12167_0_0j8
  · exact n12167_0_0j9
  · exact n12167_0_0j10
private theorem n12168_0_0j0 : SpanFeatureComponent (atomOwner ⟨12168,by decide⟩) 140 (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12168_0_0v (by simp) n12168_0_0t0
private theorem n12168_0_0j1 : SpanFeatureComponent (atomOwner ⟨12168,by decide⟩) 140 (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12168_0_0v (by simp) n12168_0_0t1
private theorem n12168_0_0j2 : SpanFeatureComponent (atomOwner ⟨12168,by decide⟩) 140 (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12168_0_0v (by simp) n12168_0_0t2
private theorem n12168_0_0j3 : SpanFeatureComponent (atomOwner ⟨12168,by decide⟩) 140 (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12168_0_0v (by simp) n12168_0_0t3
private theorem n12168_0_0j5 : SpanFeatureComponent (atomOwner ⟨12168,by decide⟩) 140 (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12168_0_0v (by simp) n12168_0_0t5
private theorem n12168_0_0j6 : SpanFeatureComponent (atomOwner ⟨12168,by decide⟩) 140 (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12168_0_0v (fun _ => activeSpan140) n12168_0_0t6
private theorem n12168_0_0j7 : SpanFeatureComponent (atomOwner ⟨12168,by decide⟩) 140 (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12168_0_0v (by simp) n12168_0_0t7
private theorem n12168_0_0j8 : SpanFeatureComponent (atomOwner ⟨12168,by decide⟩) 140 (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12168_0_0v (by simp) n12168_0_0t8
private theorem n12168_0_0j9 : SpanFeatureComponent (atomOwner ⟨12168,by decide⟩) 140 (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12168_0_0v (by simp) n12168_0_0t9
private theorem n12168_0_0j4 : SpanFeatureComponent (atomOwner ⟨12168,by decide⟩) 140 (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12168_valid endpointValue12169_valid endpointPass12168_4
private theorem n12168_0_0j10 : SpanFeatureComponent (atomOwner ⟨12168,by decide⟩) 140 (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12168_valid endpointValue12169_valid endpointPass12168_10
theorem atomReplay12168 : Numerics.SpanFeatureBounds (atomOwner ⟨12168,by decide⟩) (atomSpan ⟨12168,by decide⟩) (atomLeft ⟨12168,by decide⟩) (atomRight ⟨12168,by decide⟩) := by
  have hs : atomSpan ⟨12168,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12168,by decide⟩ = (⟨3987912547,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12168,by decide⟩ = (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12168_0_0j0
  · exact n12168_0_0j1
  · exact n12168_0_0j2
  · exact n12168_0_0j3
  · exact n12168_0_0j4
  · exact n12168_0_0j5
  · exact n12168_0_0j6
  · exact n12168_0_0j7
  · exact n12168_0_0j8
  · exact n12168_0_0j9
  · exact n12168_0_0j10
private theorem n12169_0_0j0 : SpanFeatureComponent (atomOwner ⟨12169,by decide⟩) 140 (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) (⟨18462927,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12169_0_0v (by simp) n12169_0_0t0
private theorem n12169_0_0j1 : SpanFeatureComponent (atomOwner ⟨12169,by decide⟩) 140 (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) (⟨18462927,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12169_0_0v (by simp) n12169_0_0t1
private theorem n12169_0_0j2 : SpanFeatureComponent (atomOwner ⟨12169,by decide⟩) 140 (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) (⟨18462927,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12169_0_0v (by simp) n12169_0_0t2
private theorem n12169_0_0j3 : SpanFeatureComponent (atomOwner ⟨12169,by decide⟩) 140 (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) (⟨18462927,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12169_0_0v (by simp) n12169_0_0t3
private theorem n12169_0_0j5 : SpanFeatureComponent (atomOwner ⟨12169,by decide⟩) 140 (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) (⟨18462927,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12169_0_0v (by simp) n12169_0_0t5
private theorem n12169_0_0j6 : SpanFeatureComponent (atomOwner ⟨12169,by decide⟩) 140 (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) (⟨18462927,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12169_0_0v (fun _ => activeSpan140) n12169_0_0t6
private theorem n12169_0_0j7 : SpanFeatureComponent (atomOwner ⟨12169,by decide⟩) 140 (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) (⟨18462927,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12169_0_0v (by simp) n12169_0_0t7
private theorem n12169_0_0j8 : SpanFeatureComponent (atomOwner ⟨12169,by decide⟩) 140 (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) (⟨18462927,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12169_0_0v (by simp) n12169_0_0t8
private theorem n12169_0_0j9 : SpanFeatureComponent (atomOwner ⟨12169,by decide⟩) 140 (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) (⟨18462927,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12169_0_0v (by simp) n12169_0_0t9
private theorem n12169_0_0j4 : SpanFeatureComponent (atomOwner ⟨12169,by decide⟩) 140 (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) (⟨18462927,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12169_valid endpointValue12170_valid endpointPass12169_4
private theorem n12169_0_0j10 : SpanFeatureComponent (atomOwner ⟨12169,by decide⟩) 140 (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) (⟨18462927,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12169_valid endpointValue12170_valid endpointPass12169_10
theorem atomReplay12169 : Numerics.SpanFeatureBounds (atomOwner ⟨12169,by decide⟩) (atomSpan ⟨12169,by decide⟩) (atomLeft ⟨12169,by decide⟩) (atomRight ⟨12169,by decide⟩) := by
  have hs : atomSpan ⟨12169,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12169,by decide⟩ = (⟨1276144789,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12169,by decide⟩ = (⟨18462927,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12169_0_0j0
  · exact n12169_0_0j1
  · exact n12169_0_0j2
  · exact n12169_0_0j3
  · exact n12169_0_0j4
  · exact n12169_0_0j5
  · exact n12169_0_0j6
  · exact n12169_0_0j7
  · exact n12169_0_0j8
  · exact n12169_0_0j9
  · exact n12169_0_0j10
private theorem n12170_0_0j0 : SpanFeatureComponent (atomOwner ⟨12170,by decide⟩) 140 (⟨18462927,26214400,by decide,by decide⟩ : ℚ) (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12170_0_0v (by simp) n12170_0_0t0
private theorem n12170_0_0j1 : SpanFeatureComponent (atomOwner ⟨12170,by decide⟩) 140 (⟨18462927,26214400,by decide,by decide⟩ : ℚ) (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12170_0_0v (by simp) n12170_0_0t1
private theorem n12170_0_0j2 : SpanFeatureComponent (atomOwner ⟨12170,by decide⟩) 140 (⟨18462927,26214400,by decide,by decide⟩ : ℚ) (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12170_0_0v (by simp) n12170_0_0t2
private theorem n12170_0_0j3 : SpanFeatureComponent (atomOwner ⟨12170,by decide⟩) 140 (⟨18462927,26214400,by decide,by decide⟩ : ℚ) (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12170_0_0v (by simp) n12170_0_0t3
private theorem n12170_0_0j5 : SpanFeatureComponent (atomOwner ⟨12170,by decide⟩) 140 (⟨18462927,26214400,by decide,by decide⟩ : ℚ) (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12170_0_0v (by simp) n12170_0_0t5
private theorem n12170_0_0j6 : SpanFeatureComponent (atomOwner ⟨12170,by decide⟩) 140 (⟨18462927,26214400,by decide,by decide⟩ : ℚ) (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12170_0_0v (fun _ => activeSpan140) n12170_0_0t6
private theorem n12170_0_0j7 : SpanFeatureComponent (atomOwner ⟨12170,by decide⟩) 140 (⟨18462927,26214400,by decide,by decide⟩ : ℚ) (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12170_0_0v (by simp) n12170_0_0t7
private theorem n12170_0_0j8 : SpanFeatureComponent (atomOwner ⟨12170,by decide⟩) 140 (⟨18462927,26214400,by decide,by decide⟩ : ℚ) (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12170_0_0v (by simp) n12170_0_0t8
private theorem n12170_0_0j9 : SpanFeatureComponent (atomOwner ⟨12170,by decide⟩) 140 (⟨18462927,26214400,by decide,by decide⟩ : ℚ) (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12170_0_0v (by simp) n12170_0_0t9
private theorem n12170_0_0j4 : SpanFeatureComponent (atomOwner ⟨12170,by decide⟩) 140 (⟨18462927,26214400,by decide,by decide⟩ : ℚ) (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12170_valid endpointValue12171_valid endpointPass12170_4
private theorem n12170_0_0j10 : SpanFeatureComponent (atomOwner ⟨12170,by decide⟩) 140 (⟨18462927,26214400,by decide,by decide⟩ : ℚ) (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12170_valid endpointValue12171_valid endpointPass12170_10
theorem atomReplay12170 : Numerics.SpanFeatureBounds (atomOwner ⟨12170,by decide⟩) (atomSpan ⟨12170,by decide⟩) (atomLeft ⟨12170,by decide⟩) (atomRight ⟨12170,by decide⟩) := by
  have hs : atomSpan ⟨12170,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12170,by decide⟩ = (⟨18462927,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12170,by decide⟩ = (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12170_0_0j0
  · exact n12170_0_0j1
  · exact n12170_0_0j2
  · exact n12170_0_0j3
  · exact n12170_0_0j4
  · exact n12170_0_0j5
  · exact n12170_0_0j6
  · exact n12170_0_0j7
  · exact n12170_0_0j8
  · exact n12170_0_0j9
  · exact n12170_0_0j10
private theorem n12171_0_0j0 : SpanFeatureComponent (atomOwner ⟨12171,by decide⟩) 140 (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12171_0_0v (by simp) n12171_0_0t0
private theorem n12171_0_0j1 : SpanFeatureComponent (atomOwner ⟨12171,by decide⟩) 140 (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12171_0_0v (by simp) n12171_0_0t1
private theorem n12171_0_0j2 : SpanFeatureComponent (atomOwner ⟨12171,by decide⟩) 140 (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12171_0_0v (by simp) n12171_0_0t2
private theorem n12171_0_0j3 : SpanFeatureComponent (atomOwner ⟨12171,by decide⟩) 140 (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12171_0_0v (by simp) n12171_0_0t3
private theorem n12171_0_0j5 : SpanFeatureComponent (atomOwner ⟨12171,by decide⟩) 140 (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12171_0_0v (by simp) n12171_0_0t5
private theorem n12171_0_0j6 : SpanFeatureComponent (atomOwner ⟨12171,by decide⟩) 140 (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12171_0_0v (fun _ => activeSpan140) n12171_0_0t6
private theorem n12171_0_0j7 : SpanFeatureComponent (atomOwner ⟨12171,by decide⟩) 140 (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12171_0_0v (by simp) n12171_0_0t7
private theorem n12171_0_0j8 : SpanFeatureComponent (atomOwner ⟨12171,by decide⟩) 140 (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12171_0_0v (by simp) n12171_0_0t8
private theorem n12171_0_0j9 : SpanFeatureComponent (atomOwner ⟨12171,by decide⟩) 140 (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12171_0_0v (by simp) n12171_0_0t9
private theorem n12171_0_0j4 : SpanFeatureComponent (atomOwner ⟨12171,by decide⟩) 140 (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12171_valid endpointValue12172_valid endpointPass12171_4
private theorem n12171_0_0j10 : SpanFeatureComponent (atomOwner ⟨12171,by decide⟩) 140 (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12171_valid endpointValue12172_valid endpointPass12171_10
theorem atomReplay12171 : Numerics.SpanFeatureBounds (atomOwner ⟨12171,by decide⟩) (atomSpan ⟨12171,by decide⟩) (atomLeft ⟨12171,by decide⟩) (atomRight ⟨12171,by decide⟩) := by
  have hs : atomSpan ⟨12171,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12171,by decide⟩ = (⟨797614261,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12171,by decide⟩ = (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12171_0_0j0
  · exact n12171_0_0j1
  · exact n12171_0_0j2
  · exact n12171_0_0j3
  · exact n12171_0_0j4
  · exact n12171_0_0j5
  · exact n12171_0_0j6
  · exact n12171_0_0j7
  · exact n12171_0_0j8
  · exact n12171_0_0j9
  · exact n12171_0_0j10
private theorem n12172_0_0j0 : SpanFeatureComponent (atomOwner ⟨12172,by decide⟩) 140 (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) (⟨1557871,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12172_0_0v (by simp) n12172_0_0t0
private theorem n12172_0_0j1 : SpanFeatureComponent (atomOwner ⟨12172,by decide⟩) 140 (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) (⟨1557871,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12172_0_0v (by simp) n12172_0_0t1
private theorem n12172_0_0j2 : SpanFeatureComponent (atomOwner ⟨12172,by decide⟩) 140 (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) (⟨1557871,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12172_0_0v (by simp) n12172_0_0t2
private theorem n12172_0_0j3 : SpanFeatureComponent (atomOwner ⟨12172,by decide⟩) 140 (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) (⟨1557871,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12172_0_0v (by simp) n12172_0_0t3
private theorem n12172_0_0j5 : SpanFeatureComponent (atomOwner ⟨12172,by decide⟩) 140 (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) (⟨1557871,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12172_0_0v (by simp) n12172_0_0t5
private theorem n12172_0_0j6 : SpanFeatureComponent (atomOwner ⟨12172,by decide⟩) 140 (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) (⟨1557871,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12172_0_0v (fun _ => activeSpan140) n12172_0_0t6
private theorem n12172_0_0j7 : SpanFeatureComponent (atomOwner ⟨12172,by decide⟩) 140 (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) (⟨1557871,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12172_0_0v (by simp) n12172_0_0t7
private theorem n12172_0_0j8 : SpanFeatureComponent (atomOwner ⟨12172,by decide⟩) 140 (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) (⟨1557871,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12172_0_0v (by simp) n12172_0_0t8
private theorem n12172_0_0j9 : SpanFeatureComponent (atomOwner ⟨12172,by decide⟩) 140 (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) (⟨1557871,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12172_0_0v (by simp) n12172_0_0t9
private theorem n12172_0_0j4 : SpanFeatureComponent (atomOwner ⟨12172,by decide⟩) 140 (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) (⟨1557871,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12172_valid endpointValue12173_valid endpointPass12172_4
private theorem n12172_0_0j10 : SpanFeatureComponent (atomOwner ⟨12172,by decide⟩) 140 (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) (⟨1557871,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12172_valid endpointValue12173_valid endpointPass12172_10
theorem atomReplay12172 : Numerics.SpanFeatureBounds (atomOwner ⟨12172,by decide⟩) (atomSpan ⟨12172,by decide⟩) (atomLeft ⟨12172,by decide⟩) (atomRight ⟨12172,by decide⟩) := by
  have hs : atomSpan ⟨12172,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12172,by decide⟩ = (⟨1181662403,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12172,by decide⟩ = (⟨1557871,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12172_0_0j0
  · exact n12172_0_0j1
  · exact n12172_0_0j2
  · exact n12172_0_0j3
  · exact n12172_0_0j4
  · exact n12172_0_0j5
  · exact n12172_0_0j6
  · exact n12172_0_0j7
  · exact n12172_0_0j8
  · exact n12172_0_0j9
  · exact n12172_0_0j10
private theorem n12173_0_0j0 : SpanFeatureComponent (atomOwner ⟨12173,by decide⟩) 140 (⟨1557871,2211840,by decide,by decide⟩ : ℚ) (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12173_0_0v (by simp) n12173_0_0t0
private theorem n12173_0_0j1 : SpanFeatureComponent (atomOwner ⟨12173,by decide⟩) 140 (⟨1557871,2211840,by decide,by decide⟩ : ℚ) (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12173_0_0v (by simp) n12173_0_0t1
private theorem n12173_0_0j2 : SpanFeatureComponent (atomOwner ⟨12173,by decide⟩) 140 (⟨1557871,2211840,by decide,by decide⟩ : ℚ) (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12173_0_0v (by simp) n12173_0_0t2
private theorem n12173_0_0j3 : SpanFeatureComponent (atomOwner ⟨12173,by decide⟩) 140 (⟨1557871,2211840,by decide,by decide⟩ : ℚ) (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12173_0_0v (by simp) n12173_0_0t3
private theorem n12173_0_0j5 : SpanFeatureComponent (atomOwner ⟨12173,by decide⟩) 140 (⟨1557871,2211840,by decide,by decide⟩ : ℚ) (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12173_0_0v (by simp) n12173_0_0t5
private theorem n12173_0_0j6 : SpanFeatureComponent (atomOwner ⟨12173,by decide⟩) 140 (⟨1557871,2211840,by decide,by decide⟩ : ℚ) (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12173_0_0v (fun _ => activeSpan140) n12173_0_0t6
private theorem n12173_0_0j7 : SpanFeatureComponent (atomOwner ⟨12173,by decide⟩) 140 (⟨1557871,2211840,by decide,by decide⟩ : ℚ) (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12173_0_0v (by simp) n12173_0_0t7
private theorem n12173_0_0j8 : SpanFeatureComponent (atomOwner ⟨12173,by decide⟩) 140 (⟨1557871,2211840,by decide,by decide⟩ : ℚ) (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12173_0_0v (by simp) n12173_0_0t8
private theorem n12173_0_0j9 : SpanFeatureComponent (atomOwner ⟨12173,by decide⟩) 140 (⟨1557871,2211840,by decide,by decide⟩ : ℚ) (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12173_0_0v (by simp) n12173_0_0t9
private theorem n12173_0_0j4 : SpanFeatureComponent (atomOwner ⟨12173,by decide⟩) 140 (⟨1557871,2211840,by decide,by decide⟩ : ℚ) (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12173_valid endpointValue12174_valid endpointPass12173_4
private theorem n12173_0_0j10 : SpanFeatureComponent (atomOwner ⟨12173,by decide⟩) 140 (⟨1557871,2211840,by decide,by decide⟩ : ℚ) (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12173_valid endpointValue12174_valid endpointPass12173_10
theorem atomReplay12173 : Numerics.SpanFeatureBounds (atomOwner ⟨12173,by decide⟩) (atomSpan ⟨12173,by decide⟩) (atomLeft ⟨12173,by decide⟩) (atomRight ⟨12173,by decide⟩) := by
  have hs : atomSpan ⟨12173,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12173,by decide⟩ = (⟨1557871,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12173,by decide⟩ = (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12173_0_0j0
  · exact n12173_0_0j1
  · exact n12173_0_0j2
  · exact n12173_0_0j3
  · exact n12173_0_0j4
  · exact n12173_0_0j5
  · exact n12173_0_0j6
  · exact n12173_0_0j7
  · exact n12173_0_0j8
  · exact n12173_0_0j9
  · exact n12173_0_0j10
private theorem n12174_0_0j0 : SpanFeatureComponent (atomOwner ⟨12174,by decide⟩) 140 (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) (⟨147712133,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12174_0_0v (by simp) n12174_0_0t0
private theorem n12174_0_0j1 : SpanFeatureComponent (atomOwner ⟨12174,by decide⟩) 140 (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) (⟨147712133,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12174_0_0v (by simp) n12174_0_0t1
private theorem n12174_0_0j2 : SpanFeatureComponent (atomOwner ⟨12174,by decide⟩) 140 (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) (⟨147712133,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12174_0_0v (by simp) n12174_0_0t2
private theorem n12174_0_0j3 : SpanFeatureComponent (atomOwner ⟨12174,by decide⟩) 140 (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) (⟨147712133,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12174_0_0v (by simp) n12174_0_0t3
private theorem n12174_0_0j5 : SpanFeatureComponent (atomOwner ⟨12174,by decide⟩) 140 (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) (⟨147712133,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12174_0_0v (by simp) n12174_0_0t5
private theorem n12174_0_0j6 : SpanFeatureComponent (atomOwner ⟨12174,by decide⟩) 140 (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) (⟨147712133,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12174_0_0v (fun _ => activeSpan140) n12174_0_0t6
private theorem n12174_0_0j7 : SpanFeatureComponent (atomOwner ⟨12174,by decide⟩) 140 (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) (⟨147712133,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12174_0_0v (by simp) n12174_0_0t7
private theorem n12174_0_0j8 : SpanFeatureComponent (atomOwner ⟨12174,by decide⟩) 140 (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) (⟨147712133,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12174_0_0v (by simp) n12174_0_0t8
private theorem n12174_0_0j9 : SpanFeatureComponent (atomOwner ⟨12174,by decide⟩) 140 (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) (⟨147712133,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12174_0_0v (by simp) n12174_0_0t9
private theorem n12174_0_0j4 : SpanFeatureComponent (atomOwner ⟨12174,by decide⟩) 140 (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) (⟨147712133,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12174_valid endpointValue12175_valid endpointPass12174_4
private theorem n12174_0_0j10 : SpanFeatureComponent (atomOwner ⟨12174,by decide⟩) 140 (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) (⟨147712133,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12174_valid endpointValue12175_valid endpointPass12174_10
theorem atomReplay12174 : Numerics.SpanFeatureBounds (atomOwner ⟨12174,by decide⟩) (atomSpan ⟨12174,by decide⟩) (atomLeft ⟨12174,by decide⟩) (atomRight ⟨12174,by decide⟩) := by
  have hs : atomSpan ⟨12174,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12174,by decide⟩ = (⟨31905510031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12174,by decide⟩ = (⟨147712133,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12174_0_0j0
  · exact n12174_0_0j1
  · exact n12174_0_0j2
  · exact n12174_0_0j3
  · exact n12174_0_0j4
  · exact n12174_0_0j5
  · exact n12174_0_0j6
  · exact n12174_0_0j7
  · exact n12174_0_0j8
  · exact n12174_0_0j9
  · exact n12174_0_0j10
private theorem n12175_0_0j0 : SpanFeatureComponent (atomOwner ⟨12175,by decide⟩) 140 (⟨147712133,209715200,by decide,by decide⟩ : ℚ) (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12175_0_0v (by simp) n12175_0_0t0
private theorem n12175_0_0j1 : SpanFeatureComponent (atomOwner ⟨12175,by decide⟩) 140 (⟨147712133,209715200,by decide,by decide⟩ : ℚ) (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12175_0_0v (by simp) n12175_0_0t1
private theorem n12175_0_0j2 : SpanFeatureComponent (atomOwner ⟨12175,by decide⟩) 140 (⟨147712133,209715200,by decide,by decide⟩ : ℚ) (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12175_0_0v (by simp) n12175_0_0t2
private theorem n12175_0_0j3 : SpanFeatureComponent (atomOwner ⟨12175,by decide⟩) 140 (⟨147712133,209715200,by decide,by decide⟩ : ℚ) (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12175_0_0v (by simp) n12175_0_0t3
private theorem n12175_0_0j5 : SpanFeatureComponent (atomOwner ⟨12175,by decide⟩) 140 (⟨147712133,209715200,by decide,by decide⟩ : ℚ) (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12175_0_0v (by simp) n12175_0_0t5
private theorem n12175_0_0j6 : SpanFeatureComponent (atomOwner ⟨12175,by decide⟩) 140 (⟨147712133,209715200,by decide,by decide⟩ : ℚ) (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12175_0_0v (fun _ => activeSpan140) n12175_0_0t6
private theorem n12175_0_0j7 : SpanFeatureComponent (atomOwner ⟨12175,by decide⟩) 140 (⟨147712133,209715200,by decide,by decide⟩ : ℚ) (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12175_0_0v (by simp) n12175_0_0t7
private theorem n12175_0_0j8 : SpanFeatureComponent (atomOwner ⟨12175,by decide⟩) 140 (⟨147712133,209715200,by decide,by decide⟩ : ℚ) (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12175_0_0v (by simp) n12175_0_0t8
private theorem n12175_0_0j9 : SpanFeatureComponent (atomOwner ⟨12175,by decide⟩) 140 (⟨147712133,209715200,by decide,by decide⟩ : ℚ) (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12175_0_0v (by simp) n12175_0_0t9
private theorem n12175_0_0j4 : SpanFeatureComponent (atomOwner ⟨12175,by decide⟩) 140 (⟨147712133,209715200,by decide,by decide⟩ : ℚ) (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12175_valid endpointValue12176_valid endpointPass12175_4
private theorem n12175_0_0j10 : SpanFeatureComponent (atomOwner ⟨12175,by decide⟩) 140 (⟨147712133,209715200,by decide,by decide⟩ : ℚ) (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12175_valid endpointValue12176_valid endpointPass12175_10
theorem atomReplay12175 : Numerics.SpanFeatureBounds (atomOwner ⟨12175,by decide⟩) (atomSpan ⟨12175,by decide⟩) (atomLeft ⟨12175,by decide⟩) (atomRight ⟨12175,by decide⟩) := by
  have hs : atomSpan ⟨12175,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12175,by decide⟩ = (⟨147712133,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12175,by decide⟩ = (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12175_0_0j0
  · exact n12175_0_0j1
  · exact n12175_0_0j2
  · exact n12175_0_0j3
  · exact n12175_0_0j4
  · exact n12175_0_0j5
  · exact n12175_0_0j6
  · exact n12175_0_0j7
  · exact n12175_0_0j8
  · exact n12175_0_0j9
  · exact n12175_0_0j10
private theorem n12176_0_0j0 : SpanFeatureComponent (atomOwner ⟨12176,by decide⟩) 140 (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) (⟨498538099,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12176_0_0v (by simp) n12176_0_0t0
private theorem n12176_0_0j1 : SpanFeatureComponent (atomOwner ⟨12176,by decide⟩) 140 (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) (⟨498538099,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12176_0_0v (by simp) n12176_0_0t1
private theorem n12176_0_0j2 : SpanFeatureComponent (atomOwner ⟨12176,by decide⟩) 140 (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) (⟨498538099,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12176_0_0v (by simp) n12176_0_0t2
private theorem n12176_0_0j3 : SpanFeatureComponent (atomOwner ⟨12176,by decide⟩) 140 (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) (⟨498538099,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12176_0_0v (by simp) n12176_0_0t3
private theorem n12176_0_0j5 : SpanFeatureComponent (atomOwner ⟨12176,by decide⟩) 140 (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) (⟨498538099,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12176_0_0v (by simp) n12176_0_0t5
private theorem n12176_0_0j6 : SpanFeatureComponent (atomOwner ⟨12176,by decide⟩) 140 (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) (⟨498538099,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12176_0_0v (fun _ => activeSpan140) n12176_0_0t6
private theorem n12176_0_0j7 : SpanFeatureComponent (atomOwner ⟨12176,by decide⟩) 140 (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) (⟨498538099,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12176_0_0v (by simp) n12176_0_0t7
private theorem n12176_0_0j8 : SpanFeatureComponent (atomOwner ⟨12176,by decide⟩) 140 (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) (⟨498538099,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12176_0_0v (by simp) n12176_0_0t8
private theorem n12176_0_0j9 : SpanFeatureComponent (atomOwner ⟨12176,by decide⟩) 140 (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) (⟨498538099,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12176_0_0v (by simp) n12176_0_0t9
private theorem n12176_0_0j4 : SpanFeatureComponent (atomOwner ⟨12176,by decide⟩) 140 (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) (⟨498538099,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12176_valid endpointValue12177_valid endpointPass12176_4
private theorem n12176_0_0j10 : SpanFeatureComponent (atomOwner ⟨12176,by decide⟩) 140 (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) (⟨498538099,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12176_valid endpointValue12177_valid endpointPass12176_10
theorem atomReplay12176 : Numerics.SpanFeatureBounds (atomOwner ⟨12176,by decide⟩) (atomSpan ⟨12176,by decide⟩) (atomLeft ⟨12176,by decide⟩) (atomRight ⟨12176,by decide⟩) := by
  have hs : atomSpan ⟨12176,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12176,by decide⟩ = (⟨6381226033,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12176,by decide⟩ = (⟨498538099,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12176_0_0j0
  · exact n12176_0_0j1
  · exact n12176_0_0j2
  · exact n12176_0_0j3
  · exact n12176_0_0j4
  · exact n12176_0_0j5
  · exact n12176_0_0j6
  · exact n12176_0_0j7
  · exact n12176_0_0j8
  · exact n12176_0_0j9
  · exact n12176_0_0j10
private theorem n12177_0_0j0 : SpanFeatureComponent (atomOwner ⟨12177,by decide⟩) 140 (⟨498538099,707788800,by decide,by decide⟩ : ℚ) (⟨236346261,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12177_0_0v (by simp) n12177_0_0t0
private theorem n12177_0_0j1 : SpanFeatureComponent (atomOwner ⟨12177,by decide⟩) 140 (⟨498538099,707788800,by decide,by decide⟩ : ℚ) (⟨236346261,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12177_0_0v (by simp) n12177_0_0t1
private theorem n12177_0_0j2 : SpanFeatureComponent (atomOwner ⟨12177,by decide⟩) 140 (⟨498538099,707788800,by decide,by decide⟩ : ℚ) (⟨236346261,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12177_0_0v (by simp) n12177_0_0t2
private theorem n12177_0_0j3 : SpanFeatureComponent (atomOwner ⟨12177,by decide⟩) 140 (⟨498538099,707788800,by decide,by decide⟩ : ℚ) (⟨236346261,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12177_0_0v (by simp) n12177_0_0t3
private theorem n12177_0_0j5 : SpanFeatureComponent (atomOwner ⟨12177,by decide⟩) 140 (⟨498538099,707788800,by decide,by decide⟩ : ℚ) (⟨236346261,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12177_0_0v (by simp) n12177_0_0t5
private theorem n12177_0_0j6 : SpanFeatureComponent (atomOwner ⟨12177,by decide⟩) 140 (⟨498538099,707788800,by decide,by decide⟩ : ℚ) (⟨236346261,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12177_0_0v (fun _ => activeSpan140) n12177_0_0t6
private theorem n12177_0_0j7 : SpanFeatureComponent (atomOwner ⟨12177,by decide⟩) 140 (⟨498538099,707788800,by decide,by decide⟩ : ℚ) (⟨236346261,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12177_0_0v (by simp) n12177_0_0t7
private theorem n12177_0_0j8 : SpanFeatureComponent (atomOwner ⟨12177,by decide⟩) 140 (⟨498538099,707788800,by decide,by decide⟩ : ℚ) (⟨236346261,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12177_0_0v (by simp) n12177_0_0t8
private theorem n12177_0_0j9 : SpanFeatureComponent (atomOwner ⟨12177,by decide⟩) 140 (⟨498538099,707788800,by decide,by decide⟩ : ℚ) (⟨236346261,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12177_0_0v (by simp) n12177_0_0t9
private theorem n12177_0_0j4 : SpanFeatureComponent (atomOwner ⟨12177,by decide⟩) 140 (⟨498538099,707788800,by decide,by decide⟩ : ℚ) (⟨236346261,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12177_valid endpointValue12178_valid endpointPass12177_4
private theorem n12177_0_0j10 : SpanFeatureComponent (atomOwner ⟨12177,by decide⟩) 140 (⟨498538099,707788800,by decide,by decide⟩ : ℚ) (⟨236346261,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12177_valid endpointValue12178_valid endpointPass12177_10
theorem atomReplay12177 : Numerics.SpanFeatureBounds (atomOwner ⟨12177,by decide⟩) (atomSpan ⟨12177,by decide⟩) (atomLeft ⟨12177,by decide⟩) (atomRight ⟨12177,by decide⟩) := by
  have hs : atomSpan ⟨12177,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12177,by decide⟩ = (⟨498538099,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12177,by decide⟩ = (⟨236346261,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12177_0_0j0
  · exact n12177_0_0j1
  · exact n12177_0_0j2
  · exact n12177_0_0j3
  · exact n12177_0_0j4
  · exact n12177_0_0j5
  · exact n12177_0_0j6
  · exact n12177_0_0j7
  · exact n12177_0_0j8
  · exact n12177_0_0j9
  · exact n12177_0_0j10
private theorem n12178_0_0j0 : SpanFeatureComponent (atomOwner ⟨12178,by decide⟩) 140 (⟨236346261,335544320,by decide,by decide⟩ : ℚ) (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12178_0_0v (by simp) n12178_0_0t0
private theorem n12178_0_0j1 : SpanFeatureComponent (atomOwner ⟨12178,by decide⟩) 140 (⟨236346261,335544320,by decide,by decide⟩ : ℚ) (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12178_0_0v (by simp) n12178_0_0t1
private theorem n12178_0_0j2 : SpanFeatureComponent (atomOwner ⟨12178,by decide⟩) 140 (⟨236346261,335544320,by decide,by decide⟩ : ℚ) (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12178_0_0v (by simp) n12178_0_0t2
private theorem n12178_0_0j3 : SpanFeatureComponent (atomOwner ⟨12178,by decide⟩) 140 (⟨236346261,335544320,by decide,by decide⟩ : ℚ) (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12178_0_0v (by simp) n12178_0_0t3
private theorem n12178_0_0j5 : SpanFeatureComponent (atomOwner ⟨12178,by decide⟩) 140 (⟨236346261,335544320,by decide,by decide⟩ : ℚ) (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12178_0_0v (by simp) n12178_0_0t5
private theorem n12178_0_0j6 : SpanFeatureComponent (atomOwner ⟨12178,by decide⟩) 140 (⟨236346261,335544320,by decide,by decide⟩ : ℚ) (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12178_0_0v (fun _ => activeSpan140) n12178_0_0t6
private theorem n12178_0_0j7 : SpanFeatureComponent (atomOwner ⟨12178,by decide⟩) 140 (⟨236346261,335544320,by decide,by decide⟩ : ℚ) (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12178_0_0v (by simp) n12178_0_0t7
private theorem n12178_0_0j8 : SpanFeatureComponent (atomOwner ⟨12178,by decide⟩) 140 (⟨236346261,335544320,by decide,by decide⟩ : ℚ) (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12178_0_0v (by simp) n12178_0_0t8
private theorem n12178_0_0j9 : SpanFeatureComponent (atomOwner ⟨12178,by decide⟩) 140 (⟨236346261,335544320,by decide,by decide⟩ : ℚ) (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12178_0_0v (by simp) n12178_0_0t9
private theorem n12178_0_0j4 : SpanFeatureComponent (atomOwner ⟨12178,by decide⟩) 140 (⟨236346261,335544320,by decide,by decide⟩ : ℚ) (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12178_valid endpointValue12179_valid endpointPass12178_4
private theorem n12178_0_0j10 : SpanFeatureComponent (atomOwner ⟨12178,by decide⟩) 140 (⟨236346261,335544320,by decide,by decide⟩ : ℚ) (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12178_valid endpointValue12179_valid endpointPass12178_10
theorem atomReplay12178 : Numerics.SpanFeatureBounds (atomOwner ⟨12178,by decide⟩) (atomSpan ⟨12178,by decide⟩) (atomLeft ⟨12178,by decide⟩) (atomRight ⟨12178,by decide⟩) := by
  have hs : atomSpan ⟨12178,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12178,by decide⟩ = (⟨236346261,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12178,by decide⟩ = (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12178_0_0j0
  · exact n12178_0_0j1
  · exact n12178_0_0j2
  · exact n12178_0_0j3
  · exact n12178_0_0j4
  · exact n12178_0_0j5
  · exact n12178_0_0j6
  · exact n12178_0_0j7
  · exact n12178_0_0j8
  · exact n12178_0_0j9
  · exact n12178_0_0j10
private theorem n12179_0_0j0 : SpanFeatureComponent (atomOwner ⟨12179,by decide⟩) 140 (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) (⟨461627,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12179_0_0v (by simp) n12179_0_0t0
private theorem n12179_0_0j1 : SpanFeatureComponent (atomOwner ⟨12179,by decide⟩) 140 (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) (⟨461627,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12179_0_0v (by simp) n12179_0_0t1
private theorem n12179_0_0j2 : SpanFeatureComponent (atomOwner ⟨12179,by decide⟩) 140 (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) (⟨461627,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12179_0_0v (by simp) n12179_0_0t2
private theorem n12179_0_0j3 : SpanFeatureComponent (atomOwner ⟨12179,by decide⟩) 140 (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) (⟨461627,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12179_0_0v (by simp) n12179_0_0t3
private theorem n12179_0_0j5 : SpanFeatureComponent (atomOwner ⟨12179,by decide⟩) 140 (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) (⟨461627,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12179_0_0v (by simp) n12179_0_0t5
private theorem n12179_0_0j6 : SpanFeatureComponent (atomOwner ⟨12179,by decide⟩) 140 (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) (⟨461627,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12179_0_0v (fun _ => activeSpan140) n12179_0_0t6
private theorem n12179_0_0j7 : SpanFeatureComponent (atomOwner ⟨12179,by decide⟩) 140 (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) (⟨461627,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12179_0_0v (by simp) n12179_0_0t7
private theorem n12179_0_0j8 : SpanFeatureComponent (atomOwner ⟨12179,by decide⟩) 140 (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) (⟨461627,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12179_0_0v (by simp) n12179_0_0t8
private theorem n12179_0_0j9 : SpanFeatureComponent (atomOwner ⟨12179,by decide⟩) 140 (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) (⟨461627,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12179_0_0v (by simp) n12179_0_0t9
private theorem n12179_0_0j4 : SpanFeatureComponent (atomOwner ⟨12179,by decide⟩) 140 (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) (⟨461627,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12179_valid endpointValue12180_valid endpointPass12179_4
private theorem n12179_0_0j10 : SpanFeatureComponent (atomOwner ⟨12179,by decide⟩) 140 (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) (⟨461627,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12179_valid endpointValue12180_valid endpointPass12179_10
theorem atomReplay12179 : Numerics.SpanFeatureBounds (atomOwner ⟨12179,by decide⟩) (atomSpan ⟨12179,by decide⟩) (atomLeft ⟨12179,by decide⟩) (atomRight ⟨12179,by decide⟩) := by
  have hs : atomSpan ⟨12179,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12179,by decide⟩ = (⟨3988381357,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12179,by decide⟩ = (⟨461627,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12179_0_0j0
  · exact n12179_0_0j1
  · exact n12179_0_0j2
  · exact n12179_0_0j3
  · exact n12179_0_0j4
  · exact n12179_0_0j5
  · exact n12179_0_0j6
  · exact n12179_0_0j7
  · exact n12179_0_0j8
  · exact n12179_0_0j9
  · exact n12179_0_0j10
private theorem n12180_0_0j0 : SpanFeatureComponent (atomOwner ⟨12180,by decide⟩) 140 (⟨461627,655360,by decide,by decide⟩ : ℚ) (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12180_0_0v (by simp) n12180_0_0t0
private theorem n12180_0_0j1 : SpanFeatureComponent (atomOwner ⟨12180,by decide⟩) 140 (⟨461627,655360,by decide,by decide⟩ : ℚ) (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12180_0_0v (by simp) n12180_0_0t1
private theorem n12180_0_0j2 : SpanFeatureComponent (atomOwner ⟨12180,by decide⟩) 140 (⟨461627,655360,by decide,by decide⟩ : ℚ) (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12180_0_0v (by simp) n12180_0_0t2
private theorem n12180_0_0j3 : SpanFeatureComponent (atomOwner ⟨12180,by decide⟩) 140 (⟨461627,655360,by decide,by decide⟩ : ℚ) (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12180_0_0v (by simp) n12180_0_0t3
private theorem n12180_0_0j5 : SpanFeatureComponent (atomOwner ⟨12180,by decide⟩) 140 (⟨461627,655360,by decide,by decide⟩ : ℚ) (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12180_0_0v (by simp) n12180_0_0t5
private theorem n12180_0_0j6 : SpanFeatureComponent (atomOwner ⟨12180,by decide⟩) 140 (⟨461627,655360,by decide,by decide⟩ : ℚ) (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12180_0_0v (fun _ => activeSpan140) n12180_0_0t6
private theorem n12180_0_0j7 : SpanFeatureComponent (atomOwner ⟨12180,by decide⟩) 140 (⟨461627,655360,by decide,by decide⟩ : ℚ) (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12180_0_0v (by simp) n12180_0_0t7
private theorem n12180_0_0j8 : SpanFeatureComponent (atomOwner ⟨12180,by decide⟩) 140 (⟨461627,655360,by decide,by decide⟩ : ℚ) (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12180_0_0v (by simp) n12180_0_0t8
private theorem n12180_0_0j9 : SpanFeatureComponent (atomOwner ⟨12180,by decide⟩) 140 (⟨461627,655360,by decide,by decide⟩ : ℚ) (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12180_0_0v (by simp) n12180_0_0t9
private theorem n12180_0_0j4 : SpanFeatureComponent (atomOwner ⟨12180,by decide⟩) 140 (⟨461627,655360,by decide,by decide⟩ : ℚ) (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12180_valid endpointValue12181_valid endpointPass12180_4
private theorem n12180_0_0j10 : SpanFeatureComponent (atomOwner ⟨12180,by decide⟩) 140 (⟨461627,655360,by decide,by decide⟩ : ℚ) (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12180_valid endpointValue12181_valid endpointPass12180_10
theorem atomReplay12180 : Numerics.SpanFeatureBounds (atomOwner ⟨12180,by decide⟩) (atomSpan ⟨12180,by decide⟩) (atomLeft ⟨12180,by decide⟩) (atomRight ⟨12180,by decide⟩) := by
  have hs : atomSpan ⟨12180,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12180,by decide⟩ = (⟨461627,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12180,by decide⟩ = (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12180_0_0j0
  · exact n12180_0_0j1
  · exact n12180_0_0j2
  · exact n12180_0_0j3
  · exact n12180_0_0j4
  · exact n12180_0_0j5
  · exact n12180_0_0j6
  · exact n12180_0_0j7
  · exact n12180_0_0j8
  · exact n12180_0_0j9
  · exact n12180_0_0j10
private theorem n12181_0_0j0 : SpanFeatureComponent (atomOwner ⟨12181,by decide⟩) 140 (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) (⟨498575897,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12181_0_0v (by simp) n12181_0_0t0
private theorem n12181_0_0j1 : SpanFeatureComponent (atomOwner ⟨12181,by decide⟩) 140 (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) (⟨498575897,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12181_0_0v (by simp) n12181_0_0t1
private theorem n12181_0_0j2 : SpanFeatureComponent (atomOwner ⟨12181,by decide⟩) 140 (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) (⟨498575897,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12181_0_0v (by simp) n12181_0_0t2
private theorem n12181_0_0j3 : SpanFeatureComponent (atomOwner ⟨12181,by decide⟩) 140 (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) (⟨498575897,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12181_0_0v (by simp) n12181_0_0t3
private theorem n12181_0_0j5 : SpanFeatureComponent (atomOwner ⟨12181,by decide⟩) 140 (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) (⟨498575897,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12181_0_0v (by simp) n12181_0_0t5
private theorem n12181_0_0j6 : SpanFeatureComponent (atomOwner ⟨12181,by decide⟩) 140 (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) (⟨498575897,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12181_0_0v (fun _ => activeSpan140) n12181_0_0t6
private theorem n12181_0_0j7 : SpanFeatureComponent (atomOwner ⟨12181,by decide⟩) 140 (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) (⟨498575897,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12181_0_0v (by simp) n12181_0_0t7
private theorem n12181_0_0j8 : SpanFeatureComponent (atomOwner ⟨12181,by decide⟩) 140 (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) (⟨498575897,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12181_0_0v (by simp) n12181_0_0t8
private theorem n12181_0_0j9 : SpanFeatureComponent (atomOwner ⟨12181,by decide⟩) 140 (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) (⟨498575897,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12181_0_0v (by simp) n12181_0_0t9
private theorem n12181_0_0j4 : SpanFeatureComponent (atomOwner ⟨12181,by decide⟩) 140 (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) (⟨498575897,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12181_valid endpointValue12182_valid endpointPass12181_4
private theorem n12181_0_0j10 : SpanFeatureComponent (atomOwner ⟨12181,by decide⟩) 140 (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) (⟨498575897,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12181_valid endpointValue12182_valid endpointPass12181_10
theorem atomReplay12181 : Numerics.SpanFeatureBounds (atomOwner ⟨12181,by decide⟩) (atomSpan ⟨12181,by decide⟩) (atomLeft ⟨12181,by decide⟩) (atomRight ⟨12181,by decide⟩) := by
  have hs : atomSpan ⟨12181,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12181,by decide⟩ = (⟨797706511,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12181,by decide⟩ = (⟨498575897,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12181_0_0j0
  · exact n12181_0_0j1
  · exact n12181_0_0j2
  · exact n12181_0_0j3
  · exact n12181_0_0j4
  · exact n12181_0_0j5
  · exact n12181_0_0j6
  · exact n12181_0_0j7
  · exact n12181_0_0j8
  · exact n12181_0_0j9
  · exact n12181_0_0j10
private theorem n12182_0_0j0 : SpanFeatureComponent (atomOwner ⟨12182,by decide⟩) 140 (⟨498575897,707788800,by decide,by decide⟩ : ℚ) (⟨147728931,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12182_0_0v (by simp) n12182_0_0t0
private theorem n12182_0_0j1 : SpanFeatureComponent (atomOwner ⟨12182,by decide⟩) 140 (⟨498575897,707788800,by decide,by decide⟩ : ℚ) (⟨147728931,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12182_0_0v (by simp) n12182_0_0t1
private theorem n12182_0_0j2 : SpanFeatureComponent (atomOwner ⟨12182,by decide⟩) 140 (⟨498575897,707788800,by decide,by decide⟩ : ℚ) (⟨147728931,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12182_0_0v (by simp) n12182_0_0t2
private theorem n12182_0_0j3 : SpanFeatureComponent (atomOwner ⟨12182,by decide⟩) 140 (⟨498575897,707788800,by decide,by decide⟩ : ℚ) (⟨147728931,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12182_0_0v (by simp) n12182_0_0t3
private theorem n12182_0_0j5 : SpanFeatureComponent (atomOwner ⟨12182,by decide⟩) 140 (⟨498575897,707788800,by decide,by decide⟩ : ℚ) (⟨147728931,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12182_0_0v (by simp) n12182_0_0t5
private theorem n12182_0_0j6 : SpanFeatureComponent (atomOwner ⟨12182,by decide⟩) 140 (⟨498575897,707788800,by decide,by decide⟩ : ℚ) (⟨147728931,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12182_0_0v (fun _ => activeSpan140) n12182_0_0t6
private theorem n12182_0_0j7 : SpanFeatureComponent (atomOwner ⟨12182,by decide⟩) 140 (⟨498575897,707788800,by decide,by decide⟩ : ℚ) (⟨147728931,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12182_0_0v (by simp) n12182_0_0t7
private theorem n12182_0_0j8 : SpanFeatureComponent (atomOwner ⟨12182,by decide⟩) 140 (⟨498575897,707788800,by decide,by decide⟩ : ℚ) (⟨147728931,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12182_0_0v (by simp) n12182_0_0t8
private theorem n12182_0_0j9 : SpanFeatureComponent (atomOwner ⟨12182,by decide⟩) 140 (⟨498575897,707788800,by decide,by decide⟩ : ℚ) (⟨147728931,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12182_0_0v (by simp) n12182_0_0t9
private theorem n12182_0_0j4 : SpanFeatureComponent (atomOwner ⟨12182,by decide⟩) 140 (⟨498575897,707788800,by decide,by decide⟩ : ℚ) (⟨147728931,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12182_valid endpointValue12183_valid endpointPass12182_4
private theorem n12182_0_0j10 : SpanFeatureComponent (atomOwner ⟨12182,by decide⟩) 140 (⟨498575897,707788800,by decide,by decide⟩ : ℚ) (⟨147728931,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12182_valid endpointValue12183_valid endpointPass12182_10
theorem atomReplay12182 : Numerics.SpanFeatureBounds (atomOwner ⟨12182,by decide⟩) (atomSpan ⟨12182,by decide⟩) (atomLeft ⟨12182,by decide⟩) (atomRight ⟨12182,by decide⟩) := by
  have hs : atomSpan ⟨12182,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12182,by decide⟩ = (⟨498575897,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12182,by decide⟩ = (⟨147728931,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12182_0_0j0
  · exact n12182_0_0j1
  · exact n12182_0_0j2
  · exact n12182_0_0j3
  · exact n12182_0_0j4
  · exact n12182_0_0j5
  · exact n12182_0_0j6
  · exact n12182_0_0j7
  · exact n12182_0_0j8
  · exact n12182_0_0j9
  · exact n12182_0_0j10
private theorem n12183_0_0j0 : SpanFeatureComponent (atomOwner ⟨12183,by decide⟩) 140 (⟨147728931,209715200,by decide,by decide⟩ : ℚ) (⟨973817,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12183_0_0v (by simp) n12183_0_0t0
private theorem n12183_0_0j1 : SpanFeatureComponent (atomOwner ⟨12183,by decide⟩) 140 (⟨147728931,209715200,by decide,by decide⟩ : ℚ) (⟨973817,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12183_0_0v (by simp) n12183_0_0t1
private theorem n12183_0_0j2 : SpanFeatureComponent (atomOwner ⟨12183,by decide⟩) 140 (⟨147728931,209715200,by decide,by decide⟩ : ℚ) (⟨973817,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12183_0_0v (by simp) n12183_0_0t2
private theorem n12183_0_0j3 : SpanFeatureComponent (atomOwner ⟨12183,by decide⟩) 140 (⟨147728931,209715200,by decide,by decide⟩ : ℚ) (⟨973817,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12183_0_0v (by simp) n12183_0_0t3
private theorem n12183_0_0j5 : SpanFeatureComponent (atomOwner ⟨12183,by decide⟩) 140 (⟨147728931,209715200,by decide,by decide⟩ : ℚ) (⟨973817,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12183_0_0v (by simp) n12183_0_0t5
private theorem n12183_0_0j6 : SpanFeatureComponent (atomOwner ⟨12183,by decide⟩) 140 (⟨147728931,209715200,by decide,by decide⟩ : ℚ) (⟨973817,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12183_0_0v (fun _ => activeSpan140) n12183_0_0t6
private theorem n12183_0_0j7 : SpanFeatureComponent (atomOwner ⟨12183,by decide⟩) 140 (⟨147728931,209715200,by decide,by decide⟩ : ℚ) (⟨973817,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12183_0_0v (by simp) n12183_0_0t7
private theorem n12183_0_0j8 : SpanFeatureComponent (atomOwner ⟨12183,by decide⟩) 140 (⟨147728931,209715200,by decide,by decide⟩ : ℚ) (⟨973817,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12183_0_0v (by simp) n12183_0_0t8
private theorem n12183_0_0j9 : SpanFeatureComponent (atomOwner ⟨12183,by decide⟩) 140 (⟨147728931,209715200,by decide,by decide⟩ : ℚ) (⟨973817,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12183_0_0v (by simp) n12183_0_0t9
private theorem n12183_0_0j4 : SpanFeatureComponent (atomOwner ⟨12183,by decide⟩) 140 (⟨147728931,209715200,by decide,by decide⟩ : ℚ) (⟨973817,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12183_valid endpointValue12184_valid endpointPass12183_4
private theorem n12183_0_0j10 : SpanFeatureComponent (atomOwner ⟨12183,by decide⟩) 140 (⟨147728931,209715200,by decide,by decide⟩ : ℚ) (⟨973817,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12183_valid endpointValue12184_valid endpointPass12183_10
theorem atomReplay12183 : Numerics.SpanFeatureBounds (atomOwner ⟨12183,by decide⟩) (atomSpan ⟨12183,by decide⟩) (atomLeft ⟨12183,by decide⟩) (atomRight ⟨12183,by decide⟩) := by
  have hs : atomSpan ⟨12183,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12183,by decide⟩ = (⟨147728931,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12183,by decide⟩ = (⟨973817,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12183_0_0j0
  · exact n12183_0_0j1
  · exact n12183_0_0j2
  · exact n12183_0_0j3
  · exact n12183_0_0j4
  · exact n12183_0_0j5
  · exact n12183_0_0j6
  · exact n12183_0_0j7
  · exact n12183_0_0j8
  · exact n12183_0_0j9
  · exact n12183_0_0j10
private theorem n12184_0_0j0 : SpanFeatureComponent (atomOwner ⟨12184,by decide⟩) 140 (⟨973817,1382400,by decide,by decide⟩ : ℚ) (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12184_0_0v (by simp) n12184_0_0t0
private theorem n12184_0_0j1 : SpanFeatureComponent (atomOwner ⟨12184,by decide⟩) 140 (⟨973817,1382400,by decide,by decide⟩ : ℚ) (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12184_0_0v (by simp) n12184_0_0t1
private theorem n12184_0_0j2 : SpanFeatureComponent (atomOwner ⟨12184,by decide⟩) 140 (⟨973817,1382400,by decide,by decide⟩ : ℚ) (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12184_0_0v (by simp) n12184_0_0t2
private theorem n12184_0_0j3 : SpanFeatureComponent (atomOwner ⟨12184,by decide⟩) 140 (⟨973817,1382400,by decide,by decide⟩ : ℚ) (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12184_0_0v (by simp) n12184_0_0t3
private theorem n12184_0_0j5 : SpanFeatureComponent (atomOwner ⟨12184,by decide⟩) 140 (⟨973817,1382400,by decide,by decide⟩ : ℚ) (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12184_0_0v (by simp) n12184_0_0t5
private theorem n12184_0_0j6 : SpanFeatureComponent (atomOwner ⟨12184,by decide⟩) 140 (⟨973817,1382400,by decide,by decide⟩ : ℚ) (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12184_0_0v (fun _ => activeSpan140) n12184_0_0t6
private theorem n12184_0_0j7 : SpanFeatureComponent (atomOwner ⟨12184,by decide⟩) 140 (⟨973817,1382400,by decide,by decide⟩ : ℚ) (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12184_0_0v (by simp) n12184_0_0t7
private theorem n12184_0_0j8 : SpanFeatureComponent (atomOwner ⟨12184,by decide⟩) 140 (⟨973817,1382400,by decide,by decide⟩ : ℚ) (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12184_0_0v (by simp) n12184_0_0t8
private theorem n12184_0_0j9 : SpanFeatureComponent (atomOwner ⟨12184,by decide⟩) 140 (⟨973817,1382400,by decide,by decide⟩ : ℚ) (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12184_0_0v (by simp) n12184_0_0t9
private theorem n12184_0_0j4 : SpanFeatureComponent (atomOwner ⟨12184,by decide⟩) 140 (⟨973817,1382400,by decide,by decide⟩ : ℚ) (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12184_valid endpointValue12185_valid endpointPass12184_4
private theorem n12184_0_0j10 : SpanFeatureComponent (atomOwner ⟨12184,by decide⟩) 140 (⟨973817,1382400,by decide,by decide⟩ : ℚ) (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12184_valid endpointValue12185_valid endpointPass12184_10
theorem atomReplay12184 : Numerics.SpanFeatureBounds (atomOwner ⟨12184,by decide⟩) (atomSpan ⟨12184,by decide⟩) (atomLeft ⟨12184,by decide⟩) (atomRight ⟨12184,by decide⟩) := by
  have hs : atomSpan ⟨12184,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12184,by decide⟩ = (⟨973817,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12184,by decide⟩ = (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12184_0_0j0
  · exact n12184_0_0j1
  · exact n12184_0_0j2
  · exact n12184_0_0j3
  · exact n12184_0_0j4
  · exact n12184_0_0j5
  · exact n12184_0_0j6
  · exact n12184_0_0j7
  · exact n12184_0_0j8
  · exact n12184_0_0j9
  · exact n12184_0_0j10
private theorem n12185_0_0j0 : SpanFeatureComponent (atomOwner ⟨12185,by decide⟩) 140 (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12185_0_0v (by simp) n12185_0_0t0
private theorem n12185_0_0j1 : SpanFeatureComponent (atomOwner ⟨12185,by decide⟩) 140 (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12185_0_0v (by simp) n12185_0_0t1
private theorem n12185_0_0j2 : SpanFeatureComponent (atomOwner ⟨12185,by decide⟩) 140 (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12185_0_0v (by simp) n12185_0_0t2
private theorem n12185_0_0j3 : SpanFeatureComponent (atomOwner ⟨12185,by decide⟩) 140 (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12185_0_0v (by simp) n12185_0_0t3
private theorem n12185_0_0j5 : SpanFeatureComponent (atomOwner ⟨12185,by decide⟩) 140 (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12185_0_0v (by simp) n12185_0_0t5
private theorem n12185_0_0j6 : SpanFeatureComponent (atomOwner ⟨12185,by decide⟩) 140 (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12185_0_0v (fun _ => activeSpan140) n12185_0_0t6
private theorem n12185_0_0j7 : SpanFeatureComponent (atomOwner ⟨12185,by decide⟩) 140 (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12185_0_0v (by simp) n12185_0_0t7
private theorem n12185_0_0j8 : SpanFeatureComponent (atomOwner ⟨12185,by decide⟩) 140 (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12185_0_0v (by simp) n12185_0_0t8
private theorem n12185_0_0j9 : SpanFeatureComponent (atomOwner ⟨12185,by decide⟩) 140 (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12185_0_0v (by simp) n12185_0_0t9
private theorem n12185_0_0j4 : SpanFeatureComponent (atomOwner ⟨12185,by decide⟩) 140 (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12185_valid endpointValue12186_valid endpointPass12185_4
private theorem n12185_0_0j10 : SpanFeatureComponent (atomOwner ⟨12185,by decide⟩) 140 (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12185_valid endpointValue12186_valid endpointPass12185_10
theorem atomReplay12185 : Numerics.SpanFeatureBounds (atomOwner ⟨12185,by decide⟩) (atomSpan ⟨12185,by decide⟩) (atomLeft ⟨12185,by decide⟩) (atomRight ⟨12185,by decide⟩) := by
  have hs : atomSpan ⟨12185,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12185,by decide⟩ = (⟨1181863949,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12185,by decide⟩ = (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12185_0_0j0
  · exact n12185_0_0j1
  · exact n12185_0_0j2
  · exact n12185_0_0j3
  · exact n12185_0_0j4
  · exact n12185_0_0j5
  · exact n12185_0_0j6
  · exact n12185_0_0j7
  · exact n12185_0_0j8
  · exact n12185_0_0j9
  · exact n12185_0_0j10
private theorem n12186_0_0j0 : SpanFeatureComponent (atomOwner ⟨12186,by decide⟩) 140 (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12186_0_0v (by simp) n12186_0_0t0
private theorem n12186_0_0j1 : SpanFeatureComponent (atomOwner ⟨12186,by decide⟩) 140 (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12186_0_0v (by simp) n12186_0_0t1
private theorem n12186_0_0j2 : SpanFeatureComponent (atomOwner ⟨12186,by decide⟩) 140 (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12186_0_0v (by simp) n12186_0_0t2
private theorem n12186_0_0j3 : SpanFeatureComponent (atomOwner ⟨12186,by decide⟩) 140 (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12186_0_0v (by simp) n12186_0_0t3
private theorem n12186_0_0j5 : SpanFeatureComponent (atomOwner ⟨12186,by decide⟩) 140 (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12186_0_0v (by simp) n12186_0_0t5
private theorem n12186_0_0j6 : SpanFeatureComponent (atomOwner ⟨12186,by decide⟩) 140 (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12186_0_0v (fun _ => activeSpan140) n12186_0_0t6
private theorem n12186_0_0j7 : SpanFeatureComponent (atomOwner ⟨12186,by decide⟩) 140 (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12186_0_0v (by simp) n12186_0_0t7
private theorem n12186_0_0j8 : SpanFeatureComponent (atomOwner ⟨12186,by decide⟩) 140 (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12186_0_0v (by simp) n12186_0_0t8
private theorem n12186_0_0j9 : SpanFeatureComponent (atomOwner ⟨12186,by decide⟩) 140 (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12186_0_0v (by simp) n12186_0_0t9
private theorem n12186_0_0j4 : SpanFeatureComponent (atomOwner ⟨12186,by decide⟩) 140 (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12186_valid endpointValue12187_valid endpointPass12186_4
private theorem n12186_0_0j10 : SpanFeatureComponent (atomOwner ⟨12186,by decide⟩) 140 (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12186_valid endpointValue12187_valid endpointPass12186_10
theorem atomReplay12186 : Numerics.SpanFeatureBounds (atomOwner ⟨12186,by decide⟩) (atomSpan ⟨12186,by decide⟩) (atomLeft ⟨12186,by decide⟩) (atomRight ⟨12186,by decide⟩) := by
  have hs : atomSpan ⟨12186,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12186,by decide⟩ = (⟨797765411,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12186,by decide⟩ = (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12186_0_0j0
  · exact n12186_0_0j1
  · exact n12186_0_0j2
  · exact n12186_0_0j3
  · exact n12186_0_0j4
  · exact n12186_0_0j5
  · exact n12186_0_0j6
  · exact n12186_0_0j7
  · exact n12186_0_0j8
  · exact n12186_0_0j9
  · exact n12186_0_0j10
private theorem n12187_0_0j0 : SpanFeatureComponent (atomOwner ⟨12187,by decide⟩) 140 (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) (⟨738685,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12187_0_0v (by simp) n12187_0_0t0
private theorem n12187_0_0j1 : SpanFeatureComponent (atomOwner ⟨12187,by decide⟩) 140 (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) (⟨738685,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12187_0_0v (by simp) n12187_0_0t1
private theorem n12187_0_0j2 : SpanFeatureComponent (atomOwner ⟨12187,by decide⟩) 140 (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) (⟨738685,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12187_0_0v (by simp) n12187_0_0t2
private theorem n12187_0_0j3 : SpanFeatureComponent (atomOwner ⟨12187,by decide⟩) 140 (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) (⟨738685,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12187_0_0v (by simp) n12187_0_0t3
private theorem n12187_0_0j5 : SpanFeatureComponent (atomOwner ⟨12187,by decide⟩) 140 (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) (⟨738685,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12187_0_0v (by simp) n12187_0_0t5
private theorem n12187_0_0j6 : SpanFeatureComponent (atomOwner ⟨12187,by decide⟩) 140 (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) (⟨738685,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12187_0_0v (fun _ => activeSpan140) n12187_0_0t6
private theorem n12187_0_0j7 : SpanFeatureComponent (atomOwner ⟨12187,by decide⟩) 140 (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) (⟨738685,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12187_0_0v (by simp) n12187_0_0t7
private theorem n12187_0_0j8 : SpanFeatureComponent (atomOwner ⟨12187,by decide⟩) 140 (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) (⟨738685,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12187_0_0v (by simp) n12187_0_0t8
private theorem n12187_0_0j9 : SpanFeatureComponent (atomOwner ⟨12187,by decide⟩) 140 (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) (⟨738685,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12187_0_0v (by simp) n12187_0_0t9
private theorem n12187_0_0j4 : SpanFeatureComponent (atomOwner ⟨12187,by decide⟩) 140 (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) (⟨738685,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12187_valid endpointValue12188_valid endpointPass12187_4
private theorem n12187_0_0j10 : SpanFeatureComponent (atomOwner ⟨12187,by decide⟩) 140 (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) (⟨738685,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12187_valid endpointValue12188_valid endpointPass12187_10
theorem atomReplay12187 : Numerics.SpanFeatureBounds (atomOwner ⟨12187,by decide⟩) (atomSpan ⟨12187,by decide⟩) (atomLeft ⟨12187,by decide⟩) (atomRight ⟨12187,by decide⟩) := by
  have hs : atomSpan ⟨12187,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12187,by decide⟩ = (⟨31910904901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12187,by decide⟩ = (⟨738685,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12187_0_0j0
  · exact n12187_0_0j1
  · exact n12187_0_0j2
  · exact n12187_0_0j3
  · exact n12187_0_0j4
  · exact n12187_0_0j5
  · exact n12187_0_0j6
  · exact n12187_0_0j7
  · exact n12187_0_0j8
  · exact n12187_0_0j9
  · exact n12187_0_0j10
private theorem n12188_0_0j0 : SpanFeatureComponent (atomOwner ⟨12188,by decide⟩) 140 (⟨738685,1048576,by decide,by decide⟩ : ℚ) (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12188_0_0v (by simp) n12188_0_0t0
private theorem n12188_0_0j1 : SpanFeatureComponent (atomOwner ⟨12188,by decide⟩) 140 (⟨738685,1048576,by decide,by decide⟩ : ℚ) (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12188_0_0v (by simp) n12188_0_0t1
private theorem n12188_0_0j2 : SpanFeatureComponent (atomOwner ⟨12188,by decide⟩) 140 (⟨738685,1048576,by decide,by decide⟩ : ℚ) (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12188_0_0v (by simp) n12188_0_0t2
private theorem n12188_0_0j3 : SpanFeatureComponent (atomOwner ⟨12188,by decide⟩) 140 (⟨738685,1048576,by decide,by decide⟩ : ℚ) (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12188_0_0v (by simp) n12188_0_0t3
private theorem n12188_0_0j5 : SpanFeatureComponent (atomOwner ⟨12188,by decide⟩) 140 (⟨738685,1048576,by decide,by decide⟩ : ℚ) (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12188_0_0v (by simp) n12188_0_0t5
private theorem n12188_0_0j6 : SpanFeatureComponent (atomOwner ⟨12188,by decide⟩) 140 (⟨738685,1048576,by decide,by decide⟩ : ℚ) (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12188_0_0v (fun _ => activeSpan140) n12188_0_0t6
private theorem n12188_0_0j7 : SpanFeatureComponent (atomOwner ⟨12188,by decide⟩) 140 (⟨738685,1048576,by decide,by decide⟩ : ℚ) (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12188_0_0v (by simp) n12188_0_0t7
private theorem n12188_0_0j8 : SpanFeatureComponent (atomOwner ⟨12188,by decide⟩) 140 (⟨738685,1048576,by decide,by decide⟩ : ℚ) (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12188_0_0v (by simp) n12188_0_0t8
private theorem n12188_0_0j9 : SpanFeatureComponent (atomOwner ⟨12188,by decide⟩) 140 (⟨738685,1048576,by decide,by decide⟩ : ℚ) (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12188_0_0v (by simp) n12188_0_0t9
private theorem n12188_0_0j4 : SpanFeatureComponent (atomOwner ⟨12188,by decide⟩) 140 (⟨738685,1048576,by decide,by decide⟩ : ℚ) (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12188_valid endpointValue12189_valid endpointPass12188_4
private theorem n12188_0_0j10 : SpanFeatureComponent (atomOwner ⟨12188,by decide⟩) 140 (⟨738685,1048576,by decide,by decide⟩ : ℚ) (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12188_valid endpointValue12189_valid endpointPass12188_10
theorem atomReplay12188 : Numerics.SpanFeatureBounds (atomOwner ⟨12188,by decide⟩) (atomSpan ⟨12188,by decide⟩) (atomLeft ⟨12188,by decide⟩) (atomRight ⟨12188,by decide⟩) := by
  have hs : atomSpan ⟨12188,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12188,by decide⟩ = (⟨738685,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12188,by decide⟩ = (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12188_0_0j0
  · exact n12188_0_0j1
  · exact n12188_0_0j2
  · exact n12188_0_0j3
  · exact n12188_0_0j4
  · exact n12188_0_0j5
  · exact n12188_0_0j6
  · exact n12188_0_0j7
  · exact n12188_0_0j8
  · exact n12188_0_0j9
  · exact n12188_0_0j10
private theorem n12189_0_0j0 : SpanFeatureComponent (atomOwner ⟨12189,by decide⟩) 140 (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12189_0_0v (by simp) n12189_0_0t0
private theorem n12189_0_0j1 : SpanFeatureComponent (atomOwner ⟨12189,by decide⟩) 140 (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12189_0_0v (by simp) n12189_0_0t1
private theorem n12189_0_0j2 : SpanFeatureComponent (atomOwner ⟨12189,by decide⟩) 140 (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12189_0_0v (by simp) n12189_0_0t2
private theorem n12189_0_0j3 : SpanFeatureComponent (atomOwner ⟨12189,by decide⟩) 140 (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12189_0_0v (by simp) n12189_0_0t3
private theorem n12189_0_0j5 : SpanFeatureComponent (atomOwner ⟨12189,by decide⟩) 140 (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12189_0_0v (by simp) n12189_0_0t5
private theorem n12189_0_0j6 : SpanFeatureComponent (atomOwner ⟨12189,by decide⟩) 140 (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12189_0_0v (fun _ => activeSpan140) n12189_0_0t6
private theorem n12189_0_0j7 : SpanFeatureComponent (atomOwner ⟨12189,by decide⟩) 140 (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12189_0_0v (by simp) n12189_0_0t7
private theorem n12189_0_0j8 : SpanFeatureComponent (atomOwner ⟨12189,by decide⟩) 140 (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12189_0_0v (by simp) n12189_0_0t8
private theorem n12189_0_0j9 : SpanFeatureComponent (atomOwner ⟨12189,by decide⟩) 140 (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12189_0_0v (by simp) n12189_0_0t9
private theorem n12189_0_0j4 : SpanFeatureComponent (atomOwner ⟨12189,by decide⟩) 140 (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12189_valid endpointValue12190_valid endpointPass12189_4
private theorem n12189_0_0j10 : SpanFeatureComponent (atomOwner ⟨12189,by decide⟩) 140 (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12189_valid endpointValue12190_valid endpointPass12189_10
theorem atomReplay12189 : Numerics.SpanFeatureBounds (atomOwner ⟨12189,by decide⟩) (atomSpan ⟨12189,by decide⟩) (atomLeft ⟨12189,by decide⟩) (atomRight ⟨12189,by decide⟩) := by
  have hs : atomSpan ⟨12189,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12189,by decide⟩ = (⟨31911477731,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12189,by decide⟩ = (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12189_0_0j0
  · exact n12189_0_0j1
  · exact n12189_0_0j2
  · exact n12189_0_0j3
  · exact n12189_0_0j4
  · exact n12189_0_0j5
  · exact n12189_0_0j6
  · exact n12189_0_0j7
  · exact n12189_0_0j8
  · exact n12189_0_0j9
  · exact n12189_0_0j10
private theorem n12190_0_0j0 : SpanFeatureComponent (atomOwner ⟨12190,by decide⟩) 140 (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) (⟨62328763,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12190_0_0v (by simp) n12190_0_0t0
private theorem n12190_0_0j1 : SpanFeatureComponent (atomOwner ⟨12190,by decide⟩) 140 (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) (⟨62328763,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12190_0_0v (by simp) n12190_0_0t1
private theorem n12190_0_0j2 : SpanFeatureComponent (atomOwner ⟨12190,by decide⟩) 140 (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) (⟨62328763,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12190_0_0v (by simp) n12190_0_0t2
private theorem n12190_0_0j3 : SpanFeatureComponent (atomOwner ⟨12190,by decide⟩) 140 (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) (⟨62328763,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12190_0_0v (by simp) n12190_0_0t3
private theorem n12190_0_0j5 : SpanFeatureComponent (atomOwner ⟨12190,by decide⟩) 140 (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) (⟨62328763,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12190_0_0v (by simp) n12190_0_0t5
private theorem n12190_0_0j6 : SpanFeatureComponent (atomOwner ⟨12190,by decide⟩) 140 (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) (⟨62328763,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12190_0_0v (fun _ => activeSpan140) n12190_0_0t6
private theorem n12190_0_0j7 : SpanFeatureComponent (atomOwner ⟨12190,by decide⟩) 140 (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) (⟨62328763,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12190_0_0v (by simp) n12190_0_0t7
private theorem n12190_0_0j8 : SpanFeatureComponent (atomOwner ⟨12190,by decide⟩) 140 (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) (⟨62328763,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12190_0_0v (by simp) n12190_0_0t8
private theorem n12190_0_0j9 : SpanFeatureComponent (atomOwner ⟨12190,by decide⟩) 140 (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) (⟨62328763,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12190_0_0v (by simp) n12190_0_0t9
private theorem n12190_0_0j4 : SpanFeatureComponent (atomOwner ⟨12190,by decide⟩) 140 (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) (⟨62328763,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12190_valid endpointValue12191_valid endpointPass12190_4
private theorem n12190_0_0j10 : SpanFeatureComponent (atomOwner ⟨12190,by decide⟩) 140 (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) (⟨62328763,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12190_valid endpointValue12191_valid endpointPass12190_10
theorem atomReplay12190 : Numerics.SpanFeatureBounds (atomOwner ⟨12190,by decide⟩) (atomSpan ⟨12190,by decide⟩) (atomLeft ⟨12190,by decide⟩) (atomRight ⟨12190,by decide⟩) := by
  have hs : atomSpan ⟨12190,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12190,by decide⟩ = (⟨3988970261,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12190,by decide⟩ = (⟨62328763,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12190_0_0j0
  · exact n12190_0_0j1
  · exact n12190_0_0j2
  · exact n12190_0_0j3
  · exact n12190_0_0j4
  · exact n12190_0_0j5
  · exact n12190_0_0j6
  · exact n12190_0_0j7
  · exact n12190_0_0j8
  · exact n12190_0_0j9
  · exact n12190_0_0j10
private theorem n12191_0_0j0 : SpanFeatureComponent (atomOwner ⟨12191,by decide⟩) 140 (⟨62328763,88473600,by decide,by decide⟩ : ℚ) (⟨147744841,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12191_0_0v (by simp) n12191_0_0t0
private theorem n12191_0_0j1 : SpanFeatureComponent (atomOwner ⟨12191,by decide⟩) 140 (⟨62328763,88473600,by decide,by decide⟩ : ℚ) (⟨147744841,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12191_0_0v (by simp) n12191_0_0t1
private theorem n12191_0_0j2 : SpanFeatureComponent (atomOwner ⟨12191,by decide⟩) 140 (⟨62328763,88473600,by decide,by decide⟩ : ℚ) (⟨147744841,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12191_0_0v (by simp) n12191_0_0t2
private theorem n12191_0_0j3 : SpanFeatureComponent (atomOwner ⟨12191,by decide⟩) 140 (⟨62328763,88473600,by decide,by decide⟩ : ℚ) (⟨147744841,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12191_0_0v (by simp) n12191_0_0t3
private theorem n12191_0_0j5 : SpanFeatureComponent (atomOwner ⟨12191,by decide⟩) 140 (⟨62328763,88473600,by decide,by decide⟩ : ℚ) (⟨147744841,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12191_0_0v (by simp) n12191_0_0t5
private theorem n12191_0_0j6 : SpanFeatureComponent (atomOwner ⟨12191,by decide⟩) 140 (⟨62328763,88473600,by decide,by decide⟩ : ℚ) (⟨147744841,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12191_0_0v (fun _ => activeSpan140) n12191_0_0t6
private theorem n12191_0_0j7 : SpanFeatureComponent (atomOwner ⟨12191,by decide⟩) 140 (⟨62328763,88473600,by decide,by decide⟩ : ℚ) (⟨147744841,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12191_0_0v (by simp) n12191_0_0t7
private theorem n12191_0_0j8 : SpanFeatureComponent (atomOwner ⟨12191,by decide⟩) 140 (⟨62328763,88473600,by decide,by decide⟩ : ℚ) (⟨147744841,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12191_0_0v (by simp) n12191_0_0t8
private theorem n12191_0_0j9 : SpanFeatureComponent (atomOwner ⟨12191,by decide⟩) 140 (⟨62328763,88473600,by decide,by decide⟩ : ℚ) (⟨147744841,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12191_0_0v (by simp) n12191_0_0t9
private theorem n12191_0_0j4 : SpanFeatureComponent (atomOwner ⟨12191,by decide⟩) 140 (⟨62328763,88473600,by decide,by decide⟩ : ℚ) (⟨147744841,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12191_valid endpointValue12192_valid endpointPass12191_4
private theorem n12191_0_0j10 : SpanFeatureComponent (atomOwner ⟨12191,by decide⟩) 140 (⟨62328763,88473600,by decide,by decide⟩ : ℚ) (⟨147744841,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12191_valid endpointValue12192_valid endpointPass12191_10
theorem atomReplay12191 : Numerics.SpanFeatureBounds (atomOwner ⟨12191,by decide⟩) (atomSpan ⟨12191,by decide⟩) (atomLeft ⟨12191,by decide⟩) (atomRight ⟨12191,by decide⟩) := by
  have hs : atomSpan ⟨12191,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12191,by decide⟩ = (⟨62328763,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12191,by decide⟩ = (⟨147744841,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12191_0_0j0
  · exact n12191_0_0j1
  · exact n12191_0_0j2
  · exact n12191_0_0j3
  · exact n12191_0_0j4
  · exact n12191_0_0j5
  · exact n12191_0_0j6
  · exact n12191_0_0j7
  · exact n12191_0_0j8
  · exact n12191_0_0j9
  · exact n12191_0_0j10

theorem replayPart380 : CoversIndices AtomReplayed 12160 12192 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12160 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12160
  · intro h
    exact atomReplay12161
  · intro h
    exact atomReplay12162
  · intro h
    exact atomReplay12163
  · intro h
    exact atomReplay12164
  · intro h
    exact atomReplay12165
  · intro h
    exact atomReplay12166
  · intro h
    exact atomReplay12167
  · intro h
    exact atomReplay12168
  · intro h
    exact atomReplay12169
  · intro h
    exact atomReplay12170
  · intro h
    exact atomReplay12171
  · intro h
    exact atomReplay12172
  · intro h
    exact atomReplay12173
  · intro h
    exact atomReplay12174
  · intro h
    exact atomReplay12175
  · intro h
    exact atomReplay12176
  · intro h
    exact atomReplay12177
  · intro h
    exact atomReplay12178
  · intro h
    exact atomReplay12179
  · intro h
    exact atomReplay12180
  · intro h
    exact atomReplay12181
  · intro h
    exact atomReplay12182
  · intro h
    exact atomReplay12183
  · intro h
    exact atomReplay12184
  · intro h
    exact atomReplay12185
  · intro h
    exact atomReplay12186
  · intro h
    exact atomReplay12187
  · intro h
    exact atomReplay12188
  · intro h
    exact atomReplay12189
  · intro h
    exact atomReplay12190
  · intro h
    exact atomReplay12191
end Frankl.CertificateFeature
