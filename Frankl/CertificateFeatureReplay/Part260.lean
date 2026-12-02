import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part260
import Frankl.CertificateFeatureReplay.Part258
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8320_0_0j0 : SpanFeatureComponent (atomOwner ⟨8320,by decide⟩) 133 (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8320_0_0v (by simp) n8320_0_0t0
private theorem n8320_0_0j1 : SpanFeatureComponent (atomOwner ⟨8320,by decide⟩) 133 (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8320_0_0v (by simp) n8320_0_0t1
private theorem n8320_0_0j2 : SpanFeatureComponent (atomOwner ⟨8320,by decide⟩) 133 (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8320_0_0v (by simp) n8320_0_0t2
private theorem n8320_0_0j3 : SpanFeatureComponent (atomOwner ⟨8320,by decide⟩) 133 (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8320_0_0v (by simp) n8320_0_0t3
private theorem n8320_0_0j5 : SpanFeatureComponent (atomOwner ⟨8320,by decide⟩) 133 (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8320_0_0v (by simp) n8320_0_0t5
private theorem n8320_0_0j6 : SpanFeatureComponent (atomOwner ⟨8320,by decide⟩) 133 (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8320_0_0v (fun _ => activeSpan133) n8320_0_0t6
private theorem n8320_0_0j7 : SpanFeatureComponent (atomOwner ⟨8320,by decide⟩) 133 (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8320_0_0v (by simp) n8320_0_0t7
private theorem n8320_0_0j8 : SpanFeatureComponent (atomOwner ⟨8320,by decide⟩) 133 (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8320_0_0v (by simp) n8320_0_0t8
private theorem n8320_0_0j9 : SpanFeatureComponent (atomOwner ⟨8320,by decide⟩) 133 (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8320_0_0v (by simp) n8320_0_0t9
private theorem n8320_0_0j4 : SpanFeatureComponent (atomOwner ⟨8320,by decide⟩) 133 (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8320_valid endpointValue8321_valid endpointPass8320_4
private theorem n8320_0_0j10 : SpanFeatureComponent (atomOwner ⟨8320,by decide⟩) 133 (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8320_valid endpointValue8321_valid endpointPass8320_10
theorem atomReplay8320 : Numerics.SpanFeatureBounds (atomOwner ⟨8320,by decide⟩) (atomSpan ⟨8320,by decide⟩) (atomLeft ⟨8320,by decide⟩) (atomRight ⟨8320,by decide⟩) := by
  have hs : atomSpan ⟨8320,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8320,by decide⟩ = (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8320,by decide⟩ = (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8320_0_0j0
  · exact n8320_0_0j1
  · exact n8320_0_0j2
  · exact n8320_0_0j3
  · exact n8320_0_0j4
  · exact n8320_0_0j5
  · exact n8320_0_0j6
  · exact n8320_0_0j7
  · exact n8320_0_0j8
  · exact n8320_0_0j9
  · exact n8320_0_0j10
private theorem n8321_0_0j0 : SpanFeatureComponent (atomOwner ⟨8321,by decide⟩) 133 (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8321_0_0v (by simp) n8321_0_0t0
private theorem n8321_0_0j1 : SpanFeatureComponent (atomOwner ⟨8321,by decide⟩) 133 (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8321_0_0v (by simp) n8321_0_0t1
private theorem n8321_0_0j2 : SpanFeatureComponent (atomOwner ⟨8321,by decide⟩) 133 (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8321_0_0v (by simp) n8321_0_0t2
private theorem n8321_0_0j3 : SpanFeatureComponent (atomOwner ⟨8321,by decide⟩) 133 (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8321_0_0v (by simp) n8321_0_0t3
private theorem n8321_0_0j5 : SpanFeatureComponent (atomOwner ⟨8321,by decide⟩) 133 (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8321_0_0v (by simp) n8321_0_0t5
private theorem n8321_0_0j6 : SpanFeatureComponent (atomOwner ⟨8321,by decide⟩) 133 (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8321_0_0v (fun _ => activeSpan133) n8321_0_0t6
private theorem n8321_0_0j7 : SpanFeatureComponent (atomOwner ⟨8321,by decide⟩) 133 (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8321_0_0v (by simp) n8321_0_0t7
private theorem n8321_0_0j8 : SpanFeatureComponent (atomOwner ⟨8321,by decide⟩) 133 (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8321_0_0v (by simp) n8321_0_0t8
private theorem n8321_0_0j9 : SpanFeatureComponent (atomOwner ⟨8321,by decide⟩) 133 (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8321_0_0v (by simp) n8321_0_0t9
private theorem n8321_0_0j4 : SpanFeatureComponent (atomOwner ⟨8321,by decide⟩) 133 (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8321_valid endpointValue8322_valid endpointPass8321_4
private theorem n8321_0_0j10 : SpanFeatureComponent (atomOwner ⟨8321,by decide⟩) 133 (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8321_valid endpointValue8322_valid endpointPass8321_10
theorem atomReplay8321 : Numerics.SpanFeatureBounds (atomOwner ⟨8321,by decide⟩) (atomSpan ⟨8321,by decide⟩) (atomLeft ⟨8321,by decide⟩) (atomRight ⟨8321,by decide⟩) := by
  have hs : atomSpan ⟨8321,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8321,by decide⟩ = (⟨3783420037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8321,by decide⟩ = (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8321_0_0j0
  · exact n8321_0_0j1
  · exact n8321_0_0j2
  · exact n8321_0_0j3
  · exact n8321_0_0j4
  · exact n8321_0_0j5
  · exact n8321_0_0j6
  · exact n8321_0_0j7
  · exact n8321_0_0j8
  · exact n8321_0_0j9
  · exact n8321_0_0j10
private theorem n8322_0_0j0 : SpanFeatureComponent (atomOwner ⟨8322,by decide⟩) 133 (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) (⟨2189541,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8322_0_0v (by simp) n8322_0_0t0
private theorem n8322_0_0j1 : SpanFeatureComponent (atomOwner ⟨8322,by decide⟩) 133 (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) (⟨2189541,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8322_0_0v (by simp) n8322_0_0t1
private theorem n8322_0_0j2 : SpanFeatureComponent (atomOwner ⟨8322,by decide⟩) 133 (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) (⟨2189541,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8322_0_0v (by simp) n8322_0_0t2
private theorem n8322_0_0j3 : SpanFeatureComponent (atomOwner ⟨8322,by decide⟩) 133 (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) (⟨2189541,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8322_0_0v (by simp) n8322_0_0t3
private theorem n8322_0_0j5 : SpanFeatureComponent (atomOwner ⟨8322,by decide⟩) 133 (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) (⟨2189541,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8322_0_0v (by simp) n8322_0_0t5
private theorem n8322_0_0j6 : SpanFeatureComponent (atomOwner ⟨8322,by decide⟩) 133 (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) (⟨2189541,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8322_0_0v (fun _ => activeSpan133) n8322_0_0t6
private theorem n8322_0_0j7 : SpanFeatureComponent (atomOwner ⟨8322,by decide⟩) 133 (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) (⟨2189541,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8322_0_0v (by simp) n8322_0_0t7
private theorem n8322_0_0j8 : SpanFeatureComponent (atomOwner ⟨8322,by decide⟩) 133 (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) (⟨2189541,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8322_0_0v (by simp) n8322_0_0t8
private theorem n8322_0_0j9 : SpanFeatureComponent (atomOwner ⟨8322,by decide⟩) 133 (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) (⟨2189541,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8322_0_0v (by simp) n8322_0_0t9
private theorem n8322_0_0j4 : SpanFeatureComponent (atomOwner ⟨8322,by decide⟩) 133 (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) (⟨2189541,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8322_valid endpointValue8323_valid endpointPass8322_4
private theorem n8322_0_0j10 : SpanFeatureComponent (atomOwner ⟨8322,by decide⟩) 133 (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) (⟨2189541,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8322_valid endpointValue8323_valid endpointPass8322_10
theorem atomReplay8322 : Numerics.SpanFeatureBounds (atomOwner ⟨8322,by decide⟩) (atomSpan ⟨8322,by decide⟩) (atomLeft ⟨8322,by decide⟩) (atomRight ⟨8322,by decide⟩) := by
  have hs : atomSpan ⟨8322,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8322,by decide⟩ = (⟨30267787753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8322,by decide⟩ = (⟨2189541,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8322_0_0j0
  · exact n8322_0_0j1
  · exact n8322_0_0j2
  · exact n8322_0_0j3
  · exact n8322_0_0j4
  · exact n8322_0_0j5
  · exact n8322_0_0j6
  · exact n8322_0_0j7
  · exact n8322_0_0j8
  · exact n8322_0_0j9
  · exact n8322_0_0j10
private theorem n8323_0_0j0 : SpanFeatureComponent (atomOwner ⟨8323,by decide⟩) 133 (⟨2189541,3276800,by decide,by decide⟩ : ℚ) (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8323_0_0v (by simp) n8323_0_0t0
private theorem n8323_0_0j1 : SpanFeatureComponent (atomOwner ⟨8323,by decide⟩) 133 (⟨2189541,3276800,by decide,by decide⟩ : ℚ) (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8323_0_0v (by simp) n8323_0_0t1
private theorem n8323_0_0j2 : SpanFeatureComponent (atomOwner ⟨8323,by decide⟩) 133 (⟨2189541,3276800,by decide,by decide⟩ : ℚ) (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8323_0_0v (by simp) n8323_0_0t2
private theorem n8323_0_0j3 : SpanFeatureComponent (atomOwner ⟨8323,by decide⟩) 133 (⟨2189541,3276800,by decide,by decide⟩ : ℚ) (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8323_0_0v (by simp) n8323_0_0t3
private theorem n8323_0_0j5 : SpanFeatureComponent (atomOwner ⟨8323,by decide⟩) 133 (⟨2189541,3276800,by decide,by decide⟩ : ℚ) (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8323_0_0v (by simp) n8323_0_0t5
private theorem n8323_0_0j6 : SpanFeatureComponent (atomOwner ⟨8323,by decide⟩) 133 (⟨2189541,3276800,by decide,by decide⟩ : ℚ) (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8323_0_0v (fun _ => activeSpan133) n8323_0_0t6
private theorem n8323_0_0j7 : SpanFeatureComponent (atomOwner ⟨8323,by decide⟩) 133 (⟨2189541,3276800,by decide,by decide⟩ : ℚ) (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8323_0_0v (by simp) n8323_0_0t7
private theorem n8323_0_0j8 : SpanFeatureComponent (atomOwner ⟨8323,by decide⟩) 133 (⟨2189541,3276800,by decide,by decide⟩ : ℚ) (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8323_0_0v (by simp) n8323_0_0t8
private theorem n8323_0_0j9 : SpanFeatureComponent (atomOwner ⟨8323,by decide⟩) 133 (⟨2189541,3276800,by decide,by decide⟩ : ℚ) (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8323_0_0v (by simp) n8323_0_0t9
private theorem n8323_0_0j4 : SpanFeatureComponent (atomOwner ⟨8323,by decide⟩) 133 (⟨2189541,3276800,by decide,by decide⟩ : ℚ) (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8323_valid endpointValue8324_valid endpointPass8323_4
private theorem n8323_0_0j10 : SpanFeatureComponent (atomOwner ⟨8323,by decide⟩) 133 (⟨2189541,3276800,by decide,by decide⟩ : ℚ) (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8323_valid endpointValue8324_valid endpointPass8323_10
theorem atomReplay8323 : Numerics.SpanFeatureBounds (atomOwner ⟨8323,by decide⟩) (atomSpan ⟨8323,by decide⟩) (atomLeft ⟨8323,by decide⟩) (atomRight ⟨8323,by decide⟩) := by
  have hs : atomSpan ⟨8323,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8323,by decide⟩ = (⟨2189541,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8323,by decide⟩ = (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8323_0_0j0
  · exact n8323_0_0j1
  · exact n8323_0_0j2
  · exact n8323_0_0j3
  · exact n8323_0_0j4
  · exact n8323_0_0j5
  · exact n8323_0_0j6
  · exact n8323_0_0j7
  · exact n8323_0_0j8
  · exact n8323_0_0j9
  · exact n8323_0_0j10
private theorem n8324_0_0j0 : SpanFeatureComponent (atomOwner ⟨8324,by decide⟩) 133 (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8324_0_0v (by simp) n8324_0_0t0
private theorem n8324_0_0j1 : SpanFeatureComponent (atomOwner ⟨8324,by decide⟩) 133 (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8324_0_0v (by simp) n8324_0_0t1
private theorem n8324_0_0j2 : SpanFeatureComponent (atomOwner ⟨8324,by decide⟩) 133 (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8324_0_0v (by simp) n8324_0_0t2
private theorem n8324_0_0j3 : SpanFeatureComponent (atomOwner ⟨8324,by decide⟩) 133 (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8324_0_0v (by simp) n8324_0_0t3
private theorem n8324_0_0j5 : SpanFeatureComponent (atomOwner ⟨8324,by decide⟩) 133 (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8324_0_0v (by simp) n8324_0_0t5
private theorem n8324_0_0j6 : SpanFeatureComponent (atomOwner ⟨8324,by decide⟩) 133 (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8324_0_0v (fun _ => activeSpan133) n8324_0_0t6
private theorem n8324_0_0j7 : SpanFeatureComponent (atomOwner ⟨8324,by decide⟩) 133 (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8324_0_0v (by simp) n8324_0_0t7
private theorem n8324_0_0j8 : SpanFeatureComponent (atomOwner ⟨8324,by decide⟩) 133 (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8324_0_0v (by simp) n8324_0_0t8
private theorem n8324_0_0j9 : SpanFeatureComponent (atomOwner ⟨8324,by decide⟩) 133 (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8324_0_0v (by simp) n8324_0_0t9
private theorem n8324_0_0j4 : SpanFeatureComponent (atomOwner ⟨8324,by decide⟩) 133 (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8324_valid endpointValue8325_valid endpointPass8324_4
private theorem n8324_0_0j10 : SpanFeatureComponent (atomOwner ⟨8324,by decide⟩) 133 (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8324_valid endpointValue8325_valid endpointPass8324_10
theorem atomReplay8324 : Numerics.SpanFeatureBounds (atomOwner ⟨8324,by decide⟩) (atomSpan ⟨8324,by decide⟩) (atomLeft ⟨8324,by decide⟩) (atomRight ⟨8324,by decide⟩) := by
  have hs : atomSpan ⟨8324,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8324,by decide⟩ = (⟨30268641383,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8324,by decide⟩ = (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8324_0_0j0
  · exact n8324_0_0j1
  · exact n8324_0_0j2
  · exact n8324_0_0j3
  · exact n8324_0_0j4
  · exact n8324_0_0j5
  · exact n8324_0_0j6
  · exact n8324_0_0j7
  · exact n8324_0_0j8
  · exact n8324_0_0j9
  · exact n8324_0_0j10
private theorem n8325_0_0j0 : SpanFeatureComponent (atomOwner ⟨8325,by decide⟩) 133 (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8325_0_0v (by simp) n8325_0_0t0
private theorem n8325_0_0j1 : SpanFeatureComponent (atomOwner ⟨8325,by decide⟩) 133 (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8325_0_0v (by simp) n8325_0_0t1
private theorem n8325_0_0j2 : SpanFeatureComponent (atomOwner ⟨8325,by decide⟩) 133 (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8325_0_0v (by simp) n8325_0_0t2
private theorem n8325_0_0j3 : SpanFeatureComponent (atomOwner ⟨8325,by decide⟩) 133 (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8325_0_0v (by simp) n8325_0_0t3
private theorem n8325_0_0j5 : SpanFeatureComponent (atomOwner ⟨8325,by decide⟩) 133 (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8325_0_0v (by simp) n8325_0_0t5
private theorem n8325_0_0j6 : SpanFeatureComponent (atomOwner ⟨8325,by decide⟩) 133 (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8325_0_0v (fun _ => activeSpan133) n8325_0_0t6
private theorem n8325_0_0j7 : SpanFeatureComponent (atomOwner ⟨8325,by decide⟩) 133 (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8325_0_0v (by simp) n8325_0_0t7
private theorem n8325_0_0j8 : SpanFeatureComponent (atomOwner ⟨8325,by decide⟩) 133 (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8325_0_0v (by simp) n8325_0_0t8
private theorem n8325_0_0j9 : SpanFeatureComponent (atomOwner ⟨8325,by decide⟩) 133 (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8325_0_0v (by simp) n8325_0_0t9
private theorem n8325_0_0j4 : SpanFeatureComponent (atomOwner ⟨8325,by decide⟩) 133 (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8325_valid endpointValue8326_valid endpointPass8325_4
private theorem n8325_0_0j10 : SpanFeatureComponent (atomOwner ⟨8325,by decide⟩) 133 (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8325_valid endpointValue8326_valid endpointPass8325_10
theorem atomReplay8325 : Numerics.SpanFeatureBounds (atomOwner ⟨8325,by decide⟩) (atomSpan ⟨8325,by decide⟩) (atomLeft ⟨8325,by decide⟩) (atomRight ⟨8325,by decide⟩) := by
  have hs : atomSpan ⟨8325,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8325,by decide⟩ = (⟨3783633443,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8325,by decide⟩ = (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8325_0_0j0
  · exact n8325_0_0j1
  · exact n8325_0_0j2
  · exact n8325_0_0j3
  · exact n8325_0_0j4
  · exact n8325_0_0j5
  · exact n8325_0_0j6
  · exact n8325_0_0j7
  · exact n8325_0_0j8
  · exact n8325_0_0j9
  · exact n8325_0_0j10
private theorem n8326_0_0j0 : SpanFeatureComponent (atomOwner ⟨8326,by decide⟩) 133 (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) (⟨472967477,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8326_0_0v (by simp) n8326_0_0t0
private theorem n8326_0_0j1 : SpanFeatureComponent (atomOwner ⟨8326,by decide⟩) 133 (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) (⟨472967477,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8326_0_0v (by simp) n8326_0_0t1
private theorem n8326_0_0j2 : SpanFeatureComponent (atomOwner ⟨8326,by decide⟩) 133 (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) (⟨472967477,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8326_0_0v (by simp) n8326_0_0t2
private theorem n8326_0_0j3 : SpanFeatureComponent (atomOwner ⟨8326,by decide⟩) 133 (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) (⟨472967477,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8326_0_0v (by simp) n8326_0_0t3
private theorem n8326_0_0j5 : SpanFeatureComponent (atomOwner ⟨8326,by decide⟩) 133 (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) (⟨472967477,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8326_0_0v (by simp) n8326_0_0t5
private theorem n8326_0_0j6 : SpanFeatureComponent (atomOwner ⟨8326,by decide⟩) 133 (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) (⟨472967477,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8326_0_0v (fun _ => activeSpan133) n8326_0_0t6
private theorem n8326_0_0j7 : SpanFeatureComponent (atomOwner ⟨8326,by decide⟩) 133 (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) (⟨472967477,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8326_0_0v (by simp) n8326_0_0t7
private theorem n8326_0_0j8 : SpanFeatureComponent (atomOwner ⟨8326,by decide⟩) 133 (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) (⟨472967477,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8326_0_0v (by simp) n8326_0_0t8
private theorem n8326_0_0j9 : SpanFeatureComponent (atomOwner ⟨8326,by decide⟩) 133 (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) (⟨472967477,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8326_0_0v (by simp) n8326_0_0t9
private theorem n8326_0_0j4 : SpanFeatureComponent (atomOwner ⟨8326,by decide⟩) 133 (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) (⟨472967477,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8326_valid endpointValue8327_valid endpointPass8326_4
private theorem n8326_0_0j10 : SpanFeatureComponent (atomOwner ⟨8326,by decide⟩) 133 (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) (⟨472967477,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8326_valid endpointValue8327_valid endpointPass8326_10
theorem atomReplay8326 : Numerics.SpanFeatureBounds (atomOwner ⟨8326,by decide⟩) (atomSpan ⟨8326,by decide⟩) (atomLeft ⟨8326,by decide⟩) (atomRight ⟨8326,by decide⟩) := by
  have hs : atomSpan ⟨8326,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8326,by decide⟩ = (⟨1121092343,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8326,by decide⟩ = (⟨472967477,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8326_0_0j0
  · exact n8326_0_0j1
  · exact n8326_0_0j2
  · exact n8326_0_0j3
  · exact n8326_0_0j4
  · exact n8326_0_0j5
  · exact n8326_0_0j6
  · exact n8326_0_0j7
  · exact n8326_0_0j8
  · exact n8326_0_0j9
  · exact n8326_0_0j10
private theorem n8327_0_0j0 : SpanFeatureComponent (atomOwner ⟨8327,by decide⟩) 133 (⟨472967477,707788800,by decide,by decide⟩ : ℚ) (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8327_0_0v (by simp) n8327_0_0t0
private theorem n8327_0_0j1 : SpanFeatureComponent (atomOwner ⟨8327,by decide⟩) 133 (⟨472967477,707788800,by decide,by decide⟩ : ℚ) (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8327_0_0v (by simp) n8327_0_0t1
private theorem n8327_0_0j2 : SpanFeatureComponent (atomOwner ⟨8327,by decide⟩) 133 (⟨472967477,707788800,by decide,by decide⟩ : ℚ) (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8327_0_0v (by simp) n8327_0_0t2
private theorem n8327_0_0j3 : SpanFeatureComponent (atomOwner ⟨8327,by decide⟩) 133 (⟨472967477,707788800,by decide,by decide⟩ : ℚ) (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8327_0_0v (by simp) n8327_0_0t3
private theorem n8327_0_0j5 : SpanFeatureComponent (atomOwner ⟨8327,by decide⟩) 133 (⟨472967477,707788800,by decide,by decide⟩ : ℚ) (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8327_0_0v (by simp) n8327_0_0t5
private theorem n8327_0_0j6 : SpanFeatureComponent (atomOwner ⟨8327,by decide⟩) 133 (⟨472967477,707788800,by decide,by decide⟩ : ℚ) (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8327_0_0v (fun _ => activeSpan133) n8327_0_0t6
private theorem n8327_0_0j7 : SpanFeatureComponent (atomOwner ⟨8327,by decide⟩) 133 (⟨472967477,707788800,by decide,by decide⟩ : ℚ) (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8327_0_0v (by simp) n8327_0_0t7
private theorem n8327_0_0j8 : SpanFeatureComponent (atomOwner ⟨8327,by decide⟩) 133 (⟨472967477,707788800,by decide,by decide⟩ : ℚ) (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8327_0_0v (by simp) n8327_0_0t8
private theorem n8327_0_0j9 : SpanFeatureComponent (atomOwner ⟨8327,by decide⟩) 133 (⟨472967477,707788800,by decide,by decide⟩ : ℚ) (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8327_0_0v (by simp) n8327_0_0t9
private theorem n8327_0_0j4 : SpanFeatureComponent (atomOwner ⟨8327,by decide⟩) 133 (⟨472967477,707788800,by decide,by decide⟩ : ℚ) (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8327_valid endpointValue8328_valid endpointPass8327_4
private theorem n8327_0_0j10 : SpanFeatureComponent (atomOwner ⟨8327,by decide⟩) 133 (⟨472967477,707788800,by decide,by decide⟩ : ℚ) (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8327_valid endpointValue8328_valid endpointPass8327_10
theorem atomReplay8327 : Numerics.SpanFeatureBounds (atomOwner ⟨8327,by decide⟩) (atomSpan ⟨8327,by decide⟩) (atomLeft ⟨8327,by decide⟩) (atomRight ⟨8327,by decide⟩) := by
  have hs : atomSpan ⟨8327,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8327,by decide⟩ = (⟨472967477,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8327,by decide⟩ = (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8327_0_0j0
  · exact n8327_0_0j1
  · exact n8327_0_0j2
  · exact n8327_0_0j3
  · exact n8327_0_0j4
  · exact n8327_0_0j5
  · exact n8327_0_0j6
  · exact n8327_0_0j7
  · exact n8327_0_0j8
  · exact n8327_0_0j9
  · exact n8327_0_0j10
private theorem n8328_0_0j0 : SpanFeatureComponent (atomOwner ⟨8328,by decide⟩) 133 (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) (⟨140142443,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8328_0_0v (by simp) n8328_0_0t0
private theorem n8328_0_0j1 : SpanFeatureComponent (atomOwner ⟨8328,by decide⟩) 133 (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) (⟨140142443,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8328_0_0v (by simp) n8328_0_0t1
private theorem n8328_0_0j2 : SpanFeatureComponent (atomOwner ⟨8328,by decide⟩) 133 (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) (⟨140142443,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8328_0_0v (by simp) n8328_0_0t2
private theorem n8328_0_0j3 : SpanFeatureComponent (atomOwner ⟨8328,by decide⟩) 133 (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) (⟨140142443,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8328_0_0v (by simp) n8328_0_0t3
private theorem n8328_0_0j5 : SpanFeatureComponent (atomOwner ⟨8328,by decide⟩) 133 (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) (⟨140142443,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8328_0_0v (by simp) n8328_0_0t5
private theorem n8328_0_0j6 : SpanFeatureComponent (atomOwner ⟨8328,by decide⟩) 133 (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) (⟨140142443,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8328_0_0v (fun _ => activeSpan133) n8328_0_0t6
private theorem n8328_0_0j7 : SpanFeatureComponent (atomOwner ⟨8328,by decide⟩) 133 (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) (⟨140142443,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8328_0_0v (by simp) n8328_0_0t7
private theorem n8328_0_0j8 : SpanFeatureComponent (atomOwner ⟨8328,by decide⟩) 133 (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) (⟨140142443,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8328_0_0v (by simp) n8328_0_0t8
private theorem n8328_0_0j9 : SpanFeatureComponent (atomOwner ⟨8328,by decide⟩) 133 (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) (⟨140142443,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8328_0_0v (by simp) n8328_0_0t9
private theorem n8328_0_0j4 : SpanFeatureComponent (atomOwner ⟨8328,by decide⟩) 133 (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) (⟨140142443,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8328_valid endpointValue8329_valid endpointPass8328_4
private theorem n8328_0_0j10 : SpanFeatureComponent (atomOwner ⟨8328,by decide⟩) 133 (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) (⟨140142443,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8328_valid endpointValue8329_valid endpointPass8328_10
theorem atomReplay8328 : Numerics.SpanFeatureBounds (atomOwner ⟨8328,by decide⟩) (atomSpan ⟨8328,by decide⟩) (atomLeft ⟨8328,by decide⟩) (atomRight ⟨8328,by decide⟩) := by
  have hs : atomSpan ⟨8328,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8328,by decide⟩ = (⟨30270343339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8328,by decide⟩ = (⟨140142443,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8328_0_0j0
  · exact n8328_0_0j1
  · exact n8328_0_0j2
  · exact n8328_0_0j3
  · exact n8328_0_0j4
  · exact n8328_0_0j5
  · exact n8328_0_0j6
  · exact n8328_0_0j7
  · exact n8328_0_0j8
  · exact n8328_0_0j9
  · exact n8328_0_0j10
private theorem n8329_0_0j0 : SpanFeatureComponent (atomOwner ⟨8329,by decide⟩) 133 (⟨140142443,209715200,by decide,by decide⟩ : ℚ) (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8329_0_0v (by simp) n8329_0_0t0
private theorem n8329_0_0j1 : SpanFeatureComponent (atomOwner ⟨8329,by decide⟩) 133 (⟨140142443,209715200,by decide,by decide⟩ : ℚ) (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8329_0_0v (by simp) n8329_0_0t1
private theorem n8329_0_0j2 : SpanFeatureComponent (atomOwner ⟨8329,by decide⟩) 133 (⟨140142443,209715200,by decide,by decide⟩ : ℚ) (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8329_0_0v (by simp) n8329_0_0t2
private theorem n8329_0_0j3 : SpanFeatureComponent (atomOwner ⟨8329,by decide⟩) 133 (⟨140142443,209715200,by decide,by decide⟩ : ℚ) (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8329_0_0v (by simp) n8329_0_0t3
private theorem n8329_0_0j5 : SpanFeatureComponent (atomOwner ⟨8329,by decide⟩) 133 (⟨140142443,209715200,by decide,by decide⟩ : ℚ) (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8329_0_0v (by simp) n8329_0_0t5
private theorem n8329_0_0j6 : SpanFeatureComponent (atomOwner ⟨8329,by decide⟩) 133 (⟨140142443,209715200,by decide,by decide⟩ : ℚ) (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8329_0_0v (fun _ => activeSpan133) n8329_0_0t6
private theorem n8329_0_0j7 : SpanFeatureComponent (atomOwner ⟨8329,by decide⟩) 133 (⟨140142443,209715200,by decide,by decide⟩ : ℚ) (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8329_0_0v (by simp) n8329_0_0t7
private theorem n8329_0_0j8 : SpanFeatureComponent (atomOwner ⟨8329,by decide⟩) 133 (⟨140142443,209715200,by decide,by decide⟩ : ℚ) (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8329_0_0v (by simp) n8329_0_0t8
private theorem n8329_0_0j9 : SpanFeatureComponent (atomOwner ⟨8329,by decide⟩) 133 (⟨140142443,209715200,by decide,by decide⟩ : ℚ) (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8329_0_0v (by simp) n8329_0_0t9
private theorem n8329_0_0j4 : SpanFeatureComponent (atomOwner ⟨8329,by decide⟩) 133 (⟨140142443,209715200,by decide,by decide⟩ : ℚ) (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8329_valid endpointValue8330_valid endpointPass8329_4
private theorem n8329_0_0j10 : SpanFeatureComponent (atomOwner ⟨8329,by decide⟩) 133 (⟨140142443,209715200,by decide,by decide⟩ : ℚ) (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8329_valid endpointValue8330_valid endpointPass8329_10
theorem atomReplay8329 : Numerics.SpanFeatureBounds (atomOwner ⟨8329,by decide⟩) (atomSpan ⟨8329,by decide⟩) (atomLeft ⟨8329,by decide⟩) (atomRight ⟨8329,by decide⟩) := by
  have hs : atomSpan ⟨8329,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8329,by decide⟩ = (⟨140142443,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8329,by decide⟩ = (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8329_0_0j0
  · exact n8329_0_0j1
  · exact n8329_0_0j2
  · exact n8329_0_0j3
  · exact n8329_0_0j4
  · exact n8329_0_0j5
  · exact n8329_0_0j6
  · exact n8329_0_0j7
  · exact n8329_0_0j8
  · exact n8329_0_0j9
  · exact n8329_0_0j10
private theorem n8330_0_0j0 : SpanFeatureComponent (atomOwner ⟨8330,by decide⟩) 133 (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) (⟨7390531,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8330_0_0v (by simp) n8330_0_0t0
private theorem n8330_0_0j1 : SpanFeatureComponent (atomOwner ⟨8330,by decide⟩) 133 (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) (⟨7390531,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8330_0_0v (by simp) n8330_0_0t1
private theorem n8330_0_0j2 : SpanFeatureComponent (atomOwner ⟨8330,by decide⟩) 133 (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) (⟨7390531,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8330_0_0v (by simp) n8330_0_0t2
private theorem n8330_0_0j3 : SpanFeatureComponent (atomOwner ⟨8330,by decide⟩) 133 (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) (⟨7390531,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8330_0_0v (by simp) n8330_0_0t3
private theorem n8330_0_0j5 : SpanFeatureComponent (atomOwner ⟨8330,by decide⟩) 133 (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) (⟨7390531,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8330_0_0v (by simp) n8330_0_0t5
private theorem n8330_0_0j6 : SpanFeatureComponent (atomOwner ⟨8330,by decide⟩) 133 (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) (⟨7390531,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8330_0_0v (fun _ => activeSpan133) n8330_0_0t6
private theorem n8330_0_0j7 : SpanFeatureComponent (atomOwner ⟨8330,by decide⟩) 133 (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) (⟨7390531,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8330_0_0v (by simp) n8330_0_0t7
private theorem n8330_0_0j8 : SpanFeatureComponent (atomOwner ⟨8330,by decide⟩) 133 (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) (⟨7390531,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8330_0_0v (by simp) n8330_0_0t8
private theorem n8330_0_0j9 : SpanFeatureComponent (atomOwner ⟨8330,by decide⟩) 133 (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) (⟨7390531,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8330_0_0v (by simp) n8330_0_0t9
private theorem n8330_0_0j4 : SpanFeatureComponent (atomOwner ⟨8330,by decide⟩) 133 (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) (⟨7390531,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8330_valid endpointValue8331_valid endpointPass8330_4
private theorem n8330_0_0j10 : SpanFeatureComponent (atomOwner ⟨8330,by decide⟩) 133 (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) (⟨7390531,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8330_valid endpointValue8331_valid endpointPass8330_10
theorem atomReplay8330 : Numerics.SpanFeatureBounds (atomOwner ⟨8330,by decide⟩) (atomSpan ⟨8330,by decide⟩) (atomLeft ⟨8330,by decide⟩) (atomRight ⟨8330,by decide⟩) := by
  have hs : atomSpan ⟨8330,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8330,by decide⟩ = (⟨30271191569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8330,by decide⟩ = (⟨7390531,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8330_0_0j0
  · exact n8330_0_0j1
  · exact n8330_0_0j2
  · exact n8330_0_0j3
  · exact n8330_0_0j4
  · exact n8330_0_0j5
  · exact n8330_0_0j6
  · exact n8330_0_0j7
  · exact n8330_0_0j8
  · exact n8330_0_0j9
  · exact n8330_0_0j10
private theorem n8331_0_0j0 : SpanFeatureComponent (atomOwner ⟨8331,by decide⟩) 133 (⟨7390531,11059200,by decide,by decide⟩ : ℚ) (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8331_0_0v (by simp) n8331_0_0t0
private theorem n8331_0_0j1 : SpanFeatureComponent (atomOwner ⟨8331,by decide⟩) 133 (⟨7390531,11059200,by decide,by decide⟩ : ℚ) (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8331_0_0v (by simp) n8331_0_0t1
private theorem n8331_0_0j2 : SpanFeatureComponent (atomOwner ⟨8331,by decide⟩) 133 (⟨7390531,11059200,by decide,by decide⟩ : ℚ) (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8331_0_0v (by simp) n8331_0_0t2
private theorem n8331_0_0j3 : SpanFeatureComponent (atomOwner ⟨8331,by decide⟩) 133 (⟨7390531,11059200,by decide,by decide⟩ : ℚ) (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8331_0_0v (by simp) n8331_0_0t3
private theorem n8331_0_0j5 : SpanFeatureComponent (atomOwner ⟨8331,by decide⟩) 133 (⟨7390531,11059200,by decide,by decide⟩ : ℚ) (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8331_0_0v (by simp) n8331_0_0t5
private theorem n8331_0_0j6 : SpanFeatureComponent (atomOwner ⟨8331,by decide⟩) 133 (⟨7390531,11059200,by decide,by decide⟩ : ℚ) (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8331_0_0v (fun _ => activeSpan133) n8331_0_0t6
private theorem n8331_0_0j7 : SpanFeatureComponent (atomOwner ⟨8331,by decide⟩) 133 (⟨7390531,11059200,by decide,by decide⟩ : ℚ) (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8331_0_0v (by simp) n8331_0_0t7
private theorem n8331_0_0j8 : SpanFeatureComponent (atomOwner ⟨8331,by decide⟩) 133 (⟨7390531,11059200,by decide,by decide⟩ : ℚ) (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8331_0_0v (by simp) n8331_0_0t8
private theorem n8331_0_0j9 : SpanFeatureComponent (atomOwner ⟨8331,by decide⟩) 133 (⟨7390531,11059200,by decide,by decide⟩ : ℚ) (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8331_0_0v (by simp) n8331_0_0t9
private theorem n8331_0_0j4 : SpanFeatureComponent (atomOwner ⟨8331,by decide⟩) 133 (⟨7390531,11059200,by decide,by decide⟩ : ℚ) (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8331_valid endpointValue8332_valid endpointPass8331_4
private theorem n8331_0_0j10 : SpanFeatureComponent (atomOwner ⟨8331,by decide⟩) 133 (⟨7390531,11059200,by decide,by decide⟩ : ℚ) (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8331_valid endpointValue8332_valid endpointPass8331_10
theorem atomReplay8331 : Numerics.SpanFeatureBounds (atomOwner ⟨8331,by decide⟩) (atomSpan ⟨8331,by decide⟩) (atomLeft ⟨8331,by decide⟩) (atomRight ⟨8331,by decide⟩) := by
  have hs : atomSpan ⟨8331,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8331,by decide⟩ = (⟨7390531,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8331,by decide⟩ = (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8331_0_0j0
  · exact n8331_0_0j1
  · exact n8331_0_0j2
  · exact n8331_0_0j3
  · exact n8331_0_0j4
  · exact n8331_0_0j5
  · exact n8331_0_0j6
  · exact n8331_0_0j7
  · exact n8331_0_0j8
  · exact n8331_0_0j9
  · exact n8331_0_0j10
private theorem n8332_0_0j0 : SpanFeatureComponent (atomOwner ⟨8332,by decide⟩) 133 (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8332_0_0v (by simp) n8332_0_0t0
private theorem n8332_0_0j1 : SpanFeatureComponent (atomOwner ⟨8332,by decide⟩) 133 (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8332_0_0v (by simp) n8332_0_0t1
private theorem n8332_0_0j2 : SpanFeatureComponent (atomOwner ⟨8332,by decide⟩) 133 (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8332_0_0v (by simp) n8332_0_0t2
private theorem n8332_0_0j3 : SpanFeatureComponent (atomOwner ⟨8332,by decide⟩) 133 (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8332_0_0v (by simp) n8332_0_0t3
private theorem n8332_0_0j5 : SpanFeatureComponent (atomOwner ⟨8332,by decide⟩) 133 (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8332_0_0v (by simp) n8332_0_0t5
private theorem n8332_0_0j6 : SpanFeatureComponent (atomOwner ⟨8332,by decide⟩) 133 (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8332_0_0v (fun _ => activeSpan133) n8332_0_0t6
private theorem n8332_0_0j7 : SpanFeatureComponent (atomOwner ⟨8332,by decide⟩) 133 (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8332_0_0v (by simp) n8332_0_0t7
private theorem n8332_0_0j8 : SpanFeatureComponent (atomOwner ⟨8332,by decide⟩) 133 (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8332_0_0v (by simp) n8332_0_0t8
private theorem n8332_0_0j9 : SpanFeatureComponent (atomOwner ⟨8332,by decide⟩) 133 (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8332_0_0v (by simp) n8332_0_0t9
private theorem n8332_0_0j4 : SpanFeatureComponent (atomOwner ⟨8332,by decide⟩) 133 (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8332_valid endpointValue8333_valid endpointPass8332_4
private theorem n8332_0_0j10 : SpanFeatureComponent (atomOwner ⟨8332,by decide⟩) 133 (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8332_valid endpointValue8333_valid endpointPass8332_10
theorem atomReplay8332 : Numerics.SpanFeatureBounds (atomOwner ⟨8332,by decide⟩) (atomSpan ⟨8332,by decide⟩) (atomLeft ⟨8332,by decide⟩) (atomRight ⟨8332,by decide⟩) := by
  have hs : atomSpan ⟨8332,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8332,by decide⟩ = (⟨1121186589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8332,by decide⟩ = (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8332_0_0j0
  · exact n8332_0_0j1
  · exact n8332_0_0j2
  · exact n8332_0_0j3
  · exact n8332_0_0j4
  · exact n8332_0_0j5
  · exact n8332_0_0j6
  · exact n8332_0_0j7
  · exact n8332_0_0j8
  · exact n8332_0_0j9
  · exact n8332_0_0j10
private theorem n8333_0_0j0 : SpanFeatureComponent (atomOwner ⟨8333,by decide⟩) 133 (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8333_0_0v (by simp) n8333_0_0t0
private theorem n8333_0_0j1 : SpanFeatureComponent (atomOwner ⟨8333,by decide⟩) 133 (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8333_0_0v (by simp) n8333_0_0t1
private theorem n8333_0_0j2 : SpanFeatureComponent (atomOwner ⟨8333,by decide⟩) 133 (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8333_0_0v (by simp) n8333_0_0t2
private theorem n8333_0_0j3 : SpanFeatureComponent (atomOwner ⟨8333,by decide⟩) 133 (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8333_0_0v (by simp) n8333_0_0t3
private theorem n8333_0_0j5 : SpanFeatureComponent (atomOwner ⟨8333,by decide⟩) 133 (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8333_0_0v (by simp) n8333_0_0t5
private theorem n8333_0_0j6 : SpanFeatureComponent (atomOwner ⟨8333,by decide⟩) 133 (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8333_0_0v (fun _ => activeSpan133) n8333_0_0t6
private theorem n8333_0_0j7 : SpanFeatureComponent (atomOwner ⟨8333,by decide⟩) 133 (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8333_0_0v (by simp) n8333_0_0t7
private theorem n8333_0_0j8 : SpanFeatureComponent (atomOwner ⟨8333,by decide⟩) 133 (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8333_0_0v (by simp) n8333_0_0t8
private theorem n8333_0_0j9 : SpanFeatureComponent (atomOwner ⟨8333,by decide⟩) 133 (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8333_0_0v (by simp) n8333_0_0t9
private theorem n8333_0_0j4 : SpanFeatureComponent (atomOwner ⟨8333,by decide⟩) 133 (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8333_valid endpointValue8334_valid endpointPass8333_4
private theorem n8333_0_0j10 : SpanFeatureComponent (atomOwner ⟨8333,by decide⟩) 133 (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8333_valid endpointValue8334_valid endpointPass8333_10
theorem atomReplay8333 : Numerics.SpanFeatureBounds (atomOwner ⟨8333,by decide⟩) (atomSpan ⟨8333,by decide⟩) (atomLeft ⟨8333,by decide⟩) (atomRight ⟨8333,by decide⟩) := by
  have hs : atomSpan ⟨8333,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8333,by decide⟩ = (⟨3784057543,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8333,by decide⟩ = (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8333_0_0j0
  · exact n8333_0_0j1
  · exact n8333_0_0j2
  · exact n8333_0_0j3
  · exact n8333_0_0j4
  · exact n8333_0_0j5
  · exact n8333_0_0j6
  · exact n8333_0_0j7
  · exact n8333_0_0j8
  · exact n8333_0_0j9
  · exact n8333_0_0j10
private theorem n8334_0_0j0 : SpanFeatureComponent (atomOwner ⟨8334,by decide⟩) 133 (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) (⟨17519273,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8334_0_0v (by simp) n8334_0_0t0
private theorem n8334_0_0j1 : SpanFeatureComponent (atomOwner ⟨8334,by decide⟩) 133 (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) (⟨17519273,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8334_0_0v (by simp) n8334_0_0t1
private theorem n8334_0_0j2 : SpanFeatureComponent (atomOwner ⟨8334,by decide⟩) 133 (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) (⟨17519273,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8334_0_0v (by simp) n8334_0_0t2
private theorem n8334_0_0j3 : SpanFeatureComponent (atomOwner ⟨8334,by decide⟩) 133 (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) (⟨17519273,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8334_0_0v (by simp) n8334_0_0t3
private theorem n8334_0_0j5 : SpanFeatureComponent (atomOwner ⟨8334,by decide⟩) 133 (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) (⟨17519273,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8334_0_0v (by simp) n8334_0_0t5
private theorem n8334_0_0j6 : SpanFeatureComponent (atomOwner ⟨8334,by decide⟩) 133 (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) (⟨17519273,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8334_0_0v (fun _ => activeSpan133) n8334_0_0t6
private theorem n8334_0_0j7 : SpanFeatureComponent (atomOwner ⟨8334,by decide⟩) 133 (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) (⟨17519273,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8334_0_0v (by simp) n8334_0_0t7
private theorem n8334_0_0j8 : SpanFeatureComponent (atomOwner ⟨8334,by decide⟩) 133 (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) (⟨17519273,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8334_0_0v (by simp) n8334_0_0t8
private theorem n8334_0_0j9 : SpanFeatureComponent (atomOwner ⟨8334,by decide⟩) 133 (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) (⟨17519273,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8334_0_0v (by simp) n8334_0_0t9
private theorem n8334_0_0j4 : SpanFeatureComponent (atomOwner ⟨8334,by decide⟩) 133 (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) (⟨17519273,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8334_valid endpointValue8335_valid endpointPass8334_4
private theorem n8334_0_0j10 : SpanFeatureComponent (atomOwner ⟨8334,by decide⟩) 133 (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) (⟨17519273,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8334_valid endpointValue8335_valid endpointPass8334_10
theorem atomReplay8334 : Numerics.SpanFeatureBounds (atomOwner ⟨8334,by decide⟩) (atomSpan ⟨8334,by decide⟩) (atomLeft ⟨8334,by decide⟩) (atomRight ⟨8334,by decide⟩) := by
  have hs : atomSpan ⟨8334,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8334,by decide⟩ = (⟨30272882293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8334,by decide⟩ = (⟨17519273,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8334_0_0j0
  · exact n8334_0_0j1
  · exact n8334_0_0j2
  · exact n8334_0_0j3
  · exact n8334_0_0j4
  · exact n8334_0_0j5
  · exact n8334_0_0j6
  · exact n8334_0_0j7
  · exact n8334_0_0j8
  · exact n8334_0_0j9
  · exact n8334_0_0j10
private theorem n8335_0_0j0 : SpanFeatureComponent (atomOwner ⟨8335,by decide⟩) 133 (⟨17519273,26214400,by decide,by decide⟩ : ℚ) (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8335_0_0v (by simp) n8335_0_0t0
private theorem n8335_0_0j1 : SpanFeatureComponent (atomOwner ⟨8335,by decide⟩) 133 (⟨17519273,26214400,by decide,by decide⟩ : ℚ) (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8335_0_0v (by simp) n8335_0_0t1
private theorem n8335_0_0j2 : SpanFeatureComponent (atomOwner ⟨8335,by decide⟩) 133 (⟨17519273,26214400,by decide,by decide⟩ : ℚ) (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8335_0_0v (by simp) n8335_0_0t2
private theorem n8335_0_0j3 : SpanFeatureComponent (atomOwner ⟨8335,by decide⟩) 133 (⟨17519273,26214400,by decide,by decide⟩ : ℚ) (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8335_0_0v (by simp) n8335_0_0t3
private theorem n8335_0_0j5 : SpanFeatureComponent (atomOwner ⟨8335,by decide⟩) 133 (⟨17519273,26214400,by decide,by decide⟩ : ℚ) (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8335_0_0v (by simp) n8335_0_0t5
private theorem n8335_0_0j6 : SpanFeatureComponent (atomOwner ⟨8335,by decide⟩) 133 (⟨17519273,26214400,by decide,by decide⟩ : ℚ) (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8335_0_0v (fun _ => activeSpan133) n8335_0_0t6
private theorem n8335_0_0j7 : SpanFeatureComponent (atomOwner ⟨8335,by decide⟩) 133 (⟨17519273,26214400,by decide,by decide⟩ : ℚ) (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8335_0_0v (by simp) n8335_0_0t7
private theorem n8335_0_0j8 : SpanFeatureComponent (atomOwner ⟨8335,by decide⟩) 133 (⟨17519273,26214400,by decide,by decide⟩ : ℚ) (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8335_0_0v (by simp) n8335_0_0t8
private theorem n8335_0_0j9 : SpanFeatureComponent (atomOwner ⟨8335,by decide⟩) 133 (⟨17519273,26214400,by decide,by decide⟩ : ℚ) (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8335_0_0v (by simp) n8335_0_0t9
private theorem n8335_0_0j4 : SpanFeatureComponent (atomOwner ⟨8335,by decide⟩) 133 (⟨17519273,26214400,by decide,by decide⟩ : ℚ) (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8335_valid endpointValue8336_valid endpointPass8335_4
private theorem n8335_0_0j10 : SpanFeatureComponent (atomOwner ⟨8335,by decide⟩) 133 (⟨17519273,26214400,by decide,by decide⟩ : ℚ) (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8335_valid endpointValue8336_valid endpointPass8335_10
theorem atomReplay8335 : Numerics.SpanFeatureBounds (atomOwner ⟨8335,by decide⟩) (atomSpan ⟨8335,by decide⟩) (atomLeft ⟨8335,by decide⟩) (atomRight ⟨8335,by decide⟩) := by
  have hs : atomSpan ⟨8335,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8335,by decide⟩ = (⟨17519273,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8335,by decide⟩ = (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8335_0_0j0
  · exact n8335_0_0j1
  · exact n8335_0_0j2
  · exact n8335_0_0j3
  · exact n8335_0_0j4
  · exact n8335_0_0j5
  · exact n8335_0_0j6
  · exact n8335_0_0j7
  · exact n8335_0_0j8
  · exact n8335_0_0j9
  · exact n8335_0_0j10
private theorem n8336_0_0j0 : SpanFeatureComponent (atomOwner ⟨8336,by decide⟩) 133 (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8336_0_0v (by simp) n8336_0_0t0
private theorem n8336_0_0j1 : SpanFeatureComponent (atomOwner ⟨8336,by decide⟩) 133 (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8336_0_0v (by simp) n8336_0_0t1
private theorem n8336_0_0j2 : SpanFeatureComponent (atomOwner ⟨8336,by decide⟩) 133 (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8336_0_0v (by simp) n8336_0_0t2
private theorem n8336_0_0j3 : SpanFeatureComponent (atomOwner ⟨8336,by decide⟩) 133 (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8336_0_0v (by simp) n8336_0_0t3
private theorem n8336_0_0j5 : SpanFeatureComponent (atomOwner ⟨8336,by decide⟩) 133 (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8336_0_0v (by simp) n8336_0_0t5
private theorem n8336_0_0j6 : SpanFeatureComponent (atomOwner ⟨8336,by decide⟩) 133 (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8336_0_0v (fun _ => activeSpan133) n8336_0_0t6
private theorem n8336_0_0j7 : SpanFeatureComponent (atomOwner ⟨8336,by decide⟩) 133 (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8336_0_0v (by simp) n8336_0_0t7
private theorem n8336_0_0j8 : SpanFeatureComponent (atomOwner ⟨8336,by decide⟩) 133 (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8336_0_0v (by simp) n8336_0_0t8
private theorem n8336_0_0j9 : SpanFeatureComponent (atomOwner ⟨8336,by decide⟩) 133 (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8336_0_0v (by simp) n8336_0_0t9
private theorem n8336_0_0j4 : SpanFeatureComponent (atomOwner ⟨8336,by decide⟩) 133 (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8336_valid endpointValue8337_valid endpointPass8336_4
private theorem n8336_0_0j10 : SpanFeatureComponent (atomOwner ⟨8336,by decide⟩) 133 (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8336_valid endpointValue8337_valid endpointPass8336_10
theorem atomReplay8336 : Numerics.SpanFeatureBounds (atomOwner ⟨8336,by decide⟩) (atomSpan ⟨8336,by decide⟩) (atomLeft ⟨8336,by decide⟩) (atomRight ⟨8336,by decide⟩) := by
  have hs : atomSpan ⟨8336,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8336,by decide⟩ = (⟨30273724691,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8336,by decide⟩ = (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8336_0_0j0
  · exact n8336_0_0j1
  · exact n8336_0_0j2
  · exact n8336_0_0j3
  · exact n8336_0_0j4
  · exact n8336_0_0j5
  · exact n8336_0_0j6
  · exact n8336_0_0j7
  · exact n8336_0_0j8
  · exact n8336_0_0j9
  · exact n8336_0_0j10
private theorem n8337_0_0j0 : SpanFeatureComponent (atomOwner ⟨8337,by decide⟩) 133 (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8337_0_0v (by simp) n8337_0_0t0
private theorem n8337_0_0j1 : SpanFeatureComponent (atomOwner ⟨8337,by decide⟩) 133 (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8337_0_0v (by simp) n8337_0_0t1
private theorem n8337_0_0j2 : SpanFeatureComponent (atomOwner ⟨8337,by decide⟩) 133 (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8337_0_0v (by simp) n8337_0_0t2
private theorem n8337_0_0j3 : SpanFeatureComponent (atomOwner ⟨8337,by decide⟩) 133 (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8337_0_0v (by simp) n8337_0_0t3
private theorem n8337_0_0j5 : SpanFeatureComponent (atomOwner ⟨8337,by decide⟩) 133 (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8337_0_0v (by simp) n8337_0_0t5
private theorem n8337_0_0j6 : SpanFeatureComponent (atomOwner ⟨8337,by decide⟩) 133 (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8337_0_0v (fun _ => activeSpan133) n8337_0_0t6
private theorem n8337_0_0j7 : SpanFeatureComponent (atomOwner ⟨8337,by decide⟩) 133 (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8337_0_0v (by simp) n8337_0_0t7
private theorem n8337_0_0j8 : SpanFeatureComponent (atomOwner ⟨8337,by decide⟩) 133 (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8337_0_0v (by simp) n8337_0_0t8
private theorem n8337_0_0j9 : SpanFeatureComponent (atomOwner ⟨8337,by decide⟩) 133 (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8337_0_0v (by simp) n8337_0_0t9
private theorem n8337_0_0j4 : SpanFeatureComponent (atomOwner ⟨8337,by decide⟩) 133 (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8337_valid endpointValue8338_valid endpointPass8337_4
private theorem n8337_0_0j10 : SpanFeatureComponent (atomOwner ⟨8337,by decide⟩) 133 (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8337_valid endpointValue8338_valid endpointPass8337_10
theorem atomReplay8337 : Numerics.SpanFeatureBounds (atomOwner ⟨8337,by decide⟩) (atomSpan ⟨8337,by decide⟩) (atomLeft ⟨8337,by decide⟩) (atomRight ⟨8337,by decide⟩) := by
  have hs : atomSpan ⟨8337,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8337,by decide⟩ = (⟨3784268141,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8337,by decide⟩ = (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8337_0_0j0
  · exact n8337_0_0j1
  · exact n8337_0_0j2
  · exact n8337_0_0j3
  · exact n8337_0_0j4
  · exact n8337_0_0j5
  · exact n8337_0_0j6
  · exact n8337_0_0j7
  · exact n8337_0_0j8
  · exact n8337_0_0j9
  · exact n8337_0_0j10
private theorem n8338_0_0j0 : SpanFeatureComponent (atomOwner ⟨8338,by decide⟩) 133 (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) (⟨59130829,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8338_0_0v (by simp) n8338_0_0t0
private theorem n8338_0_0j1 : SpanFeatureComponent (atomOwner ⟨8338,by decide⟩) 133 (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) (⟨59130829,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8338_0_0v (by simp) n8338_0_0t1
private theorem n8338_0_0j2 : SpanFeatureComponent (atomOwner ⟨8338,by decide⟩) 133 (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) (⟨59130829,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8338_0_0v (by simp) n8338_0_0t2
private theorem n8338_0_0j3 : SpanFeatureComponent (atomOwner ⟨8338,by decide⟩) 133 (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) (⟨59130829,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8338_0_0v (by simp) n8338_0_0t3
private theorem n8338_0_0j5 : SpanFeatureComponent (atomOwner ⟨8338,by decide⟩) 133 (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) (⟨59130829,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8338_0_0v (by simp) n8338_0_0t5
private theorem n8338_0_0j6 : SpanFeatureComponent (atomOwner ⟨8338,by decide⟩) 133 (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) (⟨59130829,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8338_0_0v (fun _ => activeSpan133) n8338_0_0t6
private theorem n8338_0_0j7 : SpanFeatureComponent (atomOwner ⟨8338,by decide⟩) 133 (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) (⟨59130829,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8338_0_0v (by simp) n8338_0_0t7
private theorem n8338_0_0j8 : SpanFeatureComponent (atomOwner ⟨8338,by decide⟩) 133 (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) (⟨59130829,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8338_0_0v (by simp) n8338_0_0t8
private theorem n8338_0_0j9 : SpanFeatureComponent (atomOwner ⟨8338,by decide⟩) 133 (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) (⟨59130829,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8338_0_0v (by simp) n8338_0_0t9
private theorem n8338_0_0j4 : SpanFeatureComponent (atomOwner ⟨8338,by decide⟩) 133 (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) (⟨59130829,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8338_valid endpointValue8339_valid endpointPass8338_4
private theorem n8338_0_0j10 : SpanFeatureComponent (atomOwner ⟨8338,by decide⟩) 133 (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) (⟨59130829,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8338_valid endpointValue8339_valid endpointPass8338_10
theorem atomReplay8338 : Numerics.SpanFeatureBounds (atomOwner ⟨8338,by decide⟩) (atomSpan ⟨8338,by decide⟩) (atomLeft ⟨8338,by decide⟩) (atomRight ⟨8338,by decide⟩) := by
  have hs : atomSpan ⟨8338,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8338,by decide⟩ = (⟨1121280187,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8338,by decide⟩ = (⟨59130829,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8338_0_0j0
  · exact n8338_0_0j1
  · exact n8338_0_0j2
  · exact n8338_0_0j3
  · exact n8338_0_0j4
  · exact n8338_0_0j5
  · exact n8338_0_0j6
  · exact n8338_0_0j7
  · exact n8338_0_0j8
  · exact n8338_0_0j9
  · exact n8338_0_0j10
private theorem n8339_0_0j0 : SpanFeatureComponent (atomOwner ⟨8339,by decide⟩) 133 (⟨59130829,88473600,by decide,by decide⟩ : ℚ) (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8339_0_0v (by simp) n8339_0_0t0
private theorem n8339_0_0j1 : SpanFeatureComponent (atomOwner ⟨8339,by decide⟩) 133 (⟨59130829,88473600,by decide,by decide⟩ : ℚ) (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8339_0_0v (by simp) n8339_0_0t1
private theorem n8339_0_0j2 : SpanFeatureComponent (atomOwner ⟨8339,by decide⟩) 133 (⟨59130829,88473600,by decide,by decide⟩ : ℚ) (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8339_0_0v (by simp) n8339_0_0t2
private theorem n8339_0_0j3 : SpanFeatureComponent (atomOwner ⟨8339,by decide⟩) 133 (⟨59130829,88473600,by decide,by decide⟩ : ℚ) (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8339_0_0v (by simp) n8339_0_0t3
private theorem n8339_0_0j5 : SpanFeatureComponent (atomOwner ⟨8339,by decide⟩) 133 (⟨59130829,88473600,by decide,by decide⟩ : ℚ) (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8339_0_0v (by simp) n8339_0_0t5
private theorem n8339_0_0j6 : SpanFeatureComponent (atomOwner ⟨8339,by decide⟩) 133 (⟨59130829,88473600,by decide,by decide⟩ : ℚ) (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8339_0_0v (fun _ => activeSpan133) n8339_0_0t6
private theorem n8339_0_0j7 : SpanFeatureComponent (atomOwner ⟨8339,by decide⟩) 133 (⟨59130829,88473600,by decide,by decide⟩ : ℚ) (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8339_0_0v (by simp) n8339_0_0t7
private theorem n8339_0_0j8 : SpanFeatureComponent (atomOwner ⟨8339,by decide⟩) 133 (⟨59130829,88473600,by decide,by decide⟩ : ℚ) (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8339_0_0v (by simp) n8339_0_0t8
private theorem n8339_0_0j9 : SpanFeatureComponent (atomOwner ⟨8339,by decide⟩) 133 (⟨59130829,88473600,by decide,by decide⟩ : ℚ) (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8339_0_0v (by simp) n8339_0_0t9
private theorem n8339_0_0j4 : SpanFeatureComponent (atomOwner ⟨8339,by decide⟩) 133 (⟨59130829,88473600,by decide,by decide⟩ : ℚ) (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8339_valid endpointValue8340_valid endpointPass8339_4
private theorem n8339_0_0j10 : SpanFeatureComponent (atomOwner ⟨8339,by decide⟩) 133 (⟨59130829,88473600,by decide,by decide⟩ : ℚ) (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8339_valid endpointValue8340_valid endpointPass8339_10
theorem atomReplay8339 : Numerics.SpanFeatureBounds (atomOwner ⟨8339,by decide⟩) (atomSpan ⟨8339,by decide⟩) (atomLeft ⟨8339,by decide⟩) (atomRight ⟨8339,by decide⟩) := by
  have hs : atomSpan ⟨8339,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8339,by decide⟩ = (⟨59130829,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8339,by decide⟩ = (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8339_0_0j0
  · exact n8339_0_0j1
  · exact n8339_0_0j2
  · exact n8339_0_0j3
  · exact n8339_0_0j4
  · exact n8339_0_0j5
  · exact n8339_0_0j6
  · exact n8339_0_0j7
  · exact n8339_0_0j8
  · exact n8339_0_0j9
  · exact n8339_0_0j10
private theorem n8340_0_0j0 : SpanFeatureComponent (atomOwner ⟨8340,by decide⟩) 133 (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) (⟨140165841,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8340_0_0v (by simp) n8340_0_0t0
private theorem n8340_0_0j1 : SpanFeatureComponent (atomOwner ⟨8340,by decide⟩) 133 (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) (⟨140165841,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8340_0_0v (by simp) n8340_0_0t1
private theorem n8340_0_0j2 : SpanFeatureComponent (atomOwner ⟨8340,by decide⟩) 133 (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) (⟨140165841,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8340_0_0v (by simp) n8340_0_0t2
private theorem n8340_0_0j3 : SpanFeatureComponent (atomOwner ⟨8340,by decide⟩) 133 (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) (⟨140165841,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8340_0_0v (by simp) n8340_0_0t3
private theorem n8340_0_0j5 : SpanFeatureComponent (atomOwner ⟨8340,by decide⟩) 133 (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) (⟨140165841,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8340_0_0v (by simp) n8340_0_0t5
private theorem n8340_0_0j6 : SpanFeatureComponent (atomOwner ⟨8340,by decide⟩) 133 (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) (⟨140165841,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8340_0_0v (fun _ => activeSpan133) n8340_0_0t6
private theorem n8340_0_0j7 : SpanFeatureComponent (atomOwner ⟨8340,by decide⟩) 133 (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) (⟨140165841,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8340_0_0v (by simp) n8340_0_0t7
private theorem n8340_0_0j8 : SpanFeatureComponent (atomOwner ⟨8340,by decide⟩) 133 (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) (⟨140165841,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8340_0_0v (by simp) n8340_0_0t8
private theorem n8340_0_0j9 : SpanFeatureComponent (atomOwner ⟨8340,by decide⟩) 133 (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) (⟨140165841,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8340_0_0v (by simp) n8340_0_0t9
private theorem n8340_0_0j4 : SpanFeatureComponent (atomOwner ⟨8340,by decide⟩) 133 (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) (⟨140165841,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8340_valid endpointValue8341_valid endpointPass8340_4
private theorem n8340_0_0j10 : SpanFeatureComponent (atomOwner ⟨8340,by decide⟩) 133 (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) (⟨140165841,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8340_valid endpointValue8341_valid endpointPass8340_10
theorem atomReplay8340 : Numerics.SpanFeatureBounds (atomOwner ⟨8340,by decide⟩) (atomSpan ⟨8340,by decide⟩) (atomLeft ⟨8340,by decide⟩) (atomRight ⟨8340,by decide⟩) := by
  have hs : atomSpan ⟨8340,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8340,by decide⟩ = (⟨30275403319,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8340,by decide⟩ = (⟨140165841,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8340_0_0j0
  · exact n8340_0_0j1
  · exact n8340_0_0j2
  · exact n8340_0_0j3
  · exact n8340_0_0j4
  · exact n8340_0_0j5
  · exact n8340_0_0j6
  · exact n8340_0_0j7
  · exact n8340_0_0j8
  · exact n8340_0_0j9
  · exact n8340_0_0j10
private theorem n8341_0_0j0 : SpanFeatureComponent (atomOwner ⟨8341,by decide⟩) 133 (⟨140165841,209715200,by decide,by decide⟩ : ℚ) (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8341_0_0v (by simp) n8341_0_0t0
private theorem n8341_0_0j1 : SpanFeatureComponent (atomOwner ⟨8341,by decide⟩) 133 (⟨140165841,209715200,by decide,by decide⟩ : ℚ) (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8341_0_0v (by simp) n8341_0_0t1
private theorem n8341_0_0j2 : SpanFeatureComponent (atomOwner ⟨8341,by decide⟩) 133 (⟨140165841,209715200,by decide,by decide⟩ : ℚ) (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8341_0_0v (by simp) n8341_0_0t2
private theorem n8341_0_0j3 : SpanFeatureComponent (atomOwner ⟨8341,by decide⟩) 133 (⟨140165841,209715200,by decide,by decide⟩ : ℚ) (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8341_0_0v (by simp) n8341_0_0t3
private theorem n8341_0_0j5 : SpanFeatureComponent (atomOwner ⟨8341,by decide⟩) 133 (⟨140165841,209715200,by decide,by decide⟩ : ℚ) (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8341_0_0v (by simp) n8341_0_0t5
private theorem n8341_0_0j6 : SpanFeatureComponent (atomOwner ⟨8341,by decide⟩) 133 (⟨140165841,209715200,by decide,by decide⟩ : ℚ) (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8341_0_0v (fun _ => activeSpan133) n8341_0_0t6
private theorem n8341_0_0j7 : SpanFeatureComponent (atomOwner ⟨8341,by decide⟩) 133 (⟨140165841,209715200,by decide,by decide⟩ : ℚ) (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8341_0_0v (by simp) n8341_0_0t7
private theorem n8341_0_0j8 : SpanFeatureComponent (atomOwner ⟨8341,by decide⟩) 133 (⟨140165841,209715200,by decide,by decide⟩ : ℚ) (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8341_0_0v (by simp) n8341_0_0t8
private theorem n8341_0_0j9 : SpanFeatureComponent (atomOwner ⟨8341,by decide⟩) 133 (⟨140165841,209715200,by decide,by decide⟩ : ℚ) (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8341_0_0v (by simp) n8341_0_0t9
private theorem n8341_0_0j4 : SpanFeatureComponent (atomOwner ⟨8341,by decide⟩) 133 (⟨140165841,209715200,by decide,by decide⟩ : ℚ) (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8341_valid endpointValue8342_valid endpointPass8341_4
private theorem n8341_0_0j10 : SpanFeatureComponent (atomOwner ⟨8341,by decide⟩) 133 (⟨140165841,209715200,by decide,by decide⟩ : ℚ) (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8341_valid endpointValue8342_valid endpointPass8341_10
theorem atomReplay8341 : Numerics.SpanFeatureBounds (atomOwner ⟨8341,by decide⟩) (atomSpan ⟨8341,by decide⟩) (atomLeft ⟨8341,by decide⟩) (atomRight ⟨8341,by decide⟩) := by
  have hs : atomSpan ⟨8341,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8341,by decide⟩ = (⟨140165841,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8341,by decide⟩ = (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8341_0_0j0
  · exact n8341_0_0j1
  · exact n8341_0_0j2
  · exact n8341_0_0j3
  · exact n8341_0_0j4
  · exact n8341_0_0j5
  · exact n8341_0_0j6
  · exact n8341_0_0j7
  · exact n8341_0_0j8
  · exact n8341_0_0j9
  · exact n8341_0_0j10
private theorem n8342_0_0j0 : SpanFeatureComponent (atomOwner ⟨8342,by decide⟩) 133 (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) (⟨473072761,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8342_0_0v (by simp) n8342_0_0t0
private theorem n8342_0_0j1 : SpanFeatureComponent (atomOwner ⟨8342,by decide⟩) 133 (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) (⟨473072761,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8342_0_0v (by simp) n8342_0_0t1
private theorem n8342_0_0j2 : SpanFeatureComponent (atomOwner ⟨8342,by decide⟩) 133 (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) (⟨473072761,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8342_0_0v (by simp) n8342_0_0t2
private theorem n8342_0_0j3 : SpanFeatureComponent (atomOwner ⟨8342,by decide⟩) 133 (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) (⟨473072761,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8342_0_0v (by simp) n8342_0_0t3
private theorem n8342_0_0j5 : SpanFeatureComponent (atomOwner ⟨8342,by decide⟩) 133 (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) (⟨473072761,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8342_0_0v (by simp) n8342_0_0t5
private theorem n8342_0_0j6 : SpanFeatureComponent (atomOwner ⟨8342,by decide⟩) 133 (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) (⟨473072761,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8342_0_0v (fun _ => activeSpan133) n8342_0_0t6
private theorem n8342_0_0j7 : SpanFeatureComponent (atomOwner ⟨8342,by decide⟩) 133 (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) (⟨473072761,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8342_0_0v (by simp) n8342_0_0t7
private theorem n8342_0_0j8 : SpanFeatureComponent (atomOwner ⟨8342,by decide⟩) 133 (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) (⟨473072761,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8342_0_0v (by simp) n8342_0_0t8
private theorem n8342_0_0j9 : SpanFeatureComponent (atomOwner ⟨8342,by decide⟩) 133 (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) (⟨473072761,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8342_0_0v (by simp) n8342_0_0t9
private theorem n8342_0_0j4 : SpanFeatureComponent (atomOwner ⟨8342,by decide⟩) 133 (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) (⟨473072761,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8342_valid endpointValue8343_valid endpointPass8342_4
private theorem n8342_0_0j10 : SpanFeatureComponent (atomOwner ⟨8342,by decide⟩) 133 (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) (⟨473072761,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8342_valid endpointValue8343_valid endpointPass8342_10
theorem atomReplay8342 : Numerics.SpanFeatureBounds (atomOwner ⟨8342,by decide⟩) (atomSpan ⟨8342,by decide⟩) (atomLeft ⟨8342,by decide⟩) (atomRight ⟨8342,by decide⟩) := by
  have hs : atomSpan ⟨8342,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8342,by decide⟩ = (⟨30276239453,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8342,by decide⟩ = (⟨473072761,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8342_0_0j0
  · exact n8342_0_0j1
  · exact n8342_0_0j2
  · exact n8342_0_0j3
  · exact n8342_0_0j4
  · exact n8342_0_0j5
  · exact n8342_0_0j6
  · exact n8342_0_0j7
  · exact n8342_0_0j8
  · exact n8342_0_0j9
  · exact n8342_0_0j10
private theorem n8343_0_0j0 : SpanFeatureComponent (atomOwner ⟨8343,by decide⟩) 133 (⟨473072761,707788800,by decide,by decide⟩ : ℚ) (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8343_0_0v (by simp) n8343_0_0t0
private theorem n8343_0_0j1 : SpanFeatureComponent (atomOwner ⟨8343,by decide⟩) 133 (⟨473072761,707788800,by decide,by decide⟩ : ℚ) (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8343_0_0v (by simp) n8343_0_0t1
private theorem n8343_0_0j2 : SpanFeatureComponent (atomOwner ⟨8343,by decide⟩) 133 (⟨473072761,707788800,by decide,by decide⟩ : ℚ) (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8343_0_0v (by simp) n8343_0_0t2
private theorem n8343_0_0j3 : SpanFeatureComponent (atomOwner ⟨8343,by decide⟩) 133 (⟨473072761,707788800,by decide,by decide⟩ : ℚ) (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8343_0_0v (by simp) n8343_0_0t3
private theorem n8343_0_0j5 : SpanFeatureComponent (atomOwner ⟨8343,by decide⟩) 133 (⟨473072761,707788800,by decide,by decide⟩ : ℚ) (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8343_0_0v (by simp) n8343_0_0t5
private theorem n8343_0_0j6 : SpanFeatureComponent (atomOwner ⟨8343,by decide⟩) 133 (⟨473072761,707788800,by decide,by decide⟩ : ℚ) (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8343_0_0v (fun _ => activeSpan133) n8343_0_0t6
private theorem n8343_0_0j7 : SpanFeatureComponent (atomOwner ⟨8343,by decide⟩) 133 (⟨473072761,707788800,by decide,by decide⟩ : ℚ) (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8343_0_0v (by simp) n8343_0_0t7
private theorem n8343_0_0j8 : SpanFeatureComponent (atomOwner ⟨8343,by decide⟩) 133 (⟨473072761,707788800,by decide,by decide⟩ : ℚ) (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8343_0_0v (by simp) n8343_0_0t8
private theorem n8343_0_0j9 : SpanFeatureComponent (atomOwner ⟨8343,by decide⟩) 133 (⟨473072761,707788800,by decide,by decide⟩ : ℚ) (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8343_0_0v (by simp) n8343_0_0t9
private theorem n8343_0_0j4 : SpanFeatureComponent (atomOwner ⟨8343,by decide⟩) 133 (⟨473072761,707788800,by decide,by decide⟩ : ℚ) (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8343_valid endpointValue8344_valid endpointPass8343_4
private theorem n8343_0_0j10 : SpanFeatureComponent (atomOwner ⟨8343,by decide⟩) 133 (⟨473072761,707788800,by decide,by decide⟩ : ℚ) (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8343_valid endpointValue8344_valid endpointPass8343_10
theorem atomReplay8343 : Numerics.SpanFeatureBounds (atomOwner ⟨8343,by decide⟩) (atomSpan ⟨8343,by decide⟩) (atomLeft ⟨8343,by decide⟩) (atomRight ⟨8343,by decide⟩) := by
  have hs : atomSpan ⟨8343,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8343,by decide⟩ = (⟨473072761,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8343,by decide⟩ = (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8343_0_0j0
  · exact n8343_0_0j1
  · exact n8343_0_0j2
  · exact n8343_0_0j3
  · exact n8343_0_0j4
  · exact n8343_0_0j5
  · exact n8343_0_0j6
  · exact n8343_0_0j7
  · exact n8343_0_0j8
  · exact n8343_0_0j9
  · exact n8343_0_0j10
private theorem n8344_0_0j0 : SpanFeatureComponent (atomOwner ⟨8344,by decide⟩) 133 (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8344_0_0v (by simp) n8344_0_0t0
private theorem n8344_0_0j1 : SpanFeatureComponent (atomOwner ⟨8344,by decide⟩) 133 (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8344_0_0v (by simp) n8344_0_0t1
private theorem n8344_0_0j2 : SpanFeatureComponent (atomOwner ⟨8344,by decide⟩) 133 (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8344_0_0v (by simp) n8344_0_0t2
private theorem n8344_0_0j3 : SpanFeatureComponent (atomOwner ⟨8344,by decide⟩) 133 (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8344_0_0v (by simp) n8344_0_0t3
private theorem n8344_0_0j5 : SpanFeatureComponent (atomOwner ⟨8344,by decide⟩) 133 (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8344_0_0v (by simp) n8344_0_0t5
private theorem n8344_0_0j6 : SpanFeatureComponent (atomOwner ⟨8344,by decide⟩) 133 (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8344_0_0v (fun _ => activeSpan133) n8344_0_0t6
private theorem n8344_0_0j7 : SpanFeatureComponent (atomOwner ⟨8344,by decide⟩) 133 (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8344_0_0v (by simp) n8344_0_0t7
private theorem n8344_0_0j8 : SpanFeatureComponent (atomOwner ⟨8344,by decide⟩) 133 (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8344_0_0v (by simp) n8344_0_0t8
private theorem n8344_0_0j9 : SpanFeatureComponent (atomOwner ⟨8344,by decide⟩) 133 (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8344_0_0v (by simp) n8344_0_0t9
private theorem n8344_0_0j4 : SpanFeatureComponent (atomOwner ⟨8344,by decide⟩) 133 (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8344_valid endpointValue8345_valid endpointPass8344_4
private theorem n8344_0_0j10 : SpanFeatureComponent (atomOwner ⟨8344,by decide⟩) 133 (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8344_valid endpointValue8345_valid endpointPass8344_10
theorem atomReplay8344 : Numerics.SpanFeatureBounds (atomOwner ⟨8344,by decide⟩) (atomSpan ⟨8344,by decide⟩) (atomLeft ⟨8344,by decide⟩) (atomRight ⟨8344,by decide⟩) := by
  have hs : atomSpan ⟨8344,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8344,by decide⟩ = (⟨1121373089,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8344,by decide⟩ = (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8344_0_0j0
  · exact n8344_0_0j1
  · exact n8344_0_0j2
  · exact n8344_0_0j3
  · exact n8344_0_0j4
  · exact n8344_0_0j5
  · exact n8344_0_0j6
  · exact n8344_0_0j7
  · exact n8344_0_0j8
  · exact n8344_0_0j9
  · exact n8344_0_0j10
private theorem n8345_0_0j0 : SpanFeatureComponent (atomOwner ⟨8345,by decide⟩) 133 (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8345_0_0v (by simp) n8345_0_0t0
private theorem n8345_0_0j1 : SpanFeatureComponent (atomOwner ⟨8345,by decide⟩) 133 (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8345_0_0v (by simp) n8345_0_0t1
private theorem n8345_0_0j2 : SpanFeatureComponent (atomOwner ⟨8345,by decide⟩) 133 (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8345_0_0v (by simp) n8345_0_0t2
private theorem n8345_0_0j3 : SpanFeatureComponent (atomOwner ⟨8345,by decide⟩) 133 (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8345_0_0v (by simp) n8345_0_0t3
private theorem n8345_0_0j5 : SpanFeatureComponent (atomOwner ⟨8345,by decide⟩) 133 (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8345_0_0v (by simp) n8345_0_0t5
private theorem n8345_0_0j6 : SpanFeatureComponent (atomOwner ⟨8345,by decide⟩) 133 (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8345_0_0v (fun _ => activeSpan133) n8345_0_0t6
private theorem n8345_0_0j7 : SpanFeatureComponent (atomOwner ⟨8345,by decide⟩) 133 (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8345_0_0v (by simp) n8345_0_0t7
private theorem n8345_0_0j8 : SpanFeatureComponent (atomOwner ⟨8345,by decide⟩) 133 (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8345_0_0v (by simp) n8345_0_0t8
private theorem n8345_0_0j9 : SpanFeatureComponent (atomOwner ⟨8345,by decide⟩) 133 (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8345_0_0v (by simp) n8345_0_0t9
private theorem n8345_0_0j4 : SpanFeatureComponent (atomOwner ⟨8345,by decide⟩) 133 (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8345_valid endpointValue8346_valid endpointPass8345_4
private theorem n8345_0_0j10 : SpanFeatureComponent (atomOwner ⟨8345,by decide⟩) 133 (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8345_valid endpointValue8346_valid endpointPass8345_10
theorem atomReplay8345 : Numerics.SpanFeatureBounds (atomOwner ⟨8345,by decide⟩) (atomSpan ⟨8345,by decide⟩) (atomLeft ⟨8345,by decide⟩) (atomRight ⟨8345,by decide⟩) := by
  have hs : atomSpan ⟨8345,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8345,by decide⟩ = (⟨3784686193,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8345,by decide⟩ = (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8345_0_0j0
  · exact n8345_0_0j1
  · exact n8345_0_0j2
  · exact n8345_0_0j3
  · exact n8345_0_0j4
  · exact n8345_0_0j5
  · exact n8345_0_0j6
  · exact n8345_0_0j7
  · exact n8345_0_0j8
  · exact n8345_0_0j9
  · exact n8345_0_0j10
private theorem n8346_0_0j0 : SpanFeatureComponent (atomOwner ⟨8346,by decide⟩) 133 (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) (⟨34223,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8346_0_0v (by simp) n8346_0_0t0
private theorem n8346_0_0j1 : SpanFeatureComponent (atomOwner ⟨8346,by decide⟩) 133 (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) (⟨34223,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8346_0_0v (by simp) n8346_0_0t1
private theorem n8346_0_0j2 : SpanFeatureComponent (atomOwner ⟨8346,by decide⟩) 133 (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) (⟨34223,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8346_0_0v (by simp) n8346_0_0t2
private theorem n8346_0_0j3 : SpanFeatureComponent (atomOwner ⟨8346,by decide⟩) 133 (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) (⟨34223,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8346_0_0v (by simp) n8346_0_0t3
private theorem n8346_0_0j5 : SpanFeatureComponent (atomOwner ⟨8346,by decide⟩) 133 (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) (⟨34223,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8346_0_0v (by simp) n8346_0_0t5
private theorem n8346_0_0j6 : SpanFeatureComponent (atomOwner ⟨8346,by decide⟩) 133 (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) (⟨34223,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8346_0_0v (fun _ => activeSpan133) n8346_0_0t6
private theorem n8346_0_0j7 : SpanFeatureComponent (atomOwner ⟨8346,by decide⟩) 133 (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) (⟨34223,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8346_0_0v (by simp) n8346_0_0t7
private theorem n8346_0_0j8 : SpanFeatureComponent (atomOwner ⟨8346,by decide⟩) 133 (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) (⟨34223,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8346_0_0v (by simp) n8346_0_0t8
private theorem n8346_0_0j9 : SpanFeatureComponent (atomOwner ⟨8346,by decide⟩) 133 (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) (⟨34223,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8346_0_0v (by simp) n8346_0_0t9
private theorem n8346_0_0j4 : SpanFeatureComponent (atomOwner ⟨8346,by decide⟩) 133 (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) (⟨34223,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8346_valid endpointValue8347_valid endpointPass8346_4
private theorem n8346_0_0j10 : SpanFeatureComponent (atomOwner ⟨8346,by decide⟩) 133 (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) (⟨34223,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8346_valid endpointValue8347_valid endpointPass8346_10
theorem atomReplay8346 : Numerics.SpanFeatureBounds (atomOwner ⟨8346,by decide⟩) (atomSpan ⟨8346,by decide⟩) (atomLeft ⟨8346,by decide⟩) (atomRight ⟨8346,by decide⟩) := by
  have hs : atomSpan ⟨8346,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8346,by decide⟩ = (⟨30277905121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8346,by decide⟩ = (⟨34223,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8346_0_0j0
  · exact n8346_0_0j1
  · exact n8346_0_0j2
  · exact n8346_0_0j3
  · exact n8346_0_0j4
  · exact n8346_0_0j5
  · exact n8346_0_0j6
  · exact n8346_0_0j7
  · exact n8346_0_0j8
  · exact n8346_0_0j9
  · exact n8346_0_0j10
private theorem n8347_0_0j0 : SpanFeatureComponent (atomOwner ⟨8347,by decide⟩) 133 (⟨34223,51200,by decide,by decide⟩ : ℚ) (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8347_0_0v (by simp) n8347_0_0t0
private theorem n8347_0_0j1 : SpanFeatureComponent (atomOwner ⟨8347,by decide⟩) 133 (⟨34223,51200,by decide,by decide⟩ : ℚ) (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8347_0_0v (by simp) n8347_0_0t1
private theorem n8347_0_0j2 : SpanFeatureComponent (atomOwner ⟨8347,by decide⟩) 133 (⟨34223,51200,by decide,by decide⟩ : ℚ) (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8347_0_0v (by simp) n8347_0_0t2
private theorem n8347_0_0j3 : SpanFeatureComponent (atomOwner ⟨8347,by decide⟩) 133 (⟨34223,51200,by decide,by decide⟩ : ℚ) (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8347_0_0v (by simp) n8347_0_0t3
private theorem n8347_0_0j5 : SpanFeatureComponent (atomOwner ⟨8347,by decide⟩) 133 (⟨34223,51200,by decide,by decide⟩ : ℚ) (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8347_0_0v (by simp) n8347_0_0t5
private theorem n8347_0_0j6 : SpanFeatureComponent (atomOwner ⟨8347,by decide⟩) 133 (⟨34223,51200,by decide,by decide⟩ : ℚ) (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8347_0_0v (fun _ => activeSpan133) n8347_0_0t6
private theorem n8347_0_0j7 : SpanFeatureComponent (atomOwner ⟨8347,by decide⟩) 133 (⟨34223,51200,by decide,by decide⟩ : ℚ) (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8347_0_0v (by simp) n8347_0_0t7
private theorem n8347_0_0j8 : SpanFeatureComponent (atomOwner ⟨8347,by decide⟩) 133 (⟨34223,51200,by decide,by decide⟩ : ℚ) (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8347_0_0v (by simp) n8347_0_0t8
private theorem n8347_0_0j9 : SpanFeatureComponent (atomOwner ⟨8347,by decide⟩) 133 (⟨34223,51200,by decide,by decide⟩ : ℚ) (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8347_0_0v (by simp) n8347_0_0t9
private theorem n8347_0_0j4 : SpanFeatureComponent (atomOwner ⟨8347,by decide⟩) 133 (⟨34223,51200,by decide,by decide⟩ : ℚ) (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8347_valid endpointValue8348_valid endpointPass8347_4
private theorem n8347_0_0j10 : SpanFeatureComponent (atomOwner ⟨8347,by decide⟩) 133 (⟨34223,51200,by decide,by decide⟩ : ℚ) (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8347_valid endpointValue8348_valid endpointPass8347_10
theorem atomReplay8347 : Numerics.SpanFeatureBounds (atomOwner ⟨8347,by decide⟩) (atomSpan ⟨8347,by decide⟩) (atomLeft ⟨8347,by decide⟩) (atomRight ⟨8347,by decide⟩) := by
  have hs : atomSpan ⟨8347,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8347,by decide⟩ = (⟨34223,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8347,by decide⟩ = (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8347_0_0j0
  · exact n8347_0_0j1
  · exact n8347_0_0j2
  · exact n8347_0_0j3
  · exact n8347_0_0j4
  · exact n8347_0_0j5
  · exact n8347_0_0j6
  · exact n8347_0_0j7
  · exact n8347_0_0j8
  · exact n8347_0_0j9
  · exact n8347_0_0j10
private theorem n8348_0_0j0 : SpanFeatureComponent (atomOwner ⟨8348,by decide⟩) 133 (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8348_0_0v (by simp) n8348_0_0t0
private theorem n8348_0_0j1 : SpanFeatureComponent (atomOwner ⟨8348,by decide⟩) 133 (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8348_0_0v (by simp) n8348_0_0t1
private theorem n8348_0_0j2 : SpanFeatureComponent (atomOwner ⟨8348,by decide⟩) 133 (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8348_0_0v (by simp) n8348_0_0t2
private theorem n8348_0_0j3 : SpanFeatureComponent (atomOwner ⟨8348,by decide⟩) 133 (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8348_0_0v (by simp) n8348_0_0t3
private theorem n8348_0_0j5 : SpanFeatureComponent (atomOwner ⟨8348,by decide⟩) 133 (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8348_0_0v (by simp) n8348_0_0t5
private theorem n8348_0_0j6 : SpanFeatureComponent (atomOwner ⟨8348,by decide⟩) 133 (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8348_0_0v (fun _ => activeSpan133) n8348_0_0t6
private theorem n8348_0_0j7 : SpanFeatureComponent (atomOwner ⟨8348,by decide⟩) 133 (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8348_0_0v (by simp) n8348_0_0t7
private theorem n8348_0_0j8 : SpanFeatureComponent (atomOwner ⟨8348,by decide⟩) 133 (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8348_0_0v (by simp) n8348_0_0t8
private theorem n8348_0_0j9 : SpanFeatureComponent (atomOwner ⟨8348,by decide⟩) 133 (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8348_0_0v (by simp) n8348_0_0t9
private theorem n8348_0_0j4 : SpanFeatureComponent (atomOwner ⟨8348,by decide⟩) 133 (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8348_valid endpointValue8349_valid endpointPass8348_4
private theorem n8348_0_0j10 : SpanFeatureComponent (atomOwner ⟨8348,by decide⟩) 133 (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8348_valid endpointValue8349_valid endpointPass8348_10
theorem atomReplay8348 : Numerics.SpanFeatureBounds (atomOwner ⟨8348,by decide⟩) (atomSpan ⟨8348,by decide⟩) (atomLeft ⟨8348,by decide⟩) (atomRight ⟨8348,by decide⟩) := by
  have hs : atomSpan ⟨8348,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8348,by decide⟩ = (⟨30278734559,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8348,by decide⟩ = (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8348_0_0j0
  · exact n8348_0_0j1
  · exact n8348_0_0j2
  · exact n8348_0_0j3
  · exact n8348_0_0j4
  · exact n8348_0_0j5
  · exact n8348_0_0j6
  · exact n8348_0_0j7
  · exact n8348_0_0j8
  · exact n8348_0_0j9
  · exact n8348_0_0j10
private theorem n8349_0_0j0 : SpanFeatureComponent (atomOwner ⟨8349,by decide⟩) 133 (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8349_0_0v (by simp) n8349_0_0t0
private theorem n8349_0_0j1 : SpanFeatureComponent (atomOwner ⟨8349,by decide⟩) 133 (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8349_0_0v (by simp) n8349_0_0t1
private theorem n8349_0_0j2 : SpanFeatureComponent (atomOwner ⟨8349,by decide⟩) 133 (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8349_0_0v (by simp) n8349_0_0t2
private theorem n8349_0_0j3 : SpanFeatureComponent (atomOwner ⟨8349,by decide⟩) 133 (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8349_0_0v (by simp) n8349_0_0t3
private theorem n8349_0_0j5 : SpanFeatureComponent (atomOwner ⟨8349,by decide⟩) 133 (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8349_0_0v (by simp) n8349_0_0t5
private theorem n8349_0_0j6 : SpanFeatureComponent (atomOwner ⟨8349,by decide⟩) 133 (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8349_0_0v (fun _ => activeSpan133) n8349_0_0t6
private theorem n8349_0_0j7 : SpanFeatureComponent (atomOwner ⟨8349,by decide⟩) 133 (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8349_0_0v (by simp) n8349_0_0t7
private theorem n8349_0_0j8 : SpanFeatureComponent (atomOwner ⟨8349,by decide⟩) 133 (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8349_0_0v (by simp) n8349_0_0t8
private theorem n8349_0_0j9 : SpanFeatureComponent (atomOwner ⟨8349,by decide⟩) 133 (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8349_0_0v (by simp) n8349_0_0t9
private theorem n8349_0_0j4 : SpanFeatureComponent (atomOwner ⟨8349,by decide⟩) 133 (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8349_valid endpointValue8350_valid endpointPass8349_4
private theorem n8349_0_0j10 : SpanFeatureComponent (atomOwner ⟨8349,by decide⟩) 133 (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8349_valid endpointValue8350_valid endpointPass8349_10
theorem atomReplay8349 : Numerics.SpanFeatureBounds (atomOwner ⟨8349,by decide⟩) (atomSpan ⟨8349,by decide⟩) (atomLeft ⟨8349,by decide⟩) (atomRight ⟨8349,by decide⟩) := by
  have hs : atomSpan ⟨8349,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8349,by decide⟩ = (⟨3784893551,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8349,by decide⟩ = (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8349_0_0j0
  · exact n8349_0_0j1
  · exact n8349_0_0j2
  · exact n8349_0_0j3
  · exact n8349_0_0j4
  · exact n8349_0_0j5
  · exact n8349_0_0j6
  · exact n8349_0_0j7
  · exact n8349_0_0j8
  · exact n8349_0_0j9
  · exact n8349_0_0j10
private theorem n8350_0_0j0 : SpanFeatureComponent (atomOwner ⟨8350,by decide⟩) 133 (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) (⟨473124599,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8350_0_0v (by simp) n8350_0_0t0
private theorem n8350_0_0j1 : SpanFeatureComponent (atomOwner ⟨8350,by decide⟩) 133 (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) (⟨473124599,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8350_0_0v (by simp) n8350_0_0t1
private theorem n8350_0_0j2 : SpanFeatureComponent (atomOwner ⟨8350,by decide⟩) 133 (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) (⟨473124599,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8350_0_0v (by simp) n8350_0_0t2
private theorem n8350_0_0j3 : SpanFeatureComponent (atomOwner ⟨8350,by decide⟩) 133 (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) (⟨473124599,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8350_0_0v (by simp) n8350_0_0t3
private theorem n8350_0_0j5 : SpanFeatureComponent (atomOwner ⟨8350,by decide⟩) 133 (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) (⟨473124599,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8350_0_0v (by simp) n8350_0_0t5
private theorem n8350_0_0j6 : SpanFeatureComponent (atomOwner ⟨8350,by decide⟩) 133 (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) (⟨473124599,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8350_0_0v (fun _ => activeSpan133) n8350_0_0t6
private theorem n8350_0_0j7 : SpanFeatureComponent (atomOwner ⟨8350,by decide⟩) 133 (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) (⟨473124599,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8350_0_0v (by simp) n8350_0_0t7
private theorem n8350_0_0j8 : SpanFeatureComponent (atomOwner ⟨8350,by decide⟩) 133 (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) (⟨473124599,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8350_0_0v (by simp) n8350_0_0t8
private theorem n8350_0_0j9 : SpanFeatureComponent (atomOwner ⟨8350,by decide⟩) 133 (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) (⟨473124599,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8350_0_0v (by simp) n8350_0_0t9
private theorem n8350_0_0j4 : SpanFeatureComponent (atomOwner ⟨8350,by decide⟩) 133 (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) (⟨473124599,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8350_valid endpointValue8351_valid endpointPass8350_4
private theorem n8350_0_0j10 : SpanFeatureComponent (atomOwner ⟨8350,by decide⟩) 133 (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) (⟨473124599,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8350_valid endpointValue8351_valid endpointPass8350_10
theorem atomReplay8350 : Numerics.SpanFeatureBounds (atomOwner ⟨8350,by decide⟩) (atomSpan ⟨8350,by decide⟩) (atomLeft ⟨8350,by decide⟩) (atomRight ⟨8350,by decide⟩) := by
  have hs : atomSpan ⟨8350,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8350,by decide⟩ = (⟨1121465247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8350,by decide⟩ = (⟨473124599,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8350_0_0j0
  · exact n8350_0_0j1
  · exact n8350_0_0j2
  · exact n8350_0_0j3
  · exact n8350_0_0j4
  · exact n8350_0_0j5
  · exact n8350_0_0j6
  · exact n8350_0_0j7
  · exact n8350_0_0j8
  · exact n8350_0_0j9
  · exact n8350_0_0j10
private theorem n8351_0_0j0 : SpanFeatureComponent (atomOwner ⟨8351,by decide⟩) 133 (⟨473124599,707788800,by decide,by decide⟩ : ℚ) (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8351_0_0v (by simp) n8351_0_0t0
private theorem n8351_0_0j1 : SpanFeatureComponent (atomOwner ⟨8351,by decide⟩) 133 (⟨473124599,707788800,by decide,by decide⟩ : ℚ) (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8351_0_0v (by simp) n8351_0_0t1
private theorem n8351_0_0j2 : SpanFeatureComponent (atomOwner ⟨8351,by decide⟩) 133 (⟨473124599,707788800,by decide,by decide⟩ : ℚ) (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8351_0_0v (by simp) n8351_0_0t2
private theorem n8351_0_0j3 : SpanFeatureComponent (atomOwner ⟨8351,by decide⟩) 133 (⟨473124599,707788800,by decide,by decide⟩ : ℚ) (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8351_0_0v (by simp) n8351_0_0t3
private theorem n8351_0_0j5 : SpanFeatureComponent (atomOwner ⟨8351,by decide⟩) 133 (⟨473124599,707788800,by decide,by decide⟩ : ℚ) (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8351_0_0v (by simp) n8351_0_0t5
private theorem n8351_0_0j6 : SpanFeatureComponent (atomOwner ⟨8351,by decide⟩) 133 (⟨473124599,707788800,by decide,by decide⟩ : ℚ) (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8351_0_0v (fun _ => activeSpan133) n8351_0_0t6
private theorem n8351_0_0j7 : SpanFeatureComponent (atomOwner ⟨8351,by decide⟩) 133 (⟨473124599,707788800,by decide,by decide⟩ : ℚ) (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8351_0_0v (by simp) n8351_0_0t7
private theorem n8351_0_0j8 : SpanFeatureComponent (atomOwner ⟨8351,by decide⟩) 133 (⟨473124599,707788800,by decide,by decide⟩ : ℚ) (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8351_0_0v (by simp) n8351_0_0t8
private theorem n8351_0_0j9 : SpanFeatureComponent (atomOwner ⟨8351,by decide⟩) 133 (⟨473124599,707788800,by decide,by decide⟩ : ℚ) (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8351_0_0v (by simp) n8351_0_0t9
private theorem n8351_0_0j4 : SpanFeatureComponent (atomOwner ⟨8351,by decide⟩) 133 (⟨473124599,707788800,by decide,by decide⟩ : ℚ) (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8351_valid endpointValue8352_valid endpointPass8351_4
private theorem n8351_0_0j10 : SpanFeatureComponent (atomOwner ⟨8351,by decide⟩) 133 (⟨473124599,707788800,by decide,by decide⟩ : ℚ) (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8351_valid endpointValue8352_valid endpointPass8351_10
theorem atomReplay8351 : Numerics.SpanFeatureBounds (atomOwner ⟨8351,by decide⟩) (atomSpan ⟨8351,by decide⟩) (atomLeft ⟨8351,by decide⟩) (atomRight ⟨8351,by decide⟩) := by
  have hs : atomSpan ⟨8351,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8351,by decide⟩ = (⟨473124599,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8351,by decide⟩ = (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8351_0_0j0
  · exact n8351_0_0j1
  · exact n8351_0_0j2
  · exact n8351_0_0j3
  · exact n8351_0_0j4
  · exact n8351_0_0j5
  · exact n8351_0_0j6
  · exact n8351_0_0j7
  · exact n8351_0_0j8
  · exact n8351_0_0j9
  · exact n8351_0_0j10

theorem replayPart260 : CoversIndices AtomReplayed 8320 8352 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8320 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8320
  · intro h
    exact atomReplay8321
  · intro h
    exact atomReplay8322
  · intro h
    exact atomReplay8323
  · intro h
    exact atomReplay8324
  · intro h
    exact atomReplay8325
  · intro h
    exact atomReplay8326
  · intro h
    exact atomReplay8327
  · intro h
    exact atomReplay8328
  · intro h
    exact atomReplay8329
  · intro h
    exact atomReplay8330
  · intro h
    exact atomReplay8331
  · intro h
    exact atomReplay8332
  · intro h
    exact atomReplay8333
  · intro h
    exact atomReplay8334
  · intro h
    exact atomReplay8335
  · intro h
    exact atomReplay8336
  · intro h
    exact atomReplay8337
  · intro h
    exact atomReplay8338
  · intro h
    exact atomReplay8339
  · intro h
    exact atomReplay8340
  · intro h
    exact atomReplay8341
  · intro h
    exact atomReplay8342
  · intro h
    exact atomReplay8343
  · intro h
    exact atomReplay8344
  · intro h
    exact atomReplay8345
  · intro h
    exact atomReplay8346
  · intro h
    exact atomReplay8347
  · intro h
    exact atomReplay8348
  · intro h
    exact atomReplay8349
  · intro h
    exact atomReplay8350
  · intro h
    exact atomReplay8351
end Frankl.CertificateFeature
