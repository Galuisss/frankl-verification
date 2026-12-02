import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part266
import Frankl.CertificateFeatureReplay.Part264
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8512_0_0j0 : SpanFeatureComponent (atomOwner ⟨8512,by decide⟩) 133 (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8512_0_0v (by simp) n8512_0_0t0
private theorem n8512_0_0j1 : SpanFeatureComponent (atomOwner ⟨8512,by decide⟩) 133 (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8512_0_0v (by simp) n8512_0_0t1
private theorem n8512_0_0j2 : SpanFeatureComponent (atomOwner ⟨8512,by decide⟩) 133 (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8512_0_0v (by simp) n8512_0_0t2
private theorem n8512_0_0j3 : SpanFeatureComponent (atomOwner ⟨8512,by decide⟩) 133 (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8512_0_0v (by simp) n8512_0_0t3
private theorem n8512_0_0j5 : SpanFeatureComponent (atomOwner ⟨8512,by decide⟩) 133 (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8512_0_0v (by simp) n8512_0_0t5
private theorem n8512_0_0j6 : SpanFeatureComponent (atomOwner ⟨8512,by decide⟩) 133 (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8512_0_0v (fun _ => activeSpan133) n8512_0_0t6
private theorem n8512_0_0j7 : SpanFeatureComponent (atomOwner ⟨8512,by decide⟩) 133 (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8512_0_0v (by simp) n8512_0_0t7
private theorem n8512_0_0j8 : SpanFeatureComponent (atomOwner ⟨8512,by decide⟩) 133 (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8512_0_0v (by simp) n8512_0_0t8
private theorem n8512_0_0j9 : SpanFeatureComponent (atomOwner ⟨8512,by decide⟩) 133 (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8512_0_0v (by simp) n8512_0_0t9
private theorem n8512_0_0j4 : SpanFeatureComponent (atomOwner ⟨8512,by decide⟩) 133 (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8512_valid endpointValue8513_valid endpointPass8512_4
private theorem n8512_0_0j10 : SpanFeatureComponent (atomOwner ⟨8512,by decide⟩) 133 (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8512_valid endpointValue8513_valid endpointPass8512_10
theorem atomReplay8512 : Numerics.SpanFeatureBounds (atomOwner ⟨8512,by decide⟩) (atomSpan ⟨8512,by decide⟩) (atomLeft ⟨8512,by decide⟩) (atomRight ⟨8512,by decide⟩) := by
  have hs : atomSpan ⟨8512,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8512,by decide⟩ = (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8512,by decide⟩ = (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8512_0_0j0
  · exact n8512_0_0j1
  · exact n8512_0_0j2
  · exact n8512_0_0j3
  · exact n8512_0_0j4
  · exact n8512_0_0j5
  · exact n8512_0_0j6
  · exact n8512_0_0j7
  · exact n8512_0_0j8
  · exact n8512_0_0j9
  · exact n8512_0_0j10
private theorem n8513_0_0j0 : SpanFeatureComponent (atomOwner ⟨8513,by decide⟩) 133 (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8513_0_0v (by simp) n8513_0_0t0
private theorem n8513_0_0j1 : SpanFeatureComponent (atomOwner ⟨8513,by decide⟩) 133 (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8513_0_0v (by simp) n8513_0_0t1
private theorem n8513_0_0j2 : SpanFeatureComponent (atomOwner ⟨8513,by decide⟩) 133 (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8513_0_0v (by simp) n8513_0_0t2
private theorem n8513_0_0j3 : SpanFeatureComponent (atomOwner ⟨8513,by decide⟩) 133 (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8513_0_0v (by simp) n8513_0_0t3
private theorem n8513_0_0j5 : SpanFeatureComponent (atomOwner ⟨8513,by decide⟩) 133 (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8513_0_0v (by simp) n8513_0_0t5
private theorem n8513_0_0j6 : SpanFeatureComponent (atomOwner ⟨8513,by decide⟩) 133 (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8513_0_0v (fun _ => activeSpan133) n8513_0_0t6
private theorem n8513_0_0j7 : SpanFeatureComponent (atomOwner ⟨8513,by decide⟩) 133 (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8513_0_0v (by simp) n8513_0_0t7
private theorem n8513_0_0j8 : SpanFeatureComponent (atomOwner ⟨8513,by decide⟩) 133 (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8513_0_0v (by simp) n8513_0_0t8
private theorem n8513_0_0j9 : SpanFeatureComponent (atomOwner ⟨8513,by decide⟩) 133 (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8513_0_0v (by simp) n8513_0_0t9
private theorem n8513_0_0j4 : SpanFeatureComponent (atomOwner ⟨8513,by decide⟩) 133 (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8513_valid endpointValue8514_valid endpointPass8513_4
private theorem n8513_0_0j10 : SpanFeatureComponent (atomOwner ⟨8513,by decide⟩) 133 (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8513_valid endpointValue8514_valid endpointPass8513_10
theorem atomReplay8513 : Numerics.SpanFeatureBounds (atomOwner ⟨8513,by decide⟩) (atomSpan ⟨8513,by decide⟩) (atomLeft ⟨8513,by decide⟩) (atomRight ⟨8513,by decide⟩) := by
  have hs : atomSpan ⟨8513,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8513,by decide⟩ = (⟨3791831653,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8513,by decide⟩ = (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8513_0_0j0
  · exact n8513_0_0j1
  · exact n8513_0_0j2
  · exact n8513_0_0j3
  · exact n8513_0_0j4
  · exact n8513_0_0j5
  · exact n8513_0_0j6
  · exact n8513_0_0j7
  · exact n8513_0_0j8
  · exact n8513_0_0j9
  · exact n8513_0_0j10
private theorem n8514_0_0j0 : SpanFeatureComponent (atomOwner ⟨8514,by decide⟩) 133 (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) (⟨2194381,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8514_0_0v (by simp) n8514_0_0t0
private theorem n8514_0_0j1 : SpanFeatureComponent (atomOwner ⟨8514,by decide⟩) 133 (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) (⟨2194381,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8514_0_0v (by simp) n8514_0_0t1
private theorem n8514_0_0j2 : SpanFeatureComponent (atomOwner ⟨8514,by decide⟩) 133 (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) (⟨2194381,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8514_0_0v (by simp) n8514_0_0t2
private theorem n8514_0_0j3 : SpanFeatureComponent (atomOwner ⟨8514,by decide⟩) 133 (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) (⟨2194381,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8514_0_0v (by simp) n8514_0_0t3
private theorem n8514_0_0j5 : SpanFeatureComponent (atomOwner ⟨8514,by decide⟩) 133 (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) (⟨2194381,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8514_0_0v (by simp) n8514_0_0t5
private theorem n8514_0_0j6 : SpanFeatureComponent (atomOwner ⟨8514,by decide⟩) 133 (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) (⟨2194381,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8514_0_0v (fun _ => activeSpan133) n8514_0_0t6
private theorem n8514_0_0j7 : SpanFeatureComponent (atomOwner ⟨8514,by decide⟩) 133 (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) (⟨2194381,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8514_0_0v (by simp) n8514_0_0t7
private theorem n8514_0_0j8 : SpanFeatureComponent (atomOwner ⟨8514,by decide⟩) 133 (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) (⟨2194381,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8514_0_0v (by simp) n8514_0_0t8
private theorem n8514_0_0j9 : SpanFeatureComponent (atomOwner ⟨8514,by decide⟩) 133 (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) (⟨2194381,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8514_0_0v (by simp) n8514_0_0t9
private theorem n8514_0_0j4 : SpanFeatureComponent (atomOwner ⟨8514,by decide⟩) 133 (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) (⟨2194381,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8514_valid endpointValue8515_valid endpointPass8514_4
private theorem n8514_0_0j10 : SpanFeatureComponent (atomOwner ⟨8514,by decide⟩) 133 (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) (⟨2194381,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8514_valid endpointValue8515_valid endpointPass8514_10
theorem atomReplay8514 : Numerics.SpanFeatureBounds (atomOwner ⟨8514,by decide⟩) (atomSpan ⟨8514,by decide⟩) (atomLeft ⟨8514,by decide⟩) (atomRight ⟨8514,by decide⟩) := by
  have hs : atomSpan ⟨8514,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8514,by decide⟩ = (⟨30334888873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8514,by decide⟩ = (⟨2194381,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8514_0_0j0
  · exact n8514_0_0j1
  · exact n8514_0_0j2
  · exact n8514_0_0j3
  · exact n8514_0_0j4
  · exact n8514_0_0j5
  · exact n8514_0_0j6
  · exact n8514_0_0j7
  · exact n8514_0_0j8
  · exact n8514_0_0j9
  · exact n8514_0_0j10
private theorem n8515_0_0j0 : SpanFeatureComponent (atomOwner ⟨8515,by decide⟩) 133 (⟨2194381,3276800,by decide,by decide⟩ : ℚ) (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8515_0_0v (by simp) n8515_0_0t0
private theorem n8515_0_0j1 : SpanFeatureComponent (atomOwner ⟨8515,by decide⟩) 133 (⟨2194381,3276800,by decide,by decide⟩ : ℚ) (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8515_0_0v (by simp) n8515_0_0t1
private theorem n8515_0_0j2 : SpanFeatureComponent (atomOwner ⟨8515,by decide⟩) 133 (⟨2194381,3276800,by decide,by decide⟩ : ℚ) (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8515_0_0v (by simp) n8515_0_0t2
private theorem n8515_0_0j3 : SpanFeatureComponent (atomOwner ⟨8515,by decide⟩) 133 (⟨2194381,3276800,by decide,by decide⟩ : ℚ) (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8515_0_0v (by simp) n8515_0_0t3
private theorem n8515_0_0j5 : SpanFeatureComponent (atomOwner ⟨8515,by decide⟩) 133 (⟨2194381,3276800,by decide,by decide⟩ : ℚ) (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8515_0_0v (by simp) n8515_0_0t5
private theorem n8515_0_0j6 : SpanFeatureComponent (atomOwner ⟨8515,by decide⟩) 133 (⟨2194381,3276800,by decide,by decide⟩ : ℚ) (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8515_0_0v (fun _ => activeSpan133) n8515_0_0t6
private theorem n8515_0_0j7 : SpanFeatureComponent (atomOwner ⟨8515,by decide⟩) 133 (⟨2194381,3276800,by decide,by decide⟩ : ℚ) (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8515_0_0v (by simp) n8515_0_0t7
private theorem n8515_0_0j8 : SpanFeatureComponent (atomOwner ⟨8515,by decide⟩) 133 (⟨2194381,3276800,by decide,by decide⟩ : ℚ) (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8515_0_0v (by simp) n8515_0_0t8
private theorem n8515_0_0j9 : SpanFeatureComponent (atomOwner ⟨8515,by decide⟩) 133 (⟨2194381,3276800,by decide,by decide⟩ : ℚ) (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8515_0_0v (by simp) n8515_0_0t9
private theorem n8515_0_0j4 : SpanFeatureComponent (atomOwner ⟨8515,by decide⟩) 133 (⟨2194381,3276800,by decide,by decide⟩ : ℚ) (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8515_valid endpointValue8516_valid endpointPass8515_4
private theorem n8515_0_0j10 : SpanFeatureComponent (atomOwner ⟨8515,by decide⟩) 133 (⟨2194381,3276800,by decide,by decide⟩ : ℚ) (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8515_valid endpointValue8516_valid endpointPass8515_10
theorem atomReplay8515 : Numerics.SpanFeatureBounds (atomOwner ⟨8515,by decide⟩) (atomSpan ⟨8515,by decide⟩) (atomLeft ⟨8515,by decide⟩) (atomRight ⟨8515,by decide⟩) := by
  have hs : atomSpan ⟨8515,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8515,by decide⟩ = (⟨2194381,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8515,by decide⟩ = (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8515_0_0j0
  · exact n8515_0_0j1
  · exact n8515_0_0j2
  · exact n8515_0_0j3
  · exact n8515_0_0j4
  · exact n8515_0_0j5
  · exact n8515_0_0j6
  · exact n8515_0_0j7
  · exact n8515_0_0j8
  · exact n8515_0_0j9
  · exact n8515_0_0j10
private theorem n8516_0_0j0 : SpanFeatureComponent (atomOwner ⟨8516,by decide⟩) 133 (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8516_0_0v (by simp) n8516_0_0t0
private theorem n8516_0_0j1 : SpanFeatureComponent (atomOwner ⟨8516,by decide⟩) 133 (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8516_0_0v (by simp) n8516_0_0t1
private theorem n8516_0_0j2 : SpanFeatureComponent (atomOwner ⟨8516,by decide⟩) 133 (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8516_0_0v (by simp) n8516_0_0t2
private theorem n8516_0_0j3 : SpanFeatureComponent (atomOwner ⟨8516,by decide⟩) 133 (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8516_0_0v (by simp) n8516_0_0t3
private theorem n8516_0_0j5 : SpanFeatureComponent (atomOwner ⟨8516,by decide⟩) 133 (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8516_0_0v (by simp) n8516_0_0t5
private theorem n8516_0_0j6 : SpanFeatureComponent (atomOwner ⟨8516,by decide⟩) 133 (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8516_0_0v (fun _ => activeSpan133) n8516_0_0t6
private theorem n8516_0_0j7 : SpanFeatureComponent (atomOwner ⟨8516,by decide⟩) 133 (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8516_0_0v (by simp) n8516_0_0t7
private theorem n8516_0_0j8 : SpanFeatureComponent (atomOwner ⟨8516,by decide⟩) 133 (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8516_0_0v (by simp) n8516_0_0t8
private theorem n8516_0_0j9 : SpanFeatureComponent (atomOwner ⟨8516,by decide⟩) 133 (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8516_0_0v (by simp) n8516_0_0t9
private theorem n8516_0_0j4 : SpanFeatureComponent (atomOwner ⟨8516,by decide⟩) 133 (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8516_valid endpointValue8517_valid endpointPass8516_4
private theorem n8516_0_0j10 : SpanFeatureComponent (atomOwner ⟨8516,by decide⟩) 133 (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8516_valid endpointValue8517_valid endpointPass8516_10
theorem atomReplay8516 : Numerics.SpanFeatureBounds (atomOwner ⟨8516,by decide⟩) (atomSpan ⟨8516,by decide⟩) (atomLeft ⟨8516,by decide⟩) (atomRight ⟨8516,by decide⟩) := by
  have hs : atomSpan ⟨8516,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8516,by decide⟩ = (⟨30335355431,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8516,by decide⟩ = (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8516_0_0j0
  · exact n8516_0_0j1
  · exact n8516_0_0j2
  · exact n8516_0_0j3
  · exact n8516_0_0j4
  · exact n8516_0_0j5
  · exact n8516_0_0j6
  · exact n8516_0_0j7
  · exact n8516_0_0j8
  · exact n8516_0_0j9
  · exact n8516_0_0j10
private theorem n8517_0_0j0 : SpanFeatureComponent (atomOwner ⟨8517,by decide⟩) 133 (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8517_0_0v (by simp) n8517_0_0t0
private theorem n8517_0_0j1 : SpanFeatureComponent (atomOwner ⟨8517,by decide⟩) 133 (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8517_0_0v (by simp) n8517_0_0t1
private theorem n8517_0_0j2 : SpanFeatureComponent (atomOwner ⟨8517,by decide⟩) 133 (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8517_0_0v (by simp) n8517_0_0t2
private theorem n8517_0_0j3 : SpanFeatureComponent (atomOwner ⟨8517,by decide⟩) 133 (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8517_0_0v (by simp) n8517_0_0t3
private theorem n8517_0_0j5 : SpanFeatureComponent (atomOwner ⟨8517,by decide⟩) 133 (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8517_0_0v (by simp) n8517_0_0t5
private theorem n8517_0_0j6 : SpanFeatureComponent (atomOwner ⟨8517,by decide⟩) 133 (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8517_0_0v (fun _ => activeSpan133) n8517_0_0t6
private theorem n8517_0_0j7 : SpanFeatureComponent (atomOwner ⟨8517,by decide⟩) 133 (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8517_0_0v (by simp) n8517_0_0t7
private theorem n8517_0_0j8 : SpanFeatureComponent (atomOwner ⟨8517,by decide⟩) 133 (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8517_0_0v (by simp) n8517_0_0t8
private theorem n8517_0_0j9 : SpanFeatureComponent (atomOwner ⟨8517,by decide⟩) 133 (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8517_0_0v (by simp) n8517_0_0t9
private theorem n8517_0_0j4 : SpanFeatureComponent (atomOwner ⟨8517,by decide⟩) 133 (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8517_valid endpointValue8518_valid endpointPass8517_4
private theorem n8517_0_0j10 : SpanFeatureComponent (atomOwner ⟨8517,by decide⟩) 133 (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8517_valid endpointValue8518_valid endpointPass8517_10
theorem atomReplay8517 : Numerics.SpanFeatureBounds (atomOwner ⟨8517,by decide⟩) (atomSpan ⟨8517,by decide⟩) (atomLeft ⟨8517,by decide⟩) (atomRight ⟨8517,by decide⟩) := by
  have hs : atomSpan ⟨8517,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8517,by decide⟩ = (⟨3791948291,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8517,by decide⟩ = (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8517_0_0j0
  · exact n8517_0_0j1
  · exact n8517_0_0j2
  · exact n8517_0_0j3
  · exact n8517_0_0j4
  · exact n8517_0_0j5
  · exact n8517_0_0j6
  · exact n8517_0_0j7
  · exact n8517_0_0j8
  · exact n8517_0_0j9
  · exact n8517_0_0j10
private theorem n8518_0_0j0 : SpanFeatureComponent (atomOwner ⟨8518,by decide⟩) 133 (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) (⟨474000677,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8518_0_0v (by simp) n8518_0_0t0
private theorem n8518_0_0j1 : SpanFeatureComponent (atomOwner ⟨8518,by decide⟩) 133 (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) (⟨474000677,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8518_0_0v (by simp) n8518_0_0t1
private theorem n8518_0_0j2 : SpanFeatureComponent (atomOwner ⟨8518,by decide⟩) 133 (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) (⟨474000677,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8518_0_0v (by simp) n8518_0_0t2
private theorem n8518_0_0j3 : SpanFeatureComponent (atomOwner ⟨8518,by decide⟩) 133 (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) (⟨474000677,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8518_0_0v (by simp) n8518_0_0t3
private theorem n8518_0_0j5 : SpanFeatureComponent (atomOwner ⟨8518,by decide⟩) 133 (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) (⟨474000677,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8518_0_0v (by simp) n8518_0_0t5
private theorem n8518_0_0j6 : SpanFeatureComponent (atomOwner ⟨8518,by decide⟩) 133 (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) (⟨474000677,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8518_0_0v (fun _ => activeSpan133) n8518_0_0t6
private theorem n8518_0_0j7 : SpanFeatureComponent (atomOwner ⟨8518,by decide⟩) 133 (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) (⟨474000677,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8518_0_0v (by simp) n8518_0_0t7
private theorem n8518_0_0j8 : SpanFeatureComponent (atomOwner ⟨8518,by decide⟩) 133 (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) (⟨474000677,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8518_0_0v (by simp) n8518_0_0t8
private theorem n8518_0_0j9 : SpanFeatureComponent (atomOwner ⟨8518,by decide⟩) 133 (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) (⟨474000677,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8518_0_0v (by simp) n8518_0_0t9
private theorem n8518_0_0j4 : SpanFeatureComponent (atomOwner ⟨8518,by decide⟩) 133 (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) (⟨474000677,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8518_valid endpointValue8519_valid endpointPass8518_4
private theorem n8518_0_0j10 : SpanFeatureComponent (atomOwner ⟨8518,by decide⟩) 133 (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) (⟨474000677,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8518_valid endpointValue8519_valid endpointPass8518_10
theorem atomReplay8518 : Numerics.SpanFeatureBounds (atomOwner ⟨8518,by decide⟩) (atomSpan ⟨8518,by decide⟩) (atomLeft ⟨8518,by decide⟩) (atomRight ⟨8518,by decide⟩) := by
  have hs : atomSpan ⟨8518,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8518,by decide⟩ = (⟨1123548727,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8518,by decide⟩ = (⟨474000677,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8518_0_0j0
  · exact n8518_0_0j1
  · exact n8518_0_0j2
  · exact n8518_0_0j3
  · exact n8518_0_0j4
  · exact n8518_0_0j5
  · exact n8518_0_0j6
  · exact n8518_0_0j7
  · exact n8518_0_0j8
  · exact n8518_0_0j9
  · exact n8518_0_0j10
private theorem n8519_0_0j0 : SpanFeatureComponent (atomOwner ⟨8519,by decide⟩) 133 (⟨474000677,707788800,by decide,by decide⟩ : ℚ) (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8519_0_0v (by simp) n8519_0_0t0
private theorem n8519_0_0j1 : SpanFeatureComponent (atomOwner ⟨8519,by decide⟩) 133 (⟨474000677,707788800,by decide,by decide⟩ : ℚ) (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8519_0_0v (by simp) n8519_0_0t1
private theorem n8519_0_0j2 : SpanFeatureComponent (atomOwner ⟨8519,by decide⟩) 133 (⟨474000677,707788800,by decide,by decide⟩ : ℚ) (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8519_0_0v (by simp) n8519_0_0t2
private theorem n8519_0_0j3 : SpanFeatureComponent (atomOwner ⟨8519,by decide⟩) 133 (⟨474000677,707788800,by decide,by decide⟩ : ℚ) (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8519_0_0v (by simp) n8519_0_0t3
private theorem n8519_0_0j5 : SpanFeatureComponent (atomOwner ⟨8519,by decide⟩) 133 (⟨474000677,707788800,by decide,by decide⟩ : ℚ) (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8519_0_0v (by simp) n8519_0_0t5
private theorem n8519_0_0j6 : SpanFeatureComponent (atomOwner ⟨8519,by decide⟩) 133 (⟨474000677,707788800,by decide,by decide⟩ : ℚ) (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8519_0_0v (fun _ => activeSpan133) n8519_0_0t6
private theorem n8519_0_0j7 : SpanFeatureComponent (atomOwner ⟨8519,by decide⟩) 133 (⟨474000677,707788800,by decide,by decide⟩ : ℚ) (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8519_0_0v (by simp) n8519_0_0t7
private theorem n8519_0_0j8 : SpanFeatureComponent (atomOwner ⟨8519,by decide⟩) 133 (⟨474000677,707788800,by decide,by decide⟩ : ℚ) (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8519_0_0v (by simp) n8519_0_0t8
private theorem n8519_0_0j9 : SpanFeatureComponent (atomOwner ⟨8519,by decide⟩) 133 (⟨474000677,707788800,by decide,by decide⟩ : ℚ) (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8519_0_0v (by simp) n8519_0_0t9
private theorem n8519_0_0j4 : SpanFeatureComponent (atomOwner ⟨8519,by decide⟩) 133 (⟨474000677,707788800,by decide,by decide⟩ : ℚ) (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8519_valid endpointValue8520_valid endpointPass8519_4
private theorem n8519_0_0j10 : SpanFeatureComponent (atomOwner ⟨8519,by decide⟩) 133 (⟨474000677,707788800,by decide,by decide⟩ : ℚ) (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8519_valid endpointValue8520_valid endpointPass8519_10
theorem atomReplay8519 : Numerics.SpanFeatureBounds (atomOwner ⟨8519,by decide⟩) (atomSpan ⟨8519,by decide⟩) (atomLeft ⟨8519,by decide⟩) (atomRight ⟨8519,by decide⟩) := by
  have hs : atomSpan ⟨8519,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8519,by decide⟩ = (⟨474000677,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8519,by decide⟩ = (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8519_0_0j0
  · exact n8519_0_0j1
  · exact n8519_0_0j2
  · exact n8519_0_0j3
  · exact n8519_0_0j4
  · exact n8519_0_0j5
  · exact n8519_0_0j6
  · exact n8519_0_0j7
  · exact n8519_0_0j8
  · exact n8519_0_0j9
  · exact n8519_0_0j10
private theorem n8520_0_0j0 : SpanFeatureComponent (atomOwner ⟨8520,by decide⟩) 133 (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) (⟨140446731,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8520_0_0v (by simp) n8520_0_0t0
private theorem n8520_0_0j1 : SpanFeatureComponent (atomOwner ⟨8520,by decide⟩) 133 (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) (⟨140446731,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8520_0_0v (by simp) n8520_0_0t1
private theorem n8520_0_0j2 : SpanFeatureComponent (atomOwner ⟨8520,by decide⟩) 133 (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) (⟨140446731,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8520_0_0v (by simp) n8520_0_0t2
private theorem n8520_0_0j3 : SpanFeatureComponent (atomOwner ⟨8520,by decide⟩) 133 (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) (⟨140446731,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8520_0_0v (by simp) n8520_0_0t3
private theorem n8520_0_0j5 : SpanFeatureComponent (atomOwner ⟨8520,by decide⟩) 133 (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) (⟨140446731,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8520_0_0v (by simp) n8520_0_0t5
private theorem n8520_0_0j6 : SpanFeatureComponent (atomOwner ⟨8520,by decide⟩) 133 (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) (⟨140446731,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8520_0_0v (fun _ => activeSpan133) n8520_0_0t6
private theorem n8520_0_0j7 : SpanFeatureComponent (atomOwner ⟨8520,by decide⟩) 133 (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) (⟨140446731,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8520_0_0v (by simp) n8520_0_0t7
private theorem n8520_0_0j8 : SpanFeatureComponent (atomOwner ⟨8520,by decide⟩) 133 (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) (⟨140446731,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8520_0_0v (by simp) n8520_0_0t8
private theorem n8520_0_0j9 : SpanFeatureComponent (atomOwner ⟨8520,by decide⟩) 133 (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) (⟨140446731,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8520_0_0v (by simp) n8520_0_0t9
private theorem n8520_0_0j4 : SpanFeatureComponent (atomOwner ⟨8520,by decide⟩) 133 (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) (⟨140446731,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8520_valid endpointValue8521_valid endpointPass8520_4
private theorem n8520_0_0j10 : SpanFeatureComponent (atomOwner ⟨8520,by decide⟩) 133 (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) (⟨140446731,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8520_valid endpointValue8521_valid endpointPass8520_10
theorem atomReplay8520 : Numerics.SpanFeatureBounds (atomOwner ⟨8520,by decide⟩) (atomSpan ⟨8520,by decide⟩) (atomLeft ⟨8520,by decide⟩) (atomRight ⟨8520,by decide⟩) := by
  have hs : atomSpan ⟨8520,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8520,by decide⟩ = (⟨30336269419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8520,by decide⟩ = (⟨140446731,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8520_0_0j0
  · exact n8520_0_0j1
  · exact n8520_0_0j2
  · exact n8520_0_0j3
  · exact n8520_0_0j4
  · exact n8520_0_0j5
  · exact n8520_0_0j6
  · exact n8520_0_0j7
  · exact n8520_0_0j8
  · exact n8520_0_0j9
  · exact n8520_0_0j10
private theorem n8521_0_0j0 : SpanFeatureComponent (atomOwner ⟨8521,by decide⟩) 133 (⟨140446731,209715200,by decide,by decide⟩ : ℚ) (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8521_0_0v (by simp) n8521_0_0t0
private theorem n8521_0_0j1 : SpanFeatureComponent (atomOwner ⟨8521,by decide⟩) 133 (⟨140446731,209715200,by decide,by decide⟩ : ℚ) (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8521_0_0v (by simp) n8521_0_0t1
private theorem n8521_0_0j2 : SpanFeatureComponent (atomOwner ⟨8521,by decide⟩) 133 (⟨140446731,209715200,by decide,by decide⟩ : ℚ) (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8521_0_0v (by simp) n8521_0_0t2
private theorem n8521_0_0j3 : SpanFeatureComponent (atomOwner ⟨8521,by decide⟩) 133 (⟨140446731,209715200,by decide,by decide⟩ : ℚ) (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8521_0_0v (by simp) n8521_0_0t3
private theorem n8521_0_0j5 : SpanFeatureComponent (atomOwner ⟨8521,by decide⟩) 133 (⟨140446731,209715200,by decide,by decide⟩ : ℚ) (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8521_0_0v (by simp) n8521_0_0t5
private theorem n8521_0_0j6 : SpanFeatureComponent (atomOwner ⟨8521,by decide⟩) 133 (⟨140446731,209715200,by decide,by decide⟩ : ℚ) (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8521_0_0v (fun _ => activeSpan133) n8521_0_0t6
private theorem n8521_0_0j7 : SpanFeatureComponent (atomOwner ⟨8521,by decide⟩) 133 (⟨140446731,209715200,by decide,by decide⟩ : ℚ) (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8521_0_0v (by simp) n8521_0_0t7
private theorem n8521_0_0j8 : SpanFeatureComponent (atomOwner ⟨8521,by decide⟩) 133 (⟨140446731,209715200,by decide,by decide⟩ : ℚ) (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8521_0_0v (by simp) n8521_0_0t8
private theorem n8521_0_0j9 : SpanFeatureComponent (atomOwner ⟨8521,by decide⟩) 133 (⟨140446731,209715200,by decide,by decide⟩ : ℚ) (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8521_0_0v (by simp) n8521_0_0t9
private theorem n8521_0_0j4 : SpanFeatureComponent (atomOwner ⟨8521,by decide⟩) 133 (⟨140446731,209715200,by decide,by decide⟩ : ℚ) (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8521_valid endpointValue8522_valid endpointPass8521_4
private theorem n8521_0_0j10 : SpanFeatureComponent (atomOwner ⟨8521,by decide⟩) 133 (⟨140446731,209715200,by decide,by decide⟩ : ℚ) (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8521_valid endpointValue8522_valid endpointPass8521_10
theorem atomReplay8521 : Numerics.SpanFeatureBounds (atomOwner ⟨8521,by decide⟩) (atomSpan ⟨8521,by decide⟩) (atomLeft ⟨8521,by decide⟩) (atomRight ⟨8521,by decide⟩) := by
  have hs : atomSpan ⟨8521,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8521,by decide⟩ = (⟨140446731,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8521,by decide⟩ = (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8521_0_0j0
  · exact n8521_0_0j1
  · exact n8521_0_0j2
  · exact n8521_0_0j3
  · exact n8521_0_0j4
  · exact n8521_0_0j5
  · exact n8521_0_0j6
  · exact n8521_0_0j7
  · exact n8521_0_0j8
  · exact n8521_0_0j9
  · exact n8521_0_0j10
private theorem n8522_0_0j0 : SpanFeatureComponent (atomOwner ⟨8522,by decide⟩) 133 (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) (⟨7406479,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8522_0_0v (by simp) n8522_0_0t0
private theorem n8522_0_0j1 : SpanFeatureComponent (atomOwner ⟨8522,by decide⟩) 133 (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) (⟨7406479,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8522_0_0v (by simp) n8522_0_0t1
private theorem n8522_0_0j2 : SpanFeatureComponent (atomOwner ⟨8522,by decide⟩) 133 (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) (⟨7406479,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8522_0_0v (by simp) n8522_0_0t2
private theorem n8522_0_0j3 : SpanFeatureComponent (atomOwner ⟨8522,by decide⟩) 133 (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) (⟨7406479,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8522_0_0v (by simp) n8522_0_0t3
private theorem n8522_0_0j5 : SpanFeatureComponent (atomOwner ⟨8522,by decide⟩) 133 (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) (⟨7406479,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8522_0_0v (by simp) n8522_0_0t5
private theorem n8522_0_0j6 : SpanFeatureComponent (atomOwner ⟨8522,by decide⟩) 133 (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) (⟨7406479,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8522_0_0v (fun _ => activeSpan133) n8522_0_0t6
private theorem n8522_0_0j7 : SpanFeatureComponent (atomOwner ⟨8522,by decide⟩) 133 (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) (⟨7406479,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8522_0_0v (by simp) n8522_0_0t7
private theorem n8522_0_0j8 : SpanFeatureComponent (atomOwner ⟨8522,by decide⟩) 133 (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) (⟨7406479,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8522_0_0v (by simp) n8522_0_0t8
private theorem n8522_0_0j9 : SpanFeatureComponent (atomOwner ⟨8522,by decide⟩) 133 (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) (⟨7406479,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8522_0_0v (by simp) n8522_0_0t9
private theorem n8522_0_0j4 : SpanFeatureComponent (atomOwner ⟨8522,by decide⟩) 133 (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) (⟨7406479,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8522_valid endpointValue8523_valid endpointPass8522_4
private theorem n8522_0_0j10 : SpanFeatureComponent (atomOwner ⟨8522,by decide⟩) 133 (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) (⟨7406479,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8522_valid endpointValue8523_valid endpointPass8522_10
theorem atomReplay8522 : Numerics.SpanFeatureBounds (atomOwner ⟨8522,by decide⟩) (atomSpan ⟨8522,by decide⟩) (atomLeft ⟨8522,by decide⟩) (atomRight ⟨8522,by decide⟩) := by
  have hs : atomSpan ⟨8522,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8522,by decide⟩ = (⟨30336716753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8522,by decide⟩ = (⟨7406479,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8522_0_0j0
  · exact n8522_0_0j1
  · exact n8522_0_0j2
  · exact n8522_0_0j3
  · exact n8522_0_0j4
  · exact n8522_0_0j5
  · exact n8522_0_0j6
  · exact n8522_0_0j7
  · exact n8522_0_0j8
  · exact n8522_0_0j9
  · exact n8522_0_0j10
private theorem n8523_0_0j0 : SpanFeatureComponent (atomOwner ⟨8523,by decide⟩) 133 (⟨7406479,11059200,by decide,by decide⟩ : ℚ) (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8523_0_0v (by simp) n8523_0_0t0
private theorem n8523_0_0j1 : SpanFeatureComponent (atomOwner ⟨8523,by decide⟩) 133 (⟨7406479,11059200,by decide,by decide⟩ : ℚ) (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8523_0_0v (by simp) n8523_0_0t1
private theorem n8523_0_0j2 : SpanFeatureComponent (atomOwner ⟨8523,by decide⟩) 133 (⟨7406479,11059200,by decide,by decide⟩ : ℚ) (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8523_0_0v (by simp) n8523_0_0t2
private theorem n8523_0_0j3 : SpanFeatureComponent (atomOwner ⟨8523,by decide⟩) 133 (⟨7406479,11059200,by decide,by decide⟩ : ℚ) (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8523_0_0v (by simp) n8523_0_0t3
private theorem n8523_0_0j5 : SpanFeatureComponent (atomOwner ⟨8523,by decide⟩) 133 (⟨7406479,11059200,by decide,by decide⟩ : ℚ) (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8523_0_0v (by simp) n8523_0_0t5
private theorem n8523_0_0j6 : SpanFeatureComponent (atomOwner ⟨8523,by decide⟩) 133 (⟨7406479,11059200,by decide,by decide⟩ : ℚ) (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8523_0_0v (fun _ => activeSpan133) n8523_0_0t6
private theorem n8523_0_0j7 : SpanFeatureComponent (atomOwner ⟨8523,by decide⟩) 133 (⟨7406479,11059200,by decide,by decide⟩ : ℚ) (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8523_0_0v (by simp) n8523_0_0t7
private theorem n8523_0_0j8 : SpanFeatureComponent (atomOwner ⟨8523,by decide⟩) 133 (⟨7406479,11059200,by decide,by decide⟩ : ℚ) (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8523_0_0v (by simp) n8523_0_0t8
private theorem n8523_0_0j9 : SpanFeatureComponent (atomOwner ⟨8523,by decide⟩) 133 (⟨7406479,11059200,by decide,by decide⟩ : ℚ) (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8523_0_0v (by simp) n8523_0_0t9
private theorem n8523_0_0j4 : SpanFeatureComponent (atomOwner ⟨8523,by decide⟩) 133 (⟨7406479,11059200,by decide,by decide⟩ : ℚ) (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8523_valid endpointValue8524_valid endpointPass8523_4
private theorem n8523_0_0j10 : SpanFeatureComponent (atomOwner ⟨8523,by decide⟩) 133 (⟨7406479,11059200,by decide,by decide⟩ : ℚ) (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8523_valid endpointValue8524_valid endpointPass8523_10
theorem atomReplay8523 : Numerics.SpanFeatureBounds (atomOwner ⟨8523,by decide⟩) (atomSpan ⟨8523,by decide⟩) (atomLeft ⟨8523,by decide⟩) (atomRight ⟨8523,by decide⟩) := by
  have hs : atomSpan ⟨8523,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8523,by decide⟩ = (⟨7406479,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8523,by decide⟩ = (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8523_0_0j0
  · exact n8523_0_0j1
  · exact n8523_0_0j2
  · exact n8523_0_0j3
  · exact n8523_0_0j4
  · exact n8523_0_0j5
  · exact n8523_0_0j6
  · exact n8523_0_0j7
  · exact n8523_0_0j8
  · exact n8523_0_0j9
  · exact n8523_0_0j10
private theorem n8524_0_0j0 : SpanFeatureComponent (atomOwner ⟨8524,by decide⟩) 133 (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8524_0_0v (by simp) n8524_0_0t0
private theorem n8524_0_0j1 : SpanFeatureComponent (atomOwner ⟨8524,by decide⟩) 133 (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8524_0_0v (by simp) n8524_0_0t1
private theorem n8524_0_0j2 : SpanFeatureComponent (atomOwner ⟨8524,by decide⟩) 133 (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8524_0_0v (by simp) n8524_0_0t2
private theorem n8524_0_0j3 : SpanFeatureComponent (atomOwner ⟨8524,by decide⟩) 133 (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8524_0_0v (by simp) n8524_0_0t3
private theorem n8524_0_0j5 : SpanFeatureComponent (atomOwner ⟨8524,by decide⟩) 133 (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8524_0_0v (by simp) n8524_0_0t5
private theorem n8524_0_0j6 : SpanFeatureComponent (atomOwner ⟨8524,by decide⟩) 133 (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8524_0_0v (fun _ => activeSpan133) n8524_0_0t6
private theorem n8524_0_0j7 : SpanFeatureComponent (atomOwner ⟨8524,by decide⟩) 133 (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8524_0_0v (by simp) n8524_0_0t7
private theorem n8524_0_0j8 : SpanFeatureComponent (atomOwner ⟨8524,by decide⟩) 133 (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8524_0_0v (by simp) n8524_0_0t8
private theorem n8524_0_0j9 : SpanFeatureComponent (atomOwner ⟨8524,by decide⟩) 133 (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8524_0_0v (by simp) n8524_0_0t9
private theorem n8524_0_0j4 : SpanFeatureComponent (atomOwner ⟨8524,by decide⟩) 133 (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8524_valid endpointValue8525_valid endpointPass8524_4
private theorem n8524_0_0j10 : SpanFeatureComponent (atomOwner ⟨8524,by decide⟩) 133 (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8524_valid endpointValue8525_valid endpointPass8524_10
theorem atomReplay8524 : Numerics.SpanFeatureBounds (atomOwner ⟨8524,by decide⟩) (atomSpan ⟨8524,by decide⟩) (atomLeft ⟨8524,by decide⟩) (atomRight ⟨8524,by decide⟩) := by
  have hs : atomSpan ⟨8524,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8524,by decide⟩ = (⟨1123598429,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8524,by decide⟩ = (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8524_0_0j0
  · exact n8524_0_0j1
  · exact n8524_0_0j2
  · exact n8524_0_0j3
  · exact n8524_0_0j4
  · exact n8524_0_0j5
  · exact n8524_0_0j6
  · exact n8524_0_0j7
  · exact n8524_0_0j8
  · exact n8524_0_0j9
  · exact n8524_0_0j10
private theorem n8525_0_0j0 : SpanFeatureComponent (atomOwner ⟨8525,by decide⟩) 133 (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8525_0_0v (by simp) n8525_0_0t0
private theorem n8525_0_0j1 : SpanFeatureComponent (atomOwner ⟨8525,by decide⟩) 133 (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8525_0_0v (by simp) n8525_0_0t1
private theorem n8525_0_0j2 : SpanFeatureComponent (atomOwner ⟨8525,by decide⟩) 133 (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8525_0_0v (by simp) n8525_0_0t2
private theorem n8525_0_0j3 : SpanFeatureComponent (atomOwner ⟨8525,by decide⟩) 133 (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8525_0_0v (by simp) n8525_0_0t3
private theorem n8525_0_0j5 : SpanFeatureComponent (atomOwner ⟨8525,by decide⟩) 133 (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8525_0_0v (by simp) n8525_0_0t5
private theorem n8525_0_0j6 : SpanFeatureComponent (atomOwner ⟨8525,by decide⟩) 133 (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8525_0_0v (fun _ => activeSpan133) n8525_0_0t6
private theorem n8525_0_0j7 : SpanFeatureComponent (atomOwner ⟨8525,by decide⟩) 133 (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8525_0_0v (by simp) n8525_0_0t7
private theorem n8525_0_0j8 : SpanFeatureComponent (atomOwner ⟨8525,by decide⟩) 133 (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8525_0_0v (by simp) n8525_0_0t8
private theorem n8525_0_0j9 : SpanFeatureComponent (atomOwner ⟨8525,by decide⟩) 133 (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8525_0_0v (by simp) n8525_0_0t9
private theorem n8525_0_0j4 : SpanFeatureComponent (atomOwner ⟨8525,by decide⟩) 133 (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8525_valid endpointValue8526_valid endpointPass8525_4
private theorem n8525_0_0j10 : SpanFeatureComponent (atomOwner ⟨8525,by decide⟩) 133 (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8525_valid endpointValue8526_valid endpointPass8525_10
theorem atomReplay8525 : Numerics.SpanFeatureBounds (atomOwner ⟨8525,by decide⟩) (atomSpan ⟨8525,by decide⟩) (atomLeft ⟨8525,by decide⟩) (atomRight ⟨8525,by decide⟩) := by
  have hs : atomSpan ⟨8525,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8525,by decide⟩ = (⟨3792171943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8525,by decide⟩ = (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8525_0_0j0
  · exact n8525_0_0j1
  · exact n8525_0_0j2
  · exact n8525_0_0j3
  · exact n8525_0_0j4
  · exact n8525_0_0j5
  · exact n8525_0_0j6
  · exact n8525_0_0j7
  · exact n8525_0_0j8
  · exact n8525_0_0j9
  · exact n8525_0_0j10
private theorem n8526_0_0j0 : SpanFeatureComponent (atomOwner ⟨8526,by decide⟩) 133 (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) (⟨17556601,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8526_0_0v (by simp) n8526_0_0t0
private theorem n8526_0_0j1 : SpanFeatureComponent (atomOwner ⟨8526,by decide⟩) 133 (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) (⟨17556601,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8526_0_0v (by simp) n8526_0_0t1
private theorem n8526_0_0j2 : SpanFeatureComponent (atomOwner ⟨8526,by decide⟩) 133 (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) (⟨17556601,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8526_0_0v (by simp) n8526_0_0t2
private theorem n8526_0_0j3 : SpanFeatureComponent (atomOwner ⟨8526,by decide⟩) 133 (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) (⟨17556601,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8526_0_0v (by simp) n8526_0_0t3
private theorem n8526_0_0j5 : SpanFeatureComponent (atomOwner ⟨8526,by decide⟩) 133 (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) (⟨17556601,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8526_0_0v (by simp) n8526_0_0t5
private theorem n8526_0_0j6 : SpanFeatureComponent (atomOwner ⟨8526,by decide⟩) 133 (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) (⟨17556601,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8526_0_0v (fun _ => activeSpan133) n8526_0_0t6
private theorem n8526_0_0j7 : SpanFeatureComponent (atomOwner ⟨8526,by decide⟩) 133 (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) (⟨17556601,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8526_0_0v (by simp) n8526_0_0t7
private theorem n8526_0_0j8 : SpanFeatureComponent (atomOwner ⟨8526,by decide⟩) 133 (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) (⟨17556601,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8526_0_0v (by simp) n8526_0_0t8
private theorem n8526_0_0j9 : SpanFeatureComponent (atomOwner ⟨8526,by decide⟩) 133 (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) (⟨17556601,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8526_0_0v (by simp) n8526_0_0t9
private theorem n8526_0_0j4 : SpanFeatureComponent (atomOwner ⟨8526,by decide⟩) 133 (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) (⟨17556601,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8526_valid endpointValue8527_valid endpointPass8526_4
private theorem n8526_0_0j10 : SpanFeatureComponent (atomOwner ⟨8526,by decide⟩) 133 (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) (⟨17556601,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8526_valid endpointValue8527_valid endpointPass8526_10
theorem atomReplay8526 : Numerics.SpanFeatureBounds (atomOwner ⟨8526,by decide⟩) (atomSpan ⟨8526,by decide⟩) (atomLeft ⟨8526,by decide⟩) (atomRight ⟨8526,by decide⟩) := by
  have hs : atomSpan ⟨8526,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8526,by decide⟩ = (⟨30337591861,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8526,by decide⟩ = (⟨17556601,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8526_0_0j0
  · exact n8526_0_0j1
  · exact n8526_0_0j2
  · exact n8526_0_0j3
  · exact n8526_0_0j4
  · exact n8526_0_0j5
  · exact n8526_0_0j6
  · exact n8526_0_0j7
  · exact n8526_0_0j8
  · exact n8526_0_0j9
  · exact n8526_0_0j10
private theorem n8527_0_0j0 : SpanFeatureComponent (atomOwner ⟨8527,by decide⟩) 133 (⟨17556601,26214400,by decide,by decide⟩ : ℚ) (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8527_0_0v (by simp) n8527_0_0t0
private theorem n8527_0_0j1 : SpanFeatureComponent (atomOwner ⟨8527,by decide⟩) 133 (⟨17556601,26214400,by decide,by decide⟩ : ℚ) (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8527_0_0v (by simp) n8527_0_0t1
private theorem n8527_0_0j2 : SpanFeatureComponent (atomOwner ⟨8527,by decide⟩) 133 (⟨17556601,26214400,by decide,by decide⟩ : ℚ) (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8527_0_0v (by simp) n8527_0_0t2
private theorem n8527_0_0j3 : SpanFeatureComponent (atomOwner ⟨8527,by decide⟩) 133 (⟨17556601,26214400,by decide,by decide⟩ : ℚ) (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8527_0_0v (by simp) n8527_0_0t3
private theorem n8527_0_0j5 : SpanFeatureComponent (atomOwner ⟨8527,by decide⟩) 133 (⟨17556601,26214400,by decide,by decide⟩ : ℚ) (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8527_0_0v (by simp) n8527_0_0t5
private theorem n8527_0_0j6 : SpanFeatureComponent (atomOwner ⟨8527,by decide⟩) 133 (⟨17556601,26214400,by decide,by decide⟩ : ℚ) (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8527_0_0v (fun _ => activeSpan133) n8527_0_0t6
private theorem n8527_0_0j7 : SpanFeatureComponent (atomOwner ⟨8527,by decide⟩) 133 (⟨17556601,26214400,by decide,by decide⟩ : ℚ) (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8527_0_0v (by simp) n8527_0_0t7
private theorem n8527_0_0j8 : SpanFeatureComponent (atomOwner ⟨8527,by decide⟩) 133 (⟨17556601,26214400,by decide,by decide⟩ : ℚ) (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8527_0_0v (by simp) n8527_0_0t8
private theorem n8527_0_0j9 : SpanFeatureComponent (atomOwner ⟨8527,by decide⟩) 133 (⟨17556601,26214400,by decide,by decide⟩ : ℚ) (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8527_0_0v (by simp) n8527_0_0t9
private theorem n8527_0_0j4 : SpanFeatureComponent (atomOwner ⟨8527,by decide⟩) 133 (⟨17556601,26214400,by decide,by decide⟩ : ℚ) (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8527_valid endpointValue8528_valid endpointPass8527_4
private theorem n8527_0_0j10 : SpanFeatureComponent (atomOwner ⟨8527,by decide⟩) 133 (⟨17556601,26214400,by decide,by decide⟩ : ℚ) (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8527_valid endpointValue8528_valid endpointPass8527_10
theorem atomReplay8527 : Numerics.SpanFeatureBounds (atomOwner ⟨8527,by decide⟩) (atomSpan ⟨8527,by decide⟩) (atomLeft ⟨8527,by decide⟩) (atomRight ⟨8527,by decide⟩) := by
  have hs : atomSpan ⟨8527,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8527,by decide⟩ = (⟨17556601,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8527,by decide⟩ = (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8527_0_0j0
  · exact n8527_0_0j1
  · exact n8527_0_0j2
  · exact n8527_0_0j3
  · exact n8527_0_0j4
  · exact n8527_0_0j5
  · exact n8527_0_0j6
  · exact n8527_0_0j7
  · exact n8527_0_0j8
  · exact n8527_0_0j9
  · exact n8527_0_0j10
private theorem n8528_0_0j0 : SpanFeatureComponent (atomOwner ⟨8528,by decide⟩) 133 (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8528_0_0v (by simp) n8528_0_0t0
private theorem n8528_0_0j1 : SpanFeatureComponent (atomOwner ⟨8528,by decide⟩) 133 (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8528_0_0v (by simp) n8528_0_0t1
private theorem n8528_0_0j2 : SpanFeatureComponent (atomOwner ⟨8528,by decide⟩) 133 (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8528_0_0v (by simp) n8528_0_0t2
private theorem n8528_0_0j3 : SpanFeatureComponent (atomOwner ⟨8528,by decide⟩) 133 (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8528_0_0v (by simp) n8528_0_0t3
private theorem n8528_0_0j5 : SpanFeatureComponent (atomOwner ⟨8528,by decide⟩) 133 (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8528_0_0v (by simp) n8528_0_0t5
private theorem n8528_0_0j6 : SpanFeatureComponent (atomOwner ⟨8528,by decide⟩) 133 (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8528_0_0v (fun _ => activeSpan133) n8528_0_0t6
private theorem n8528_0_0j7 : SpanFeatureComponent (atomOwner ⟨8528,by decide⟩) 133 (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8528_0_0v (by simp) n8528_0_0t7
private theorem n8528_0_0j8 : SpanFeatureComponent (atomOwner ⟨8528,by decide⟩) 133 (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8528_0_0v (by simp) n8528_0_0t8
private theorem n8528_0_0j9 : SpanFeatureComponent (atomOwner ⟨8528,by decide⟩) 133 (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8528_0_0v (by simp) n8528_0_0t9
private theorem n8528_0_0j4 : SpanFeatureComponent (atomOwner ⟨8528,by decide⟩) 133 (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8528_valid endpointValue8529_valid endpointPass8528_4
private theorem n8528_0_0j10 : SpanFeatureComponent (atomOwner ⟨8528,by decide⟩) 133 (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8528_valid endpointValue8529_valid endpointPass8528_10
theorem atomReplay8528 : Numerics.SpanFeatureBounds (atomOwner ⟨8528,by decide⟩) (atomSpan ⟨8528,by decide⟩) (atomLeft ⟨8528,by decide⟩) (atomRight ⟨8528,by decide⟩) := by
  have hs : atomSpan ⟨8528,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8528,by decide⟩ = (⟨30338019539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8528,by decide⟩ = (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8528_0_0j0
  · exact n8528_0_0j1
  · exact n8528_0_0j2
  · exact n8528_0_0j3
  · exact n8528_0_0j4
  · exact n8528_0_0j5
  · exact n8528_0_0j6
  · exact n8528_0_0j7
  · exact n8528_0_0j8
  · exact n8528_0_0j9
  · exact n8528_0_0j10
private theorem n8529_0_0j0 : SpanFeatureComponent (atomOwner ⟨8529,by decide⟩) 133 (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8529_0_0v (by simp) n8529_0_0t0
private theorem n8529_0_0j1 : SpanFeatureComponent (atomOwner ⟨8529,by decide⟩) 133 (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8529_0_0v (by simp) n8529_0_0t1
private theorem n8529_0_0j2 : SpanFeatureComponent (atomOwner ⟨8529,by decide⟩) 133 (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8529_0_0v (by simp) n8529_0_0t2
private theorem n8529_0_0j3 : SpanFeatureComponent (atomOwner ⟨8529,by decide⟩) 133 (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8529_0_0v (by simp) n8529_0_0t3
private theorem n8529_0_0j5 : SpanFeatureComponent (atomOwner ⟨8529,by decide⟩) 133 (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8529_0_0v (by simp) n8529_0_0t5
private theorem n8529_0_0j6 : SpanFeatureComponent (atomOwner ⟨8529,by decide⟩) 133 (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8529_0_0v (fun _ => activeSpan133) n8529_0_0t6
private theorem n8529_0_0j7 : SpanFeatureComponent (atomOwner ⟨8529,by decide⟩) 133 (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8529_0_0v (by simp) n8529_0_0t7
private theorem n8529_0_0j8 : SpanFeatureComponent (atomOwner ⟨8529,by decide⟩) 133 (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8529_0_0v (by simp) n8529_0_0t8
private theorem n8529_0_0j9 : SpanFeatureComponent (atomOwner ⟨8529,by decide⟩) 133 (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8529_0_0v (by simp) n8529_0_0t9
private theorem n8529_0_0j4 : SpanFeatureComponent (atomOwner ⟨8529,by decide⟩) 133 (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8529_valid endpointValue8530_valid endpointPass8529_4
private theorem n8529_0_0j10 : SpanFeatureComponent (atomOwner ⟨8529,by decide⟩) 133 (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8529_valid endpointValue8530_valid endpointPass8529_10
theorem atomReplay8529 : Numerics.SpanFeatureBounds (atomOwner ⟨8529,by decide⟩) (atomSpan ⟨8529,by decide⟩) (atomLeft ⟨8529,by decide⟩) (atomRight ⟨8529,by decide⟩) := by
  have hs : atomSpan ⟨8529,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8529,by decide⟩ = (⟨3792278861,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8529,by decide⟩ = (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8529_0_0j0
  · exact n8529_0_0j1
  · exact n8529_0_0j2
  · exact n8529_0_0j3
  · exact n8529_0_0j4
  · exact n8529_0_0j5
  · exact n8529_0_0j6
  · exact n8529_0_0j7
  · exact n8529_0_0j8
  · exact n8529_0_0j9
  · exact n8529_0_0j10
private theorem n8530_0_0j0 : SpanFeatureComponent (atomOwner ⟨8530,by decide⟩) 133 (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) (⟨59255173,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8530_0_0v (by simp) n8530_0_0t0
private theorem n8530_0_0j1 : SpanFeatureComponent (atomOwner ⟨8530,by decide⟩) 133 (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) (⟨59255173,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8530_0_0v (by simp) n8530_0_0t1
private theorem n8530_0_0j2 : SpanFeatureComponent (atomOwner ⟨8530,by decide⟩) 133 (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) (⟨59255173,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8530_0_0v (by simp) n8530_0_0t2
private theorem n8530_0_0j3 : SpanFeatureComponent (atomOwner ⟨8530,by decide⟩) 133 (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) (⟨59255173,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8530_0_0v (by simp) n8530_0_0t3
private theorem n8530_0_0j5 : SpanFeatureComponent (atomOwner ⟨8530,by decide⟩) 133 (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) (⟨59255173,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8530_0_0v (by simp) n8530_0_0t5
private theorem n8530_0_0j6 : SpanFeatureComponent (atomOwner ⟨8530,by decide⟩) 133 (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) (⟨59255173,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8530_0_0v (fun _ => activeSpan133) n8530_0_0t6
private theorem n8530_0_0j7 : SpanFeatureComponent (atomOwner ⟨8530,by decide⟩) 133 (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) (⟨59255173,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8530_0_0v (by simp) n8530_0_0t7
private theorem n8530_0_0j8 : SpanFeatureComponent (atomOwner ⟨8530,by decide⟩) 133 (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) (⟨59255173,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8530_0_0v (by simp) n8530_0_0t8
private theorem n8530_0_0j9 : SpanFeatureComponent (atomOwner ⟨8530,by decide⟩) 133 (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) (⟨59255173,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8530_0_0v (by simp) n8530_0_0t9
private theorem n8530_0_0j4 : SpanFeatureComponent (atomOwner ⟨8530,by decide⟩) 133 (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) (⟨59255173,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8530_valid endpointValue8531_valid endpointPass8530_4
private theorem n8530_0_0j10 : SpanFeatureComponent (atomOwner ⟨8530,by decide⟩) 133 (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) (⟨59255173,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8530_valid endpointValue8531_valid endpointPass8530_10
theorem atomReplay8530 : Numerics.SpanFeatureBounds (atomOwner ⟨8530,by decide⟩) (atomSpan ⟨8530,by decide⟩) (atomLeft ⟨8530,by decide⟩) (atomRight ⟨8530,by decide⟩) := by
  have hs : atomSpan ⟨8530,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8530,by decide⟩ = (⟨1123645947,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8530,by decide⟩ = (⟨59255173,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8530_0_0j0
  · exact n8530_0_0j1
  · exact n8530_0_0j2
  · exact n8530_0_0j3
  · exact n8530_0_0j4
  · exact n8530_0_0j5
  · exact n8530_0_0j6
  · exact n8530_0_0j7
  · exact n8530_0_0j8
  · exact n8530_0_0j9
  · exact n8530_0_0j10
private theorem n8531_0_0j0 : SpanFeatureComponent (atomOwner ⟨8531,by decide⟩) 133 (⟨59255173,88473600,by decide,by decide⟩ : ℚ) (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8531_0_0v (by simp) n8531_0_0t0
private theorem n8531_0_0j1 : SpanFeatureComponent (atomOwner ⟨8531,by decide⟩) 133 (⟨59255173,88473600,by decide,by decide⟩ : ℚ) (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8531_0_0v (by simp) n8531_0_0t1
private theorem n8531_0_0j2 : SpanFeatureComponent (atomOwner ⟨8531,by decide⟩) 133 (⟨59255173,88473600,by decide,by decide⟩ : ℚ) (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8531_0_0v (by simp) n8531_0_0t2
private theorem n8531_0_0j3 : SpanFeatureComponent (atomOwner ⟨8531,by decide⟩) 133 (⟨59255173,88473600,by decide,by decide⟩ : ℚ) (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8531_0_0v (by simp) n8531_0_0t3
private theorem n8531_0_0j5 : SpanFeatureComponent (atomOwner ⟨8531,by decide⟩) 133 (⟨59255173,88473600,by decide,by decide⟩ : ℚ) (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8531_0_0v (by simp) n8531_0_0t5
private theorem n8531_0_0j6 : SpanFeatureComponent (atomOwner ⟨8531,by decide⟩) 133 (⟨59255173,88473600,by decide,by decide⟩ : ℚ) (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8531_0_0v (fun _ => activeSpan133) n8531_0_0t6
private theorem n8531_0_0j7 : SpanFeatureComponent (atomOwner ⟨8531,by decide⟩) 133 (⟨59255173,88473600,by decide,by decide⟩ : ℚ) (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8531_0_0v (by simp) n8531_0_0t7
private theorem n8531_0_0j8 : SpanFeatureComponent (atomOwner ⟨8531,by decide⟩) 133 (⟨59255173,88473600,by decide,by decide⟩ : ℚ) (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8531_0_0v (by simp) n8531_0_0t8
private theorem n8531_0_0j9 : SpanFeatureComponent (atomOwner ⟨8531,by decide⟩) 133 (⟨59255173,88473600,by decide,by decide⟩ : ℚ) (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8531_0_0v (by simp) n8531_0_0t9
private theorem n8531_0_0j4 : SpanFeatureComponent (atomOwner ⟨8531,by decide⟩) 133 (⟨59255173,88473600,by decide,by decide⟩ : ℚ) (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8531_valid endpointValue8532_valid endpointPass8531_4
private theorem n8531_0_0j10 : SpanFeatureComponent (atomOwner ⟨8531,by decide⟩) 133 (⟨59255173,88473600,by decide,by decide⟩ : ℚ) (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8531_valid endpointValue8532_valid endpointPass8531_10
theorem atomReplay8531 : Numerics.SpanFeatureBounds (atomOwner ⟨8531,by decide⟩) (atomSpan ⟨8531,by decide⟩) (atomLeft ⟨8531,by decide⟩) (atomRight ⟨8531,by decide⟩) := by
  have hs : atomSpan ⟨8531,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8531,by decide⟩ = (⟨59255173,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8531,by decide⟩ = (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8531_0_0j0
  · exact n8531_0_0j1
  · exact n8531_0_0j2
  · exact n8531_0_0j3
  · exact n8531_0_0j4
  · exact n8531_0_0j5
  · exact n8531_0_0j6
  · exact n8531_0_0j7
  · exact n8531_0_0j8
  · exact n8531_0_0j9
  · exact n8531_0_0j10
private theorem n8532_0_0j0 : SpanFeatureComponent (atomOwner ⟨8532,by decide⟩) 133 (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) (⟨140458609,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8532_0_0v (by simp) n8532_0_0t0
private theorem n8532_0_0j1 : SpanFeatureComponent (atomOwner ⟨8532,by decide⟩) 133 (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) (⟨140458609,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8532_0_0v (by simp) n8532_0_0t1
private theorem n8532_0_0j2 : SpanFeatureComponent (atomOwner ⟨8532,by decide⟩) 133 (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) (⟨140458609,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8532_0_0v (by simp) n8532_0_0t2
private theorem n8532_0_0j3 : SpanFeatureComponent (atomOwner ⟨8532,by decide⟩) 133 (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) (⟨140458609,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8532_0_0v (by simp) n8532_0_0t3
private theorem n8532_0_0j5 : SpanFeatureComponent (atomOwner ⟨8532,by decide⟩) 133 (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) (⟨140458609,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8532_0_0v (by simp) n8532_0_0t5
private theorem n8532_0_0j6 : SpanFeatureComponent (atomOwner ⟨8532,by decide⟩) 133 (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) (⟨140458609,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8532_0_0v (fun _ => activeSpan133) n8532_0_0t6
private theorem n8532_0_0j7 : SpanFeatureComponent (atomOwner ⟨8532,by decide⟩) 133 (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) (⟨140458609,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8532_0_0v (by simp) n8532_0_0t7
private theorem n8532_0_0j8 : SpanFeatureComponent (atomOwner ⟨8532,by decide⟩) 133 (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) (⟨140458609,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8532_0_0v (by simp) n8532_0_0t8
private theorem n8532_0_0j9 : SpanFeatureComponent (atomOwner ⟨8532,by decide⟩) 133 (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) (⟨140458609,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8532_0_0v (by simp) n8532_0_0t9
private theorem n8532_0_0j4 : SpanFeatureComponent (atomOwner ⟨8532,by decide⟩) 133 (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) (⟨140458609,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8532_valid endpointValue8533_valid endpointPass8532_4
private theorem n8532_0_0j10 : SpanFeatureComponent (atomOwner ⟨8532,by decide⟩) 133 (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) (⟨140458609,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8532_valid endpointValue8533_valid endpointPass8532_10
theorem atomReplay8532 : Numerics.SpanFeatureBounds (atomOwner ⟨8532,by decide⟩) (atomSpan ⟨8532,by decide⟩) (atomLeft ⟨8532,by decide⟩) (atomRight ⟨8532,by decide⟩) := by
  have hs : atomSpan ⟨8532,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8532,by decide⟩ = (⟨30338854903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8532,by decide⟩ = (⟨140458609,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8532_0_0j0
  · exact n8532_0_0j1
  · exact n8532_0_0j2
  · exact n8532_0_0j3
  · exact n8532_0_0j4
  · exact n8532_0_0j5
  · exact n8532_0_0j6
  · exact n8532_0_0j7
  · exact n8532_0_0j8
  · exact n8532_0_0j9
  · exact n8532_0_0j10
private theorem n8533_0_0j0 : SpanFeatureComponent (atomOwner ⟨8533,by decide⟩) 133 (⟨140458609,209715200,by decide,by decide⟩ : ℚ) (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8533_0_0v (by simp) n8533_0_0t0
private theorem n8533_0_0j1 : SpanFeatureComponent (atomOwner ⟨8533,by decide⟩) 133 (⟨140458609,209715200,by decide,by decide⟩ : ℚ) (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8533_0_0v (by simp) n8533_0_0t1
private theorem n8533_0_0j2 : SpanFeatureComponent (atomOwner ⟨8533,by decide⟩) 133 (⟨140458609,209715200,by decide,by decide⟩ : ℚ) (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8533_0_0v (by simp) n8533_0_0t2
private theorem n8533_0_0j3 : SpanFeatureComponent (atomOwner ⟨8533,by decide⟩) 133 (⟨140458609,209715200,by decide,by decide⟩ : ℚ) (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8533_0_0v (by simp) n8533_0_0t3
private theorem n8533_0_0j5 : SpanFeatureComponent (atomOwner ⟨8533,by decide⟩) 133 (⟨140458609,209715200,by decide,by decide⟩ : ℚ) (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8533_0_0v (by simp) n8533_0_0t5
private theorem n8533_0_0j6 : SpanFeatureComponent (atomOwner ⟨8533,by decide⟩) 133 (⟨140458609,209715200,by decide,by decide⟩ : ℚ) (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8533_0_0v (fun _ => activeSpan133) n8533_0_0t6
private theorem n8533_0_0j7 : SpanFeatureComponent (atomOwner ⟨8533,by decide⟩) 133 (⟨140458609,209715200,by decide,by decide⟩ : ℚ) (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8533_0_0v (by simp) n8533_0_0t7
private theorem n8533_0_0j8 : SpanFeatureComponent (atomOwner ⟨8533,by decide⟩) 133 (⟨140458609,209715200,by decide,by decide⟩ : ℚ) (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8533_0_0v (by simp) n8533_0_0t8
private theorem n8533_0_0j9 : SpanFeatureComponent (atomOwner ⟨8533,by decide⟩) 133 (⟨140458609,209715200,by decide,by decide⟩ : ℚ) (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8533_0_0v (by simp) n8533_0_0t9
private theorem n8533_0_0j4 : SpanFeatureComponent (atomOwner ⟨8533,by decide⟩) 133 (⟨140458609,209715200,by decide,by decide⟩ : ℚ) (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8533_valid endpointValue8534_valid endpointPass8533_4
private theorem n8533_0_0j10 : SpanFeatureComponent (atomOwner ⟨8533,by decide⟩) 133 (⟨140458609,209715200,by decide,by decide⟩ : ℚ) (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8533_valid endpointValue8534_valid endpointPass8533_10
theorem atomReplay8533 : Numerics.SpanFeatureBounds (atomOwner ⟨8533,by decide⟩) (atomSpan ⟨8533,by decide⟩) (atomLeft ⟨8533,by decide⟩) (atomRight ⟨8533,by decide⟩) := by
  have hs : atomSpan ⟨8533,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8533,by decide⟩ = (⟨140458609,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8533,by decide⟩ = (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8533_0_0j0
  · exact n8533_0_0j1
  · exact n8533_0_0j2
  · exact n8533_0_0j3
  · exact n8533_0_0j4
  · exact n8533_0_0j5
  · exact n8533_0_0j6
  · exact n8533_0_0j7
  · exact n8533_0_0j8
  · exact n8533_0_0j9
  · exact n8533_0_0j10
private theorem n8534_0_0j0 : SpanFeatureComponent (atomOwner ⟨8534,by decide⟩) 133 (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) (⟨474054121,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8534_0_0v (by simp) n8534_0_0t0
private theorem n8534_0_0j1 : SpanFeatureComponent (atomOwner ⟨8534,by decide⟩) 133 (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) (⟨474054121,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8534_0_0v (by simp) n8534_0_0t1
private theorem n8534_0_0j2 : SpanFeatureComponent (atomOwner ⟨8534,by decide⟩) 133 (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) (⟨474054121,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8534_0_0v (by simp) n8534_0_0t2
private theorem n8534_0_0j3 : SpanFeatureComponent (atomOwner ⟨8534,by decide⟩) 133 (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) (⟨474054121,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8534_0_0v (by simp) n8534_0_0t3
private theorem n8534_0_0j5 : SpanFeatureComponent (atomOwner ⟨8534,by decide⟩) 133 (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) (⟨474054121,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8534_0_0v (by simp) n8534_0_0t5
private theorem n8534_0_0j6 : SpanFeatureComponent (atomOwner ⟨8534,by decide⟩) 133 (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) (⟨474054121,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8534_0_0v (fun _ => activeSpan133) n8534_0_0t6
private theorem n8534_0_0j7 : SpanFeatureComponent (atomOwner ⟨8534,by decide⟩) 133 (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) (⟨474054121,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8534_0_0v (by simp) n8534_0_0t7
private theorem n8534_0_0j8 : SpanFeatureComponent (atomOwner ⟨8534,by decide⟩) 133 (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) (⟨474054121,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8534_0_0v (by simp) n8534_0_0t8
private theorem n8534_0_0j9 : SpanFeatureComponent (atomOwner ⟨8534,by decide⟩) 133 (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) (⟨474054121,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8534_0_0v (by simp) n8534_0_0t9
private theorem n8534_0_0j4 : SpanFeatureComponent (atomOwner ⟨8534,by decide⟩) 133 (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) (⟨474054121,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8534_valid endpointValue8535_valid endpointPass8534_4
private theorem n8534_0_0j10 : SpanFeatureComponent (atomOwner ⟨8534,by decide⟩) 133 (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) (⟨474054121,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8534_valid endpointValue8535_valid endpointPass8534_10
theorem atomReplay8534 : Numerics.SpanFeatureBounds (atomOwner ⟨8534,by decide⟩) (atomSpan ⟨8534,by decide⟩) (atomLeft ⟨8534,by decide⟩) (atomRight ⟨8534,by decide⟩) := by
  have hs : atomSpan ⟨8534,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8534,by decide⟩ = (⟨30339262493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8534,by decide⟩ = (⟨474054121,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8534_0_0j0
  · exact n8534_0_0j1
  · exact n8534_0_0j2
  · exact n8534_0_0j3
  · exact n8534_0_0j4
  · exact n8534_0_0j5
  · exact n8534_0_0j6
  · exact n8534_0_0j7
  · exact n8534_0_0j8
  · exact n8534_0_0j9
  · exact n8534_0_0j10
private theorem n8535_0_0j0 : SpanFeatureComponent (atomOwner ⟨8535,by decide⟩) 133 (⟨474054121,707788800,by decide,by decide⟩ : ℚ) (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8535_0_0v (by simp) n8535_0_0t0
private theorem n8535_0_0j1 : SpanFeatureComponent (atomOwner ⟨8535,by decide⟩) 133 (⟨474054121,707788800,by decide,by decide⟩ : ℚ) (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8535_0_0v (by simp) n8535_0_0t1
private theorem n8535_0_0j2 : SpanFeatureComponent (atomOwner ⟨8535,by decide⟩) 133 (⟨474054121,707788800,by decide,by decide⟩ : ℚ) (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8535_0_0v (by simp) n8535_0_0t2
private theorem n8535_0_0j3 : SpanFeatureComponent (atomOwner ⟨8535,by decide⟩) 133 (⟨474054121,707788800,by decide,by decide⟩ : ℚ) (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8535_0_0v (by simp) n8535_0_0t3
private theorem n8535_0_0j5 : SpanFeatureComponent (atomOwner ⟨8535,by decide⟩) 133 (⟨474054121,707788800,by decide,by decide⟩ : ℚ) (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8535_0_0v (by simp) n8535_0_0t5
private theorem n8535_0_0j6 : SpanFeatureComponent (atomOwner ⟨8535,by decide⟩) 133 (⟨474054121,707788800,by decide,by decide⟩ : ℚ) (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8535_0_0v (fun _ => activeSpan133) n8535_0_0t6
private theorem n8535_0_0j7 : SpanFeatureComponent (atomOwner ⟨8535,by decide⟩) 133 (⟨474054121,707788800,by decide,by decide⟩ : ℚ) (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8535_0_0v (by simp) n8535_0_0t7
private theorem n8535_0_0j8 : SpanFeatureComponent (atomOwner ⟨8535,by decide⟩) 133 (⟨474054121,707788800,by decide,by decide⟩ : ℚ) (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8535_0_0v (by simp) n8535_0_0t8
private theorem n8535_0_0j9 : SpanFeatureComponent (atomOwner ⟨8535,by decide⟩) 133 (⟨474054121,707788800,by decide,by decide⟩ : ℚ) (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8535_0_0v (by simp) n8535_0_0t9
private theorem n8535_0_0j4 : SpanFeatureComponent (atomOwner ⟨8535,by decide⟩) 133 (⟨474054121,707788800,by decide,by decide⟩ : ℚ) (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8535_valid endpointValue8536_valid endpointPass8535_4
private theorem n8535_0_0j10 : SpanFeatureComponent (atomOwner ⟨8535,by decide⟩) 133 (⟨474054121,707788800,by decide,by decide⟩ : ℚ) (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8535_valid endpointValue8536_valid endpointPass8535_10
theorem atomReplay8535 : Numerics.SpanFeatureBounds (atomOwner ⟨8535,by decide⟩) (atomSpan ⟨8535,by decide⟩) (atomLeft ⟨8535,by decide⟩) (atomRight ⟨8535,by decide⟩) := by
  have hs : atomSpan ⟨8535,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8535,by decide⟩ = (⟨474054121,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8535,by decide⟩ = (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8535_0_0j0
  · exact n8535_0_0j1
  · exact n8535_0_0j2
  · exact n8535_0_0j3
  · exact n8535_0_0j4
  · exact n8535_0_0j5
  · exact n8535_0_0j6
  · exact n8535_0_0j7
  · exact n8535_0_0j8
  · exact n8535_0_0j9
  · exact n8535_0_0j10
private theorem n8536_0_0j0 : SpanFeatureComponent (atomOwner ⟨8536,by decide⟩) 133 (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8536_0_0v (by simp) n8536_0_0t0
private theorem n8536_0_0j1 : SpanFeatureComponent (atomOwner ⟨8536,by decide⟩) 133 (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8536_0_0v (by simp) n8536_0_0t1
private theorem n8536_0_0j2 : SpanFeatureComponent (atomOwner ⟨8536,by decide⟩) 133 (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8536_0_0v (by simp) n8536_0_0t2
private theorem n8536_0_0j3 : SpanFeatureComponent (atomOwner ⟨8536,by decide⟩) 133 (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8536_0_0v (by simp) n8536_0_0t3
private theorem n8536_0_0j5 : SpanFeatureComponent (atomOwner ⟨8536,by decide⟩) 133 (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8536_0_0v (by simp) n8536_0_0t5
private theorem n8536_0_0j6 : SpanFeatureComponent (atomOwner ⟨8536,by decide⟩) 133 (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8536_0_0v (fun _ => activeSpan133) n8536_0_0t6
private theorem n8536_0_0j7 : SpanFeatureComponent (atomOwner ⟨8536,by decide⟩) 133 (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8536_0_0v (by simp) n8536_0_0t7
private theorem n8536_0_0j8 : SpanFeatureComponent (atomOwner ⟨8536,by decide⟩) 133 (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8536_0_0v (by simp) n8536_0_0t8
private theorem n8536_0_0j9 : SpanFeatureComponent (atomOwner ⟨8536,by decide⟩) 133 (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8536_0_0v (by simp) n8536_0_0t9
private theorem n8536_0_0j4 : SpanFeatureComponent (atomOwner ⟨8536,by decide⟩) 133 (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8536_valid endpointValue8537_valid endpointPass8536_4
private theorem n8536_0_0j10 : SpanFeatureComponent (atomOwner ⟨8536,by decide⟩) 133 (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8536_valid endpointValue8537_valid endpointPass8536_10
theorem atomReplay8536 : Numerics.SpanFeatureBounds (atomOwner ⟨8536,by decide⟩) (atomSpan ⟨8536,by decide⟩) (atomLeft ⟨8536,by decide⟩) (atomRight ⟨8536,by decide⟩) := by
  have hs : atomSpan ⟨8536,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8536,by decide⟩ = (⟨3792482641,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8536,by decide⟩ = (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8536_0_0j0
  · exact n8536_0_0j1
  · exact n8536_0_0j2
  · exact n8536_0_0j3
  · exact n8536_0_0j4
  · exact n8536_0_0j5
  · exact n8536_0_0j6
  · exact n8536_0_0j7
  · exact n8536_0_0j8
  · exact n8536_0_0j9
  · exact n8536_0_0j10
private theorem n8537_0_0j0 : SpanFeatureComponent (atomOwner ⟨8537,by decide⟩) 133 (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) (⟨34293,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8537_0_0v (by simp) n8537_0_0t0
private theorem n8537_0_0j1 : SpanFeatureComponent (atomOwner ⟨8537,by decide⟩) 133 (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) (⟨34293,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8537_0_0v (by simp) n8537_0_0t1
private theorem n8537_0_0j2 : SpanFeatureComponent (atomOwner ⟨8537,by decide⟩) 133 (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) (⟨34293,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8537_0_0v (by simp) n8537_0_0t2
private theorem n8537_0_0j3 : SpanFeatureComponent (atomOwner ⟨8537,by decide⟩) 133 (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) (⟨34293,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8537_0_0v (by simp) n8537_0_0t3
private theorem n8537_0_0j5 : SpanFeatureComponent (atomOwner ⟨8537,by decide⟩) 133 (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) (⟨34293,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8537_0_0v (by simp) n8537_0_0t5
private theorem n8537_0_0j6 : SpanFeatureComponent (atomOwner ⟨8537,by decide⟩) 133 (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) (⟨34293,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8537_0_0v (fun _ => activeSpan133) n8537_0_0t6
private theorem n8537_0_0j7 : SpanFeatureComponent (atomOwner ⟨8537,by decide⟩) 133 (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) (⟨34293,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8537_0_0v (by simp) n8537_0_0t7
private theorem n8537_0_0j8 : SpanFeatureComponent (atomOwner ⟨8537,by decide⟩) 133 (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) (⟨34293,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8537_0_0v (by simp) n8537_0_0t8
private theorem n8537_0_0j9 : SpanFeatureComponent (atomOwner ⟨8537,by decide⟩) 133 (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) (⟨34293,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8537_0_0v (by simp) n8537_0_0t9
private theorem n8537_0_0j4 : SpanFeatureComponent (atomOwner ⟨8537,by decide⟩) 133 (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) (⟨34293,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8537_valid endpointValue8538_valid endpointPass8537_4
private theorem n8537_0_0j10 : SpanFeatureComponent (atomOwner ⟨8537,by decide⟩) 133 (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) (⟨34293,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8537_valid endpointValue8538_valid endpointPass8537_10
theorem atomReplay8537 : Numerics.SpanFeatureBounds (atomOwner ⟨8537,by decide⟩) (atomSpan ⟨8537,by decide⟩) (atomLeft ⟨8537,by decide⟩) (atomRight ⟨8537,by decide⟩) := by
  have hs : atomSpan ⟨8537,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8537,by decide⟩ = (⟨30340057249,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8537,by decide⟩ = (⟨34293,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8537_0_0j0
  · exact n8537_0_0j1
  · exact n8537_0_0j2
  · exact n8537_0_0j3
  · exact n8537_0_0j4
  · exact n8537_0_0j5
  · exact n8537_0_0j6
  · exact n8537_0_0j7
  · exact n8537_0_0j8
  · exact n8537_0_0j9
  · exact n8537_0_0j10
private theorem n8538_0_0j0 : SpanFeatureComponent (atomOwner ⟨8538,by decide⟩) 133 (⟨34293,51200,by decide,by decide⟩ : ℚ) (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8538_0_0v (by simp) n8538_0_0t0
private theorem n8538_0_0j1 : SpanFeatureComponent (atomOwner ⟨8538,by decide⟩) 133 (⟨34293,51200,by decide,by decide⟩ : ℚ) (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8538_0_0v (by simp) n8538_0_0t1
private theorem n8538_0_0j2 : SpanFeatureComponent (atomOwner ⟨8538,by decide⟩) 133 (⟨34293,51200,by decide,by decide⟩ : ℚ) (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8538_0_0v (by simp) n8538_0_0t2
private theorem n8538_0_0j3 : SpanFeatureComponent (atomOwner ⟨8538,by decide⟩) 133 (⟨34293,51200,by decide,by decide⟩ : ℚ) (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8538_0_0v (by simp) n8538_0_0t3
private theorem n8538_0_0j5 : SpanFeatureComponent (atomOwner ⟨8538,by decide⟩) 133 (⟨34293,51200,by decide,by decide⟩ : ℚ) (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8538_0_0v (by simp) n8538_0_0t5
private theorem n8538_0_0j6 : SpanFeatureComponent (atomOwner ⟨8538,by decide⟩) 133 (⟨34293,51200,by decide,by decide⟩ : ℚ) (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8538_0_0v (fun _ => activeSpan133) n8538_0_0t6
private theorem n8538_0_0j7 : SpanFeatureComponent (atomOwner ⟨8538,by decide⟩) 133 (⟨34293,51200,by decide,by decide⟩ : ℚ) (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8538_0_0v (by simp) n8538_0_0t7
private theorem n8538_0_0j8 : SpanFeatureComponent (atomOwner ⟨8538,by decide⟩) 133 (⟨34293,51200,by decide,by decide⟩ : ℚ) (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8538_0_0v (by simp) n8538_0_0t8
private theorem n8538_0_0j9 : SpanFeatureComponent (atomOwner ⟨8538,by decide⟩) 133 (⟨34293,51200,by decide,by decide⟩ : ℚ) (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8538_0_0v (by simp) n8538_0_0t9
private theorem n8538_0_0j4 : SpanFeatureComponent (atomOwner ⟨8538,by decide⟩) 133 (⟨34293,51200,by decide,by decide⟩ : ℚ) (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8538_valid endpointValue8539_valid endpointPass8538_4
private theorem n8538_0_0j10 : SpanFeatureComponent (atomOwner ⟨8538,by decide⟩) 133 (⟨34293,51200,by decide,by decide⟩ : ℚ) (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8538_valid endpointValue8539_valid endpointPass8538_10
theorem atomReplay8538 : Numerics.SpanFeatureBounds (atomOwner ⟨8538,by decide⟩) (atomSpan ⟨8538,by decide⟩) (atomLeft ⟨8538,by decide⟩) (atomRight ⟨8538,by decide⟩) := by
  have hs : atomSpan ⟨8538,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8538,by decide⟩ = (⟨34293,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8538,by decide⟩ = (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8538_0_0j0
  · exact n8538_0_0j1
  · exact n8538_0_0j2
  · exact n8538_0_0j3
  · exact n8538_0_0j4
  · exact n8538_0_0j5
  · exact n8538_0_0j6
  · exact n8538_0_0j7
  · exact n8538_0_0j8
  · exact n8538_0_0j9
  · exact n8538_0_0j10
private theorem n8539_0_0j0 : SpanFeatureComponent (atomOwner ⟨8539,by decide⟩) 133 (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) (⟨474078311,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8539_0_0v (by simp) n8539_0_0t0
private theorem n8539_0_0j1 : SpanFeatureComponent (atomOwner ⟨8539,by decide⟩) 133 (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) (⟨474078311,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8539_0_0v (by simp) n8539_0_0t1
private theorem n8539_0_0j2 : SpanFeatureComponent (atomOwner ⟨8539,by decide⟩) 133 (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) (⟨474078311,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8539_0_0v (by simp) n8539_0_0t2
private theorem n8539_0_0j3 : SpanFeatureComponent (atomOwner ⟨8539,by decide⟩) 133 (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) (⟨474078311,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8539_0_0v (by simp) n8539_0_0t3
private theorem n8539_0_0j5 : SpanFeatureComponent (atomOwner ⟨8539,by decide⟩) 133 (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) (⟨474078311,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8539_0_0v (by simp) n8539_0_0t5
private theorem n8539_0_0j6 : SpanFeatureComponent (atomOwner ⟨8539,by decide⟩) 133 (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) (⟨474078311,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8539_0_0v (fun _ => activeSpan133) n8539_0_0t6
private theorem n8539_0_0j7 : SpanFeatureComponent (atomOwner ⟨8539,by decide⟩) 133 (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) (⟨474078311,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8539_0_0v (by simp) n8539_0_0t7
private theorem n8539_0_0j8 : SpanFeatureComponent (atomOwner ⟨8539,by decide⟩) 133 (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) (⟨474078311,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8539_0_0v (by simp) n8539_0_0t8
private theorem n8539_0_0j9 : SpanFeatureComponent (atomOwner ⟨8539,by decide⟩) 133 (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) (⟨474078311,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8539_0_0v (by simp) n8539_0_0t9
private theorem n8539_0_0j4 : SpanFeatureComponent (atomOwner ⟨8539,by decide⟩) 133 (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) (⟨474078311,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8539_valid endpointValue8540_valid endpointPass8539_4
private theorem n8539_0_0j10 : SpanFeatureComponent (atomOwner ⟨8539,by decide⟩) 133 (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) (⟨474078311,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8539_valid endpointValue8540_valid endpointPass8539_10
theorem atomReplay8539 : Numerics.SpanFeatureBounds (atomOwner ⟨8539,by decide⟩) (atomSpan ⟨8539,by decide⟩) (atomLeft ⟨8539,by decide⟩) (atomRight ⟨8539,by decide⟩) := by
  have hs : atomSpan ⟨8539,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8539,by decide⟩ = (⟨3792579407,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8539,by decide⟩ = (⟨474078311,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8539_0_0j0
  · exact n8539_0_0j1
  · exact n8539_0_0j2
  · exact n8539_0_0j3
  · exact n8539_0_0j4
  · exact n8539_0_0j5
  · exact n8539_0_0j6
  · exact n8539_0_0j7
  · exact n8539_0_0j8
  · exact n8539_0_0j9
  · exact n8539_0_0j10
private theorem n8540_0_0j0 : SpanFeatureComponent (atomOwner ⟨8540,by decide⟩) 133 (⟨474078311,707788800,by decide,by decide⟩ : ℚ) (⟨140469359,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8540_0_0v (by simp) n8540_0_0t0
private theorem n8540_0_0j1 : SpanFeatureComponent (atomOwner ⟨8540,by decide⟩) 133 (⟨474078311,707788800,by decide,by decide⟩ : ℚ) (⟨140469359,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8540_0_0v (by simp) n8540_0_0t1
private theorem n8540_0_0j2 : SpanFeatureComponent (atomOwner ⟨8540,by decide⟩) 133 (⟨474078311,707788800,by decide,by decide⟩ : ℚ) (⟨140469359,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8540_0_0v (by simp) n8540_0_0t2
private theorem n8540_0_0j3 : SpanFeatureComponent (atomOwner ⟨8540,by decide⟩) 133 (⟨474078311,707788800,by decide,by decide⟩ : ℚ) (⟨140469359,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8540_0_0v (by simp) n8540_0_0t3
private theorem n8540_0_0j5 : SpanFeatureComponent (atomOwner ⟨8540,by decide⟩) 133 (⟨474078311,707788800,by decide,by decide⟩ : ℚ) (⟨140469359,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8540_0_0v (by simp) n8540_0_0t5
private theorem n8540_0_0j6 : SpanFeatureComponent (atomOwner ⟨8540,by decide⟩) 133 (⟨474078311,707788800,by decide,by decide⟩ : ℚ) (⟨140469359,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8540_0_0v (fun _ => activeSpan133) n8540_0_0t6
private theorem n8540_0_0j7 : SpanFeatureComponent (atomOwner ⟨8540,by decide⟩) 133 (⟨474078311,707788800,by decide,by decide⟩ : ℚ) (⟨140469359,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8540_0_0v (by simp) n8540_0_0t7
private theorem n8540_0_0j8 : SpanFeatureComponent (atomOwner ⟨8540,by decide⟩) 133 (⟨474078311,707788800,by decide,by decide⟩ : ℚ) (⟨140469359,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8540_0_0v (by simp) n8540_0_0t8
private theorem n8540_0_0j9 : SpanFeatureComponent (atomOwner ⟨8540,by decide⟩) 133 (⟨474078311,707788800,by decide,by decide⟩ : ℚ) (⟨140469359,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8540_0_0v (by simp) n8540_0_0t9
private theorem n8540_0_0j4 : SpanFeatureComponent (atomOwner ⟨8540,by decide⟩) 133 (⟨474078311,707788800,by decide,by decide⟩ : ℚ) (⟨140469359,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8540_valid endpointValue8541_valid endpointPass8540_4
private theorem n8540_0_0j10 : SpanFeatureComponent (atomOwner ⟨8540,by decide⟩) 133 (⟨474078311,707788800,by decide,by decide⟩ : ℚ) (⟨140469359,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8540_valid endpointValue8541_valid endpointPass8540_10
theorem atomReplay8540 : Numerics.SpanFeatureBounds (atomOwner ⟨8540,by decide⟩) (atomSpan ⟨8540,by decide⟩) (atomLeft ⟨8540,by decide⟩) (atomRight ⟨8540,by decide⟩) := by
  have hs : atomSpan ⟨8540,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8540,by decide⟩ = (⟨474078311,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8540,by decide⟩ = (⟨140469359,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8540_0_0j0
  · exact n8540_0_0j1
  · exact n8540_0_0j2
  · exact n8540_0_0j3
  · exact n8540_0_0j4
  · exact n8540_0_0j5
  · exact n8540_0_0j6
  · exact n8540_0_0j7
  · exact n8540_0_0j8
  · exact n8540_0_0j9
  · exact n8540_0_0j10
private theorem n8541_0_0j0 : SpanFeatureComponent (atomOwner ⟨8541,by decide⟩) 133 (⟨140469359,209715200,by decide,by decide⟩ : ℚ) (⟨59261219,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8541_0_0v (by simp) n8541_0_0t0
private theorem n8541_0_0j1 : SpanFeatureComponent (atomOwner ⟨8541,by decide⟩) 133 (⟨140469359,209715200,by decide,by decide⟩ : ℚ) (⟨59261219,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8541_0_0v (by simp) n8541_0_0t1
private theorem n8541_0_0j2 : SpanFeatureComponent (atomOwner ⟨8541,by decide⟩) 133 (⟨140469359,209715200,by decide,by decide⟩ : ℚ) (⟨59261219,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8541_0_0v (by simp) n8541_0_0t2
private theorem n8541_0_0j3 : SpanFeatureComponent (atomOwner ⟨8541,by decide⟩) 133 (⟨140469359,209715200,by decide,by decide⟩ : ℚ) (⟨59261219,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8541_0_0v (by simp) n8541_0_0t3
private theorem n8541_0_0j5 : SpanFeatureComponent (atomOwner ⟨8541,by decide⟩) 133 (⟨140469359,209715200,by decide,by decide⟩ : ℚ) (⟨59261219,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8541_0_0v (by simp) n8541_0_0t5
private theorem n8541_0_0j6 : SpanFeatureComponent (atomOwner ⟨8541,by decide⟩) 133 (⟨140469359,209715200,by decide,by decide⟩ : ℚ) (⟨59261219,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8541_0_0v (fun _ => activeSpan133) n8541_0_0t6
private theorem n8541_0_0j7 : SpanFeatureComponent (atomOwner ⟨8541,by decide⟩) 133 (⟨140469359,209715200,by decide,by decide⟩ : ℚ) (⟨59261219,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8541_0_0v (by simp) n8541_0_0t7
private theorem n8541_0_0j8 : SpanFeatureComponent (atomOwner ⟨8541,by decide⟩) 133 (⟨140469359,209715200,by decide,by decide⟩ : ℚ) (⟨59261219,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8541_0_0v (by simp) n8541_0_0t8
private theorem n8541_0_0j9 : SpanFeatureComponent (atomOwner ⟨8541,by decide⟩) 133 (⟨140469359,209715200,by decide,by decide⟩ : ℚ) (⟨59261219,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8541_0_0v (by simp) n8541_0_0t9
private theorem n8541_0_0j4 : SpanFeatureComponent (atomOwner ⟨8541,by decide⟩) 133 (⟨140469359,209715200,by decide,by decide⟩ : ℚ) (⟨59261219,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8541_valid endpointValue8542_valid endpointPass8541_4
private theorem n8541_0_0j10 : SpanFeatureComponent (atomOwner ⟨8541,by decide⟩) 133 (⟨140469359,209715200,by decide,by decide⟩ : ℚ) (⟨59261219,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8541_valid endpointValue8542_valid endpointPass8541_10
theorem atomReplay8541 : Numerics.SpanFeatureBounds (atomOwner ⟨8541,by decide⟩) (atomSpan ⟨8541,by decide⟩) (atomLeft ⟨8541,by decide⟩) (atomRight ⟨8541,by decide⟩) := by
  have hs : atomSpan ⟨8541,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8541,by decide⟩ = (⟨140469359,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8541,by decide⟩ = (⟨59261219,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8541_0_0j0
  · exact n8541_0_0j1
  · exact n8541_0_0j2
  · exact n8541_0_0j3
  · exact n8541_0_0j4
  · exact n8541_0_0j5
  · exact n8541_0_0j6
  · exact n8541_0_0j7
  · exact n8541_0_0j8
  · exact n8541_0_0j9
  · exact n8541_0_0j10
private theorem n8542_0_0j0 : SpanFeatureComponent (atomOwner ⟨8542,by decide⟩) 133 (⟨59261219,88473600,by decide,by decide⟩ : ℚ) (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8542_0_0v (by simp) n8542_0_0t0
private theorem n8542_0_0j1 : SpanFeatureComponent (atomOwner ⟨8542,by decide⟩) 133 (⟨59261219,88473600,by decide,by decide⟩ : ℚ) (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8542_0_0v (by simp) n8542_0_0t1
private theorem n8542_0_0j2 : SpanFeatureComponent (atomOwner ⟨8542,by decide⟩) 133 (⟨59261219,88473600,by decide,by decide⟩ : ℚ) (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8542_0_0v (by simp) n8542_0_0t2
private theorem n8542_0_0j3 : SpanFeatureComponent (atomOwner ⟨8542,by decide⟩) 133 (⟨59261219,88473600,by decide,by decide⟩ : ℚ) (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8542_0_0v (by simp) n8542_0_0t3
private theorem n8542_0_0j5 : SpanFeatureComponent (atomOwner ⟨8542,by decide⟩) 133 (⟨59261219,88473600,by decide,by decide⟩ : ℚ) (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8542_0_0v (by simp) n8542_0_0t5
private theorem n8542_0_0j6 : SpanFeatureComponent (atomOwner ⟨8542,by decide⟩) 133 (⟨59261219,88473600,by decide,by decide⟩ : ℚ) (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8542_0_0v (fun _ => activeSpan133) n8542_0_0t6
private theorem n8542_0_0j7 : SpanFeatureComponent (atomOwner ⟨8542,by decide⟩) 133 (⟨59261219,88473600,by decide,by decide⟩ : ℚ) (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8542_0_0v (by simp) n8542_0_0t7
private theorem n8542_0_0j8 : SpanFeatureComponent (atomOwner ⟨8542,by decide⟩) 133 (⟨59261219,88473600,by decide,by decide⟩ : ℚ) (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8542_0_0v (by simp) n8542_0_0t8
private theorem n8542_0_0j9 : SpanFeatureComponent (atomOwner ⟨8542,by decide⟩) 133 (⟨59261219,88473600,by decide,by decide⟩ : ℚ) (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8542_0_0v (by simp) n8542_0_0t9
private theorem n8542_0_0j4 : SpanFeatureComponent (atomOwner ⟨8542,by decide⟩) 133 (⟨59261219,88473600,by decide,by decide⟩ : ℚ) (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8542_valid endpointValue8543_valid endpointPass8542_4
private theorem n8542_0_0j10 : SpanFeatureComponent (atomOwner ⟨8542,by decide⟩) 133 (⟨59261219,88473600,by decide,by decide⟩ : ℚ) (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8542_valid endpointValue8543_valid endpointPass8542_10
theorem atomReplay8542 : Numerics.SpanFeatureBounds (atomOwner ⟨8542,by decide⟩) (atomSpan ⟨8542,by decide⟩) (atomLeft ⟨8542,by decide⟩) (atomRight ⟨8542,by decide⟩) := by
  have hs : atomSpan ⟨8542,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8542,by decide⟩ = (⟨59261219,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8542,by decide⟩ = (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8542_0_0j0
  · exact n8542_0_0j1
  · exact n8542_0_0j2
  · exact n8542_0_0j3
  · exact n8542_0_0j4
  · exact n8542_0_0j5
  · exact n8542_0_0j6
  · exact n8542_0_0j7
  · exact n8542_0_0j8
  · exact n8542_0_0j9
  · exact n8542_0_0j10
private theorem n8543_0_0j0 : SpanFeatureComponent (atomOwner ⟨8543,by decide⟩) 133 (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) (⟨17559287,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8543_0_0v (by simp) n8543_0_0t0
private theorem n8543_0_0j1 : SpanFeatureComponent (atomOwner ⟨8543,by decide⟩) 133 (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) (⟨17559287,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8543_0_0v (by simp) n8543_0_0t1
private theorem n8543_0_0j2 : SpanFeatureComponent (atomOwner ⟨8543,by decide⟩) 133 (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) (⟨17559287,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8543_0_0v (by simp) n8543_0_0t2
private theorem n8543_0_0j3 : SpanFeatureComponent (atomOwner ⟨8543,by decide⟩) 133 (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) (⟨17559287,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8543_0_0v (by simp) n8543_0_0t3
private theorem n8543_0_0j5 : SpanFeatureComponent (atomOwner ⟨8543,by decide⟩) 133 (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) (⟨17559287,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8543_0_0v (by simp) n8543_0_0t5
private theorem n8543_0_0j6 : SpanFeatureComponent (atomOwner ⟨8543,by decide⟩) 133 (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) (⟨17559287,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8543_0_0v (fun _ => activeSpan133) n8543_0_0t6
private theorem n8543_0_0j7 : SpanFeatureComponent (atomOwner ⟨8543,by decide⟩) 133 (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) (⟨17559287,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8543_0_0v (by simp) n8543_0_0t7
private theorem n8543_0_0j8 : SpanFeatureComponent (atomOwner ⟨8543,by decide⟩) 133 (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) (⟨17559287,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8543_0_0v (by simp) n8543_0_0t8
private theorem n8543_0_0j9 : SpanFeatureComponent (atomOwner ⟨8543,by decide⟩) 133 (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) (⟨17559287,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8543_0_0v (by simp) n8543_0_0t9
private theorem n8543_0_0j4 : SpanFeatureComponent (atomOwner ⟨8543,by decide⟩) 133 (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) (⟨17559287,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8543_valid endpointValue8544_valid endpointPass8543_4
private theorem n8543_0_0j10 : SpanFeatureComponent (atomOwner ⟨8543,by decide⟩) 133 (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) (⟨17559287,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8543_valid endpointValue8544_valid endpointPass8543_10
theorem atomReplay8543 : Numerics.SpanFeatureBounds (atomOwner ⟨8543,by decide⟩) (atomSpan ⟨8543,by decide⟩) (atomLeft ⟨8543,by decide⟩) (atomRight ⟨8543,by decide⟩) := by
  have hs : atomSpan ⟨8543,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8543,by decide⟩ = (⟨3792762451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8543,by decide⟩ = (⟨17559287,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8543_0_0j0
  · exact n8543_0_0j1
  · exact n8543_0_0j2
  · exact n8543_0_0j3
  · exact n8543_0_0j4
  · exact n8543_0_0j5
  · exact n8543_0_0j6
  · exact n8543_0_0j7
  · exact n8543_0_0j8
  · exact n8543_0_0j9
  · exact n8543_0_0j10

theorem replayPart266 : CoversIndices AtomReplayed 8512 8544 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8512 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8512
  · intro h
    exact atomReplay8513
  · intro h
    exact atomReplay8514
  · intro h
    exact atomReplay8515
  · intro h
    exact atomReplay8516
  · intro h
    exact atomReplay8517
  · intro h
    exact atomReplay8518
  · intro h
    exact atomReplay8519
  · intro h
    exact atomReplay8520
  · intro h
    exact atomReplay8521
  · intro h
    exact atomReplay8522
  · intro h
    exact atomReplay8523
  · intro h
    exact atomReplay8524
  · intro h
    exact atomReplay8525
  · intro h
    exact atomReplay8526
  · intro h
    exact atomReplay8527
  · intro h
    exact atomReplay8528
  · intro h
    exact atomReplay8529
  · intro h
    exact atomReplay8530
  · intro h
    exact atomReplay8531
  · intro h
    exact atomReplay8532
  · intro h
    exact atomReplay8533
  · intro h
    exact atomReplay8534
  · intro h
    exact atomReplay8535
  · intro h
    exact atomReplay8536
  · intro h
    exact atomReplay8537
  · intro h
    exact atomReplay8538
  · intro h
    exact atomReplay8539
  · intro h
    exact atomReplay8540
  · intro h
    exact atomReplay8541
  · intro h
    exact atomReplay8542
  · intro h
    exact atomReplay8543
end Frankl.CertificateFeature
