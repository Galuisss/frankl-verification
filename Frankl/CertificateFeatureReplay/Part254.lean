import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part254
import Frankl.CertificateFeatureReplay.Part252
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8128_0_0j0 : SpanFeatureComponent (atomOwner ⟨8128,by decide⟩) 133 (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8128_0_0v (by simp) n8128_0_0t0
private theorem n8128_0_0j1 : SpanFeatureComponent (atomOwner ⟨8128,by decide⟩) 133 (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8128_0_0v (by simp) n8128_0_0t1
private theorem n8128_0_0j2 : SpanFeatureComponent (atomOwner ⟨8128,by decide⟩) 133 (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8128_0_0v (by simp) n8128_0_0t2
private theorem n8128_0_0j3 : SpanFeatureComponent (atomOwner ⟨8128,by decide⟩) 133 (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8128_0_0v (by simp) n8128_0_0t3
private theorem n8128_0_0j5 : SpanFeatureComponent (atomOwner ⟨8128,by decide⟩) 133 (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8128_0_0v (by simp) n8128_0_0t5
private theorem n8128_0_0j6 : SpanFeatureComponent (atomOwner ⟨8128,by decide⟩) 133 (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8128_0_0v (fun _ => activeSpan133) n8128_0_0t6
private theorem n8128_0_0j7 : SpanFeatureComponent (atomOwner ⟨8128,by decide⟩) 133 (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8128_0_0v (by simp) n8128_0_0t7
private theorem n8128_0_0j8 : SpanFeatureComponent (atomOwner ⟨8128,by decide⟩) 133 (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8128_0_0v (by simp) n8128_0_0t8
private theorem n8128_0_0j9 : SpanFeatureComponent (atomOwner ⟨8128,by decide⟩) 133 (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8128_0_0v (by simp) n8128_0_0t9
private theorem n8128_0_0j4 : SpanFeatureComponent (atomOwner ⟨8128,by decide⟩) 133 (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8128_valid endpointValue8129_valid endpointPass8128_4
private theorem n8128_0_0j10 : SpanFeatureComponent (atomOwner ⟨8128,by decide⟩) 133 (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8128_valid endpointValue8129_valid endpointPass8128_10
theorem atomReplay8128 : Numerics.SpanFeatureBounds (atomOwner ⟨8128,by decide⟩) (atomSpan ⟨8128,by decide⟩) (atomLeft ⟨8128,by decide⟩) (atomRight ⟨8128,by decide⟩) := by
  have hs : atomSpan ⟨8128,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8128,by decide⟩ = (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8128,by decide⟩ = (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8128_0_0j0
  · exact n8128_0_0j1
  · exact n8128_0_0j2
  · exact n8128_0_0j3
  · exact n8128_0_0j4
  · exact n8128_0_0j5
  · exact n8128_0_0j6
  · exact n8128_0_0j7
  · exact n8128_0_0j8
  · exact n8128_0_0j9
  · exact n8128_0_0j10
private theorem n8129_0_0j0 : SpanFeatureComponent (atomOwner ⟨8129,by decide⟩) 133 (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8129_0_0v (by simp) n8129_0_0t0
private theorem n8129_0_0j1 : SpanFeatureComponent (atomOwner ⟨8129,by decide⟩) 133 (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8129_0_0v (by simp) n8129_0_0t1
private theorem n8129_0_0j2 : SpanFeatureComponent (atomOwner ⟨8129,by decide⟩) 133 (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8129_0_0v (by simp) n8129_0_0t2
private theorem n8129_0_0j3 : SpanFeatureComponent (atomOwner ⟨8129,by decide⟩) 133 (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8129_0_0v (by simp) n8129_0_0t3
private theorem n8129_0_0j5 : SpanFeatureComponent (atomOwner ⟨8129,by decide⟩) 133 (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8129_0_0v (by simp) n8129_0_0t5
private theorem n8129_0_0j6 : SpanFeatureComponent (atomOwner ⟨8129,by decide⟩) 133 (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8129_0_0v (fun _ => activeSpan133) n8129_0_0t6
private theorem n8129_0_0j7 : SpanFeatureComponent (atomOwner ⟨8129,by decide⟩) 133 (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8129_0_0v (by simp) n8129_0_0t7
private theorem n8129_0_0j8 : SpanFeatureComponent (atomOwner ⟨8129,by decide⟩) 133 (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8129_0_0v (by simp) n8129_0_0t8
private theorem n8129_0_0j9 : SpanFeatureComponent (atomOwner ⟨8129,by decide⟩) 133 (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8129_0_0v (by simp) n8129_0_0t9
private theorem n8129_0_0j4 : SpanFeatureComponent (atomOwner ⟨8129,by decide⟩) 133 (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8129_valid endpointValue8130_valid endpointPass8129_4
private theorem n8129_0_0j10 : SpanFeatureComponent (atomOwner ⟨8129,by decide⟩) 133 (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8129_valid endpointValue8130_valid endpointPass8129_10
theorem atomReplay8129 : Numerics.SpanFeatureBounds (atomOwner ⟨8129,by decide⟩) (atomSpan ⟨8129,by decide⟩) (atomLeft ⟨8129,by decide⟩) (atomRight ⟨8129,by decide⟩) := by
  have hs : atomSpan ⟨8129,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8129,by decide⟩ = (⟨3773073061,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8129,by decide⟩ = (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8129_0_0j0
  · exact n8129_0_0j1
  · exact n8129_0_0j2
  · exact n8129_0_0j3
  · exact n8129_0_0j4
  · exact n8129_0_0j5
  · exact n8129_0_0j6
  · exact n8129_0_0j7
  · exact n8129_0_0j8
  · exact n8129_0_0j9
  · exact n8129_0_0j10
private theorem n8130_0_0j0 : SpanFeatureComponent (atomOwner ⟨8130,by decide⟩) 133 (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) (⟨2183549,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8130_0_0v (by simp) n8130_0_0t0
private theorem n8130_0_0j1 : SpanFeatureComponent (atomOwner ⟨8130,by decide⟩) 133 (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) (⟨2183549,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8130_0_0v (by simp) n8130_0_0t1
private theorem n8130_0_0j2 : SpanFeatureComponent (atomOwner ⟨8130,by decide⟩) 133 (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) (⟨2183549,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8130_0_0v (by simp) n8130_0_0t2
private theorem n8130_0_0j3 : SpanFeatureComponent (atomOwner ⟨8130,by decide⟩) 133 (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) (⟨2183549,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8130_0_0v (by simp) n8130_0_0t3
private theorem n8130_0_0j5 : SpanFeatureComponent (atomOwner ⟨8130,by decide⟩) 133 (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) (⟨2183549,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8130_0_0v (by simp) n8130_0_0t5
private theorem n8130_0_0j6 : SpanFeatureComponent (atomOwner ⟨8130,by decide⟩) 133 (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) (⟨2183549,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8130_0_0v (fun _ => activeSpan133) n8130_0_0t6
private theorem n8130_0_0j7 : SpanFeatureComponent (atomOwner ⟨8130,by decide⟩) 133 (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) (⟨2183549,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8130_0_0v (by simp) n8130_0_0t7
private theorem n8130_0_0j8 : SpanFeatureComponent (atomOwner ⟨8130,by decide⟩) 133 (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) (⟨2183549,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8130_0_0v (by simp) n8130_0_0t8
private theorem n8130_0_0j9 : SpanFeatureComponent (atomOwner ⟨8130,by decide⟩) 133 (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) (⟨2183549,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8130_0_0v (by simp) n8130_0_0t9
private theorem n8130_0_0j4 : SpanFeatureComponent (atomOwner ⟨8130,by decide⟩) 133 (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) (⟨2183549,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8130_valid endpointValue8131_valid endpointPass8130_4
private theorem n8130_0_0j10 : SpanFeatureComponent (atomOwner ⟨8130,by decide⟩) 133 (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) (⟨2183549,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8130_valid endpointValue8131_valid endpointPass8130_10
theorem atomReplay8130 : Numerics.SpanFeatureBounds (atomOwner ⟨8130,by decide⟩) (atomSpan ⟨8130,by decide⟩) (atomLeft ⟨8130,by decide⟩) (atomRight ⟨8130,by decide⟩) := by
  have hs : atomSpan ⟨8130,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8130,by decide⟩ = (⟨30184982569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8130,by decide⟩ = (⟨2183549,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8130_0_0j0
  · exact n8130_0_0j1
  · exact n8130_0_0j2
  · exact n8130_0_0j3
  · exact n8130_0_0j4
  · exact n8130_0_0j5
  · exact n8130_0_0j6
  · exact n8130_0_0j7
  · exact n8130_0_0j8
  · exact n8130_0_0j9
  · exact n8130_0_0j10
private theorem n8131_0_0j0 : SpanFeatureComponent (atomOwner ⟨8131,by decide⟩) 133 (⟨2183549,3276800,by decide,by decide⟩ : ℚ) (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8131_0_0v (by simp) n8131_0_0t0
private theorem n8131_0_0j1 : SpanFeatureComponent (atomOwner ⟨8131,by decide⟩) 133 (⟨2183549,3276800,by decide,by decide⟩ : ℚ) (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8131_0_0v (by simp) n8131_0_0t1
private theorem n8131_0_0j2 : SpanFeatureComponent (atomOwner ⟨8131,by decide⟩) 133 (⟨2183549,3276800,by decide,by decide⟩ : ℚ) (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8131_0_0v (by simp) n8131_0_0t2
private theorem n8131_0_0j3 : SpanFeatureComponent (atomOwner ⟨8131,by decide⟩) 133 (⟨2183549,3276800,by decide,by decide⟩ : ℚ) (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8131_0_0v (by simp) n8131_0_0t3
private theorem n8131_0_0j5 : SpanFeatureComponent (atomOwner ⟨8131,by decide⟩) 133 (⟨2183549,3276800,by decide,by decide⟩ : ℚ) (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8131_0_0v (by simp) n8131_0_0t5
private theorem n8131_0_0j6 : SpanFeatureComponent (atomOwner ⟨8131,by decide⟩) 133 (⟨2183549,3276800,by decide,by decide⟩ : ℚ) (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8131_0_0v (fun _ => activeSpan133) n8131_0_0t6
private theorem n8131_0_0j7 : SpanFeatureComponent (atomOwner ⟨8131,by decide⟩) 133 (⟨2183549,3276800,by decide,by decide⟩ : ℚ) (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8131_0_0v (by simp) n8131_0_0t7
private theorem n8131_0_0j8 : SpanFeatureComponent (atomOwner ⟨8131,by decide⟩) 133 (⟨2183549,3276800,by decide,by decide⟩ : ℚ) (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8131_0_0v (by simp) n8131_0_0t8
private theorem n8131_0_0j9 : SpanFeatureComponent (atomOwner ⟨8131,by decide⟩) 133 (⟨2183549,3276800,by decide,by decide⟩ : ℚ) (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8131_0_0v (by simp) n8131_0_0t9
private theorem n8131_0_0j4 : SpanFeatureComponent (atomOwner ⟨8131,by decide⟩) 133 (⟨2183549,3276800,by decide,by decide⟩ : ℚ) (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8131_valid endpointValue8132_valid endpointPass8131_4
private theorem n8131_0_0j10 : SpanFeatureComponent (atomOwner ⟨8131,by decide⟩) 133 (⟨2183549,3276800,by decide,by decide⟩ : ℚ) (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8131_valid endpointValue8132_valid endpointPass8131_10
theorem atomReplay8131 : Numerics.SpanFeatureBounds (atomOwner ⟨8131,by decide⟩) (atomSpan ⟨8131,by decide⟩) (atomLeft ⟨8131,by decide⟩) (atomRight ⟨8131,by decide⟩) := by
  have hs : atomSpan ⟨8131,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8131,by decide⟩ = (⟨2183549,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8131,by decide⟩ = (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8131_0_0j0
  · exact n8131_0_0j1
  · exact n8131_0_0j2
  · exact n8131_0_0j3
  · exact n8131_0_0j4
  · exact n8131_0_0j5
  · exact n8131_0_0j6
  · exact n8131_0_0j7
  · exact n8131_0_0j8
  · exact n8131_0_0j9
  · exact n8131_0_0j10
private theorem n8132_0_0j0 : SpanFeatureComponent (atomOwner ⟨8132,by decide⟩) 133 (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8132_0_0v (by simp) n8132_0_0t0
private theorem n8132_0_0j1 : SpanFeatureComponent (atomOwner ⟨8132,by decide⟩) 133 (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8132_0_0v (by simp) n8132_0_0t1
private theorem n8132_0_0j2 : SpanFeatureComponent (atomOwner ⟨8132,by decide⟩) 133 (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8132_0_0v (by simp) n8132_0_0t2
private theorem n8132_0_0j3 : SpanFeatureComponent (atomOwner ⟨8132,by decide⟩) 133 (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8132_0_0v (by simp) n8132_0_0t3
private theorem n8132_0_0j5 : SpanFeatureComponent (atomOwner ⟨8132,by decide⟩) 133 (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8132_0_0v (by simp) n8132_0_0t5
private theorem n8132_0_0j6 : SpanFeatureComponent (atomOwner ⟨8132,by decide⟩) 133 (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8132_0_0v (fun _ => activeSpan133) n8132_0_0t6
private theorem n8132_0_0j7 : SpanFeatureComponent (atomOwner ⟨8132,by decide⟩) 133 (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8132_0_0v (by simp) n8132_0_0t7
private theorem n8132_0_0j8 : SpanFeatureComponent (atomOwner ⟨8132,by decide⟩) 133 (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8132_0_0v (by simp) n8132_0_0t8
private theorem n8132_0_0j9 : SpanFeatureComponent (atomOwner ⟨8132,by decide⟩) 133 (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8132_0_0v (by simp) n8132_0_0t9
private theorem n8132_0_0j4 : SpanFeatureComponent (atomOwner ⟨8132,by decide⟩) 133 (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8132_valid endpointValue8133_valid endpointPass8132_4
private theorem n8132_0_0j10 : SpanFeatureComponent (atomOwner ⟨8132,by decide⟩) 133 (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8132_valid endpointValue8133_valid endpointPass8132_10
theorem atomReplay8132 : Numerics.SpanFeatureBounds (atomOwner ⟨8132,by decide⟩) (atomSpan ⟨8132,by decide⟩) (atomLeft ⟨8132,by decide⟩) (atomRight ⟨8132,by decide⟩) := by
  have hs : atomSpan ⟨8132,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8132,by decide⟩ = (⟨30185780903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8132,by decide⟩ = (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8132_0_0j0
  · exact n8132_0_0j1
  · exact n8132_0_0j2
  · exact n8132_0_0j3
  · exact n8132_0_0j4
  · exact n8132_0_0j5
  · exact n8132_0_0j6
  · exact n8132_0_0j7
  · exact n8132_0_0j8
  · exact n8132_0_0j9
  · exact n8132_0_0j10
private theorem n8133_0_0j0 : SpanFeatureComponent (atomOwner ⟨8133,by decide⟩) 133 (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8133_0_0v (by simp) n8133_0_0t0
private theorem n8133_0_0j1 : SpanFeatureComponent (atomOwner ⟨8133,by decide⟩) 133 (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8133_0_0v (by simp) n8133_0_0t1
private theorem n8133_0_0j2 : SpanFeatureComponent (atomOwner ⟨8133,by decide⟩) 133 (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8133_0_0v (by simp) n8133_0_0t2
private theorem n8133_0_0j3 : SpanFeatureComponent (atomOwner ⟨8133,by decide⟩) 133 (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8133_0_0v (by simp) n8133_0_0t3
private theorem n8133_0_0j5 : SpanFeatureComponent (atomOwner ⟨8133,by decide⟩) 133 (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8133_0_0v (by simp) n8133_0_0t5
private theorem n8133_0_0j6 : SpanFeatureComponent (atomOwner ⟨8133,by decide⟩) 133 (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8133_0_0v (fun _ => activeSpan133) n8133_0_0t6
private theorem n8133_0_0j7 : SpanFeatureComponent (atomOwner ⟨8133,by decide⟩) 133 (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8133_0_0v (by simp) n8133_0_0t7
private theorem n8133_0_0j8 : SpanFeatureComponent (atomOwner ⟨8133,by decide⟩) 133 (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8133_0_0v (by simp) n8133_0_0t8
private theorem n8133_0_0j9 : SpanFeatureComponent (atomOwner ⟨8133,by decide⟩) 133 (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8133_0_0v (by simp) n8133_0_0t9
private theorem n8133_0_0j4 : SpanFeatureComponent (atomOwner ⟨8133,by decide⟩) 133 (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8133_valid endpointValue8134_valid endpointPass8133_4
private theorem n8133_0_0j10 : SpanFeatureComponent (atomOwner ⟨8133,by decide⟩) 133 (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8133_valid endpointValue8134_valid endpointPass8133_10
theorem atomReplay8133 : Numerics.SpanFeatureBounds (atomOwner ⟨8133,by decide⟩) (atomSpan ⟨8133,by decide⟩) (atomLeft ⟨8133,by decide⟩) (atomRight ⟨8133,by decide⟩) := by
  have hs : atomSpan ⟨8133,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8133,by decide⟩ = (⟨3773272643,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8133,by decide⟩ = (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8133_0_0j0
  · exact n8133_0_0j1
  · exact n8133_0_0j2
  · exact n8133_0_0j3
  · exact n8133_0_0j4
  · exact n8133_0_0j5
  · exact n8133_0_0j6
  · exact n8133_0_0j7
  · exact n8133_0_0j8
  · exact n8133_0_0j9
  · exact n8133_0_0j10
private theorem n8134_0_0j0 : SpanFeatureComponent (atomOwner ⟨8134,by decide⟩) 133 (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) (⟨471671621,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8134_0_0v (by simp) n8134_0_0t0
private theorem n8134_0_0j1 : SpanFeatureComponent (atomOwner ⟨8134,by decide⟩) 133 (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) (⟨471671621,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8134_0_0v (by simp) n8134_0_0t1
private theorem n8134_0_0j2 : SpanFeatureComponent (atomOwner ⟨8134,by decide⟩) 133 (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) (⟨471671621,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8134_0_0v (by simp) n8134_0_0t2
private theorem n8134_0_0j3 : SpanFeatureComponent (atomOwner ⟨8134,by decide⟩) 133 (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) (⟨471671621,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8134_0_0v (by simp) n8134_0_0t3
private theorem n8134_0_0j5 : SpanFeatureComponent (atomOwner ⟨8134,by decide⟩) 133 (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) (⟨471671621,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8134_0_0v (by simp) n8134_0_0t5
private theorem n8134_0_0j6 : SpanFeatureComponent (atomOwner ⟨8134,by decide⟩) 133 (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) (⟨471671621,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8134_0_0v (fun _ => activeSpan133) n8134_0_0t6
private theorem n8134_0_0j7 : SpanFeatureComponent (atomOwner ⟨8134,by decide⟩) 133 (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) (⟨471671621,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8134_0_0v (by simp) n8134_0_0t7
private theorem n8134_0_0j8 : SpanFeatureComponent (atomOwner ⟨8134,by decide⟩) 133 (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) (⟨471671621,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8134_0_0v (by simp) n8134_0_0t8
private theorem n8134_0_0j9 : SpanFeatureComponent (atomOwner ⟨8134,by decide⟩) 133 (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) (⟨471671621,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8134_0_0v (by simp) n8134_0_0t9
private theorem n8134_0_0j4 : SpanFeatureComponent (atomOwner ⟨8134,by decide⟩) 133 (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) (⟨471671621,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8134_valid endpointValue8135_valid endpointPass8134_4
private theorem n8134_0_0j10 : SpanFeatureComponent (atomOwner ⟨8134,by decide⟩) 133 (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) (⟨471671621,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8134_valid endpointValue8135_valid endpointPass8134_10
theorem atomReplay8134 : Numerics.SpanFeatureBounds (atomOwner ⟨8134,by decide⟩) (atomSpan ⟨8134,by decide⟩) (atomLeft ⟨8134,by decide⟩) (atomRight ⟨8134,by decide⟩) := by
  have hs : atomSpan ⟨8134,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8134,by decide⟩ = (⟨1118021559,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8134,by decide⟩ = (⟨471671621,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8134_0_0j0
  · exact n8134_0_0j1
  · exact n8134_0_0j2
  · exact n8134_0_0j3
  · exact n8134_0_0j4
  · exact n8134_0_0j5
  · exact n8134_0_0j6
  · exact n8134_0_0j7
  · exact n8134_0_0j8
  · exact n8134_0_0j9
  · exact n8134_0_0j10
private theorem n8135_0_0j0 : SpanFeatureComponent (atomOwner ⟨8135,by decide⟩) 133 (⟨471671621,707788800,by decide,by decide⟩ : ℚ) (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8135_0_0v (by simp) n8135_0_0t0
private theorem n8135_0_0j1 : SpanFeatureComponent (atomOwner ⟨8135,by decide⟩) 133 (⟨471671621,707788800,by decide,by decide⟩ : ℚ) (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8135_0_0v (by simp) n8135_0_0t1
private theorem n8135_0_0j2 : SpanFeatureComponent (atomOwner ⟨8135,by decide⟩) 133 (⟨471671621,707788800,by decide,by decide⟩ : ℚ) (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8135_0_0v (by simp) n8135_0_0t2
private theorem n8135_0_0j3 : SpanFeatureComponent (atomOwner ⟨8135,by decide⟩) 133 (⟨471671621,707788800,by decide,by decide⟩ : ℚ) (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8135_0_0v (by simp) n8135_0_0t3
private theorem n8135_0_0j5 : SpanFeatureComponent (atomOwner ⟨8135,by decide⟩) 133 (⟨471671621,707788800,by decide,by decide⟩ : ℚ) (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8135_0_0v (by simp) n8135_0_0t5
private theorem n8135_0_0j6 : SpanFeatureComponent (atomOwner ⟨8135,by decide⟩) 133 (⟨471671621,707788800,by decide,by decide⟩ : ℚ) (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8135_0_0v (fun _ => activeSpan133) n8135_0_0t6
private theorem n8135_0_0j7 : SpanFeatureComponent (atomOwner ⟨8135,by decide⟩) 133 (⟨471671621,707788800,by decide,by decide⟩ : ℚ) (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8135_0_0v (by simp) n8135_0_0t7
private theorem n8135_0_0j8 : SpanFeatureComponent (atomOwner ⟨8135,by decide⟩) 133 (⟨471671621,707788800,by decide,by decide⟩ : ℚ) (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8135_0_0v (by simp) n8135_0_0t8
private theorem n8135_0_0j9 : SpanFeatureComponent (atomOwner ⟨8135,by decide⟩) 133 (⟨471671621,707788800,by decide,by decide⟩ : ℚ) (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8135_0_0v (by simp) n8135_0_0t9
private theorem n8135_0_0j4 : SpanFeatureComponent (atomOwner ⟨8135,by decide⟩) 133 (⟨471671621,707788800,by decide,by decide⟩ : ℚ) (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8135_valid endpointValue8136_valid endpointPass8135_4
private theorem n8135_0_0j10 : SpanFeatureComponent (atomOwner ⟨8135,by decide⟩) 133 (⟨471671621,707788800,by decide,by decide⟩ : ℚ) (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8135_valid endpointValue8136_valid endpointPass8135_10
theorem atomReplay8135 : Numerics.SpanFeatureBounds (atomOwner ⟨8135,by decide⟩) (atomSpan ⟨8135,by decide⟩) (atomLeft ⟨8135,by decide⟩) (atomRight ⟨8135,by decide⟩) := by
  have hs : atomSpan ⟨8135,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8135,by decide⟩ = (⟨471671621,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8135,by decide⟩ = (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8135_0_0j0
  · exact n8135_0_0j1
  · exact n8135_0_0j2
  · exact n8135_0_0j3
  · exact n8135_0_0j4
  · exact n8135_0_0j5
  · exact n8135_0_0j6
  · exact n8135_0_0j7
  · exact n8135_0_0j8
  · exact n8135_0_0j9
  · exact n8135_0_0j10
private theorem n8136_0_0j0 : SpanFeatureComponent (atomOwner ⟨8136,by decide⟩) 133 (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) (⟨139758283,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8136_0_0v (by simp) n8136_0_0t0
private theorem n8136_0_0j1 : SpanFeatureComponent (atomOwner ⟨8136,by decide⟩) 133 (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) (⟨139758283,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8136_0_0v (by simp) n8136_0_0t1
private theorem n8136_0_0j2 : SpanFeatureComponent (atomOwner ⟨8136,by decide⟩) 133 (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) (⟨139758283,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8136_0_0v (by simp) n8136_0_0t2
private theorem n8136_0_0j3 : SpanFeatureComponent (atomOwner ⟨8136,by decide⟩) 133 (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) (⟨139758283,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8136_0_0v (by simp) n8136_0_0t3
private theorem n8136_0_0j5 : SpanFeatureComponent (atomOwner ⟨8136,by decide⟩) 133 (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) (⟨139758283,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8136_0_0v (by simp) n8136_0_0t5
private theorem n8136_0_0j6 : SpanFeatureComponent (atomOwner ⟨8136,by decide⟩) 133 (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) (⟨139758283,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8136_0_0v (fun _ => activeSpan133) n8136_0_0t6
private theorem n8136_0_0j7 : SpanFeatureComponent (atomOwner ⟨8136,by decide⟩) 133 (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) (⟨139758283,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8136_0_0v (by simp) n8136_0_0t7
private theorem n8136_0_0j8 : SpanFeatureComponent (atomOwner ⟨8136,by decide⟩) 133 (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) (⟨139758283,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8136_0_0v (by simp) n8136_0_0t8
private theorem n8136_0_0j9 : SpanFeatureComponent (atomOwner ⟨8136,by decide⟩) 133 (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) (⟨139758283,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8136_0_0v (by simp) n8136_0_0t9
private theorem n8136_0_0j4 : SpanFeatureComponent (atomOwner ⟨8136,by decide⟩) 133 (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) (⟨139758283,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8136_valid endpointValue8137_valid endpointPass8136_4
private theorem n8136_0_0j10 : SpanFeatureComponent (atomOwner ⟨8136,by decide⟩) 133 (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) (⟨139758283,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8136_valid endpointValue8137_valid endpointPass8136_10
theorem atomReplay8136 : Numerics.SpanFeatureBounds (atomOwner ⟨8136,by decide⟩) (atomSpan ⟨8136,by decide⟩) (atomLeft ⟨8136,by decide⟩) (atomRight ⟨8136,by decide⟩) := by
  have hs : atomSpan ⟨8136,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8136,by decide⟩ = (⟨30187386091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8136,by decide⟩ = (⟨139758283,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8136_0_0j0
  · exact n8136_0_0j1
  · exact n8136_0_0j2
  · exact n8136_0_0j3
  · exact n8136_0_0j4
  · exact n8136_0_0j5
  · exact n8136_0_0j6
  · exact n8136_0_0j7
  · exact n8136_0_0j8
  · exact n8136_0_0j9
  · exact n8136_0_0j10
private theorem n8137_0_0j0 : SpanFeatureComponent (atomOwner ⟨8137,by decide⟩) 133 (⟨139758283,209715200,by decide,by decide⟩ : ℚ) (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8137_0_0v (by simp) n8137_0_0t0
private theorem n8137_0_0j1 : SpanFeatureComponent (atomOwner ⟨8137,by decide⟩) 133 (⟨139758283,209715200,by decide,by decide⟩ : ℚ) (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8137_0_0v (by simp) n8137_0_0t1
private theorem n8137_0_0j2 : SpanFeatureComponent (atomOwner ⟨8137,by decide⟩) 133 (⟨139758283,209715200,by decide,by decide⟩ : ℚ) (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8137_0_0v (by simp) n8137_0_0t2
private theorem n8137_0_0j3 : SpanFeatureComponent (atomOwner ⟨8137,by decide⟩) 133 (⟨139758283,209715200,by decide,by decide⟩ : ℚ) (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8137_0_0v (by simp) n8137_0_0t3
private theorem n8137_0_0j5 : SpanFeatureComponent (atomOwner ⟨8137,by decide⟩) 133 (⟨139758283,209715200,by decide,by decide⟩ : ℚ) (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8137_0_0v (by simp) n8137_0_0t5
private theorem n8137_0_0j6 : SpanFeatureComponent (atomOwner ⟨8137,by decide⟩) 133 (⟨139758283,209715200,by decide,by decide⟩ : ℚ) (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8137_0_0v (fun _ => activeSpan133) n8137_0_0t6
private theorem n8137_0_0j7 : SpanFeatureComponent (atomOwner ⟨8137,by decide⟩) 133 (⟨139758283,209715200,by decide,by decide⟩ : ℚ) (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8137_0_0v (by simp) n8137_0_0t7
private theorem n8137_0_0j8 : SpanFeatureComponent (atomOwner ⟨8137,by decide⟩) 133 (⟨139758283,209715200,by decide,by decide⟩ : ℚ) (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8137_0_0v (by simp) n8137_0_0t8
private theorem n8137_0_0j9 : SpanFeatureComponent (atomOwner ⟨8137,by decide⟩) 133 (⟨139758283,209715200,by decide,by decide⟩ : ℚ) (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8137_0_0v (by simp) n8137_0_0t9
private theorem n8137_0_0j4 : SpanFeatureComponent (atomOwner ⟨8137,by decide⟩) 133 (⟨139758283,209715200,by decide,by decide⟩ : ℚ) (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8137_valid endpointValue8138_valid endpointPass8137_4
private theorem n8137_0_0j10 : SpanFeatureComponent (atomOwner ⟨8137,by decide⟩) 133 (⟨139758283,209715200,by decide,by decide⟩ : ℚ) (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8137_valid endpointValue8138_valid endpointPass8137_10
theorem atomReplay8137 : Numerics.SpanFeatureBounds (atomOwner ⟨8137,by decide⟩) (atomSpan ⟨8137,by decide⟩) (atomLeft ⟨8137,by decide⟩) (atomRight ⟨8137,by decide⟩) := by
  have hs : atomSpan ⟨8137,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8137,by decide⟩ = (⟨139758283,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8137,by decide⟩ = (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8137_0_0j0
  · exact n8137_0_0j1
  · exact n8137_0_0j2
  · exact n8137_0_0j3
  · exact n8137_0_0j4
  · exact n8137_0_0j5
  · exact n8137_0_0j6
  · exact n8137_0_0j7
  · exact n8137_0_0j8
  · exact n8137_0_0j9
  · exact n8137_0_0j10
private theorem n8138_0_0j0 : SpanFeatureComponent (atomOwner ⟨8138,by decide⟩) 133 (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) (⟨7370263,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8138_0_0v (by simp) n8138_0_0t0
private theorem n8138_0_0j1 : SpanFeatureComponent (atomOwner ⟨8138,by decide⟩) 133 (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) (⟨7370263,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8138_0_0v (by simp) n8138_0_0t1
private theorem n8138_0_0j2 : SpanFeatureComponent (atomOwner ⟨8138,by decide⟩) 133 (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) (⟨7370263,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8138_0_0v (by simp) n8138_0_0t2
private theorem n8138_0_0j3 : SpanFeatureComponent (atomOwner ⟨8138,by decide⟩) 133 (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) (⟨7370263,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8138_0_0v (by simp) n8138_0_0t3
private theorem n8138_0_0j5 : SpanFeatureComponent (atomOwner ⟨8138,by decide⟩) 133 (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) (⟨7370263,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8138_0_0v (by simp) n8138_0_0t5
private theorem n8138_0_0j6 : SpanFeatureComponent (atomOwner ⟨8138,by decide⟩) 133 (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) (⟨7370263,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8138_0_0v (fun _ => activeSpan133) n8138_0_0t6
private theorem n8138_0_0j7 : SpanFeatureComponent (atomOwner ⟨8138,by decide⟩) 133 (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) (⟨7370263,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8138_0_0v (by simp) n8138_0_0t7
private theorem n8138_0_0j8 : SpanFeatureComponent (atomOwner ⟨8138,by decide⟩) 133 (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) (⟨7370263,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8138_0_0v (by simp) n8138_0_0t8
private theorem n8138_0_0j9 : SpanFeatureComponent (atomOwner ⟨8138,by decide⟩) 133 (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) (⟨7370263,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8138_0_0v (by simp) n8138_0_0t9
private theorem n8138_0_0j4 : SpanFeatureComponent (atomOwner ⟨8138,by decide⟩) 133 (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) (⟨7370263,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8138_valid endpointValue8139_valid endpointPass8138_4
private theorem n8138_0_0j10 : SpanFeatureComponent (atomOwner ⟨8138,by decide⟩) 133 (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) (⟨7370263,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8138_valid endpointValue8139_valid endpointPass8138_10
theorem atomReplay8138 : Numerics.SpanFeatureBounds (atomOwner ⟨8138,by decide⟩) (atomSpan ⟨8138,by decide⟩) (atomLeft ⟨8138,by decide⟩) (atomRight ⟨8138,by decide⟩) := by
  have hs : atomSpan ⟨8138,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8138,by decide⟩ = (⟨30188192849,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8138,by decide⟩ = (⟨7370263,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8138_0_0j0
  · exact n8138_0_0j1
  · exact n8138_0_0j2
  · exact n8138_0_0j3
  · exact n8138_0_0j4
  · exact n8138_0_0j5
  · exact n8138_0_0j6
  · exact n8138_0_0j7
  · exact n8138_0_0j8
  · exact n8138_0_0j9
  · exact n8138_0_0j10
private theorem n8139_0_0j0 : SpanFeatureComponent (atomOwner ⟨8139,by decide⟩) 133 (⟨7370263,11059200,by decide,by decide⟩ : ℚ) (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8139_0_0v (by simp) n8139_0_0t0
private theorem n8139_0_0j1 : SpanFeatureComponent (atomOwner ⟨8139,by decide⟩) 133 (⟨7370263,11059200,by decide,by decide⟩ : ℚ) (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8139_0_0v (by simp) n8139_0_0t1
private theorem n8139_0_0j2 : SpanFeatureComponent (atomOwner ⟨8139,by decide⟩) 133 (⟨7370263,11059200,by decide,by decide⟩ : ℚ) (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8139_0_0v (by simp) n8139_0_0t2
private theorem n8139_0_0j3 : SpanFeatureComponent (atomOwner ⟨8139,by decide⟩) 133 (⟨7370263,11059200,by decide,by decide⟩ : ℚ) (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8139_0_0v (by simp) n8139_0_0t3
private theorem n8139_0_0j5 : SpanFeatureComponent (atomOwner ⟨8139,by decide⟩) 133 (⟨7370263,11059200,by decide,by decide⟩ : ℚ) (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8139_0_0v (by simp) n8139_0_0t5
private theorem n8139_0_0j6 : SpanFeatureComponent (atomOwner ⟨8139,by decide⟩) 133 (⟨7370263,11059200,by decide,by decide⟩ : ℚ) (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8139_0_0v (fun _ => activeSpan133) n8139_0_0t6
private theorem n8139_0_0j7 : SpanFeatureComponent (atomOwner ⟨8139,by decide⟩) 133 (⟨7370263,11059200,by decide,by decide⟩ : ℚ) (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8139_0_0v (by simp) n8139_0_0t7
private theorem n8139_0_0j8 : SpanFeatureComponent (atomOwner ⟨8139,by decide⟩) 133 (⟨7370263,11059200,by decide,by decide⟩ : ℚ) (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8139_0_0v (by simp) n8139_0_0t8
private theorem n8139_0_0j9 : SpanFeatureComponent (atomOwner ⟨8139,by decide⟩) 133 (⟨7370263,11059200,by decide,by decide⟩ : ℚ) (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8139_0_0v (by simp) n8139_0_0t9
private theorem n8139_0_0j4 : SpanFeatureComponent (atomOwner ⟨8139,by decide⟩) 133 (⟨7370263,11059200,by decide,by decide⟩ : ℚ) (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8139_valid endpointValue8140_valid endpointPass8139_4
private theorem n8139_0_0j10 : SpanFeatureComponent (atomOwner ⟨8139,by decide⟩) 133 (⟨7370263,11059200,by decide,by decide⟩ : ℚ) (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8139_valid endpointValue8140_valid endpointPass8139_10
theorem atomReplay8139 : Numerics.SpanFeatureBounds (atomOwner ⟨8139,by decide⟩) (atomSpan ⟨8139,by decide⟩) (atomLeft ⟨8139,by decide⟩) (atomRight ⟨8139,by decide⟩) := by
  have hs : atomSpan ⟨8139,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8139,by decide⟩ = (⟨7370263,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8139,by decide⟩ = (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8139_0_0j0
  · exact n8139_0_0j1
  · exact n8139_0_0j2
  · exact n8139_0_0j3
  · exact n8139_0_0j4
  · exact n8139_0_0j5
  · exact n8139_0_0j6
  · exact n8139_0_0j7
  · exact n8139_0_0j8
  · exact n8139_0_0j9
  · exact n8139_0_0j10
private theorem n8140_0_0j0 : SpanFeatureComponent (atomOwner ⟨8140,by decide⟩) 133 (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8140_0_0v (by simp) n8140_0_0t0
private theorem n8140_0_0j1 : SpanFeatureComponent (atomOwner ⟨8140,by decide⟩) 133 (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8140_0_0v (by simp) n8140_0_0t1
private theorem n8140_0_0j2 : SpanFeatureComponent (atomOwner ⟨8140,by decide⟩) 133 (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8140_0_0v (by simp) n8140_0_0t2
private theorem n8140_0_0j3 : SpanFeatureComponent (atomOwner ⟨8140,by decide⟩) 133 (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8140_0_0v (by simp) n8140_0_0t3
private theorem n8140_0_0j5 : SpanFeatureComponent (atomOwner ⟨8140,by decide⟩) 133 (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8140_0_0v (by simp) n8140_0_0t5
private theorem n8140_0_0j6 : SpanFeatureComponent (atomOwner ⟨8140,by decide⟩) 133 (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8140_0_0v (fun _ => activeSpan133) n8140_0_0t6
private theorem n8140_0_0j7 : SpanFeatureComponent (atomOwner ⟨8140,by decide⟩) 133 (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8140_0_0v (by simp) n8140_0_0t7
private theorem n8140_0_0j8 : SpanFeatureComponent (atomOwner ⟨8140,by decide⟩) 133 (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8140_0_0v (by simp) n8140_0_0t8
private theorem n8140_0_0j9 : SpanFeatureComponent (atomOwner ⟨8140,by decide⟩) 133 (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8140_0_0v (by simp) n8140_0_0t9
private theorem n8140_0_0j4 : SpanFeatureComponent (atomOwner ⟨8140,by decide⟩) 133 (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8140_valid endpointValue8141_valid endpointPass8140_4
private theorem n8140_0_0j10 : SpanFeatureComponent (atomOwner ⟨8140,by decide⟩) 133 (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8140_valid endpointValue8141_valid endpointPass8140_10
theorem atomReplay8140 : Numerics.SpanFeatureBounds (atomOwner ⟨8140,by decide⟩) (atomSpan ⟨8140,by decide⟩) (atomLeft ⟨8140,by decide⟩) (atomRight ⟨8140,by decide⟩) := by
  have hs : atomSpan ⟨8140,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8140,by decide⟩ = (⟨1118111197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8140,by decide⟩ = (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8140_0_0j0
  · exact n8140_0_0j1
  · exact n8140_0_0j2
  · exact n8140_0_0j3
  · exact n8140_0_0j4
  · exact n8140_0_0j5
  · exact n8140_0_0j6
  · exact n8140_0_0j7
  · exact n8140_0_0j8
  · exact n8140_0_0j9
  · exact n8140_0_0j10
private theorem n8141_0_0j0 : SpanFeatureComponent (atomOwner ⟨8141,by decide⟩) 133 (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8141_0_0v (by simp) n8141_0_0t0
private theorem n8141_0_0j1 : SpanFeatureComponent (atomOwner ⟨8141,by decide⟩) 133 (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8141_0_0v (by simp) n8141_0_0t1
private theorem n8141_0_0j2 : SpanFeatureComponent (atomOwner ⟨8141,by decide⟩) 133 (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8141_0_0v (by simp) n8141_0_0t2
private theorem n8141_0_0j3 : SpanFeatureComponent (atomOwner ⟨8141,by decide⟩) 133 (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8141_0_0v (by simp) n8141_0_0t3
private theorem n8141_0_0j5 : SpanFeatureComponent (atomOwner ⟨8141,by decide⟩) 133 (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8141_0_0v (by simp) n8141_0_0t5
private theorem n8141_0_0j6 : SpanFeatureComponent (atomOwner ⟨8141,by decide⟩) 133 (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8141_0_0v (fun _ => activeSpan133) n8141_0_0t6
private theorem n8141_0_0j7 : SpanFeatureComponent (atomOwner ⟨8141,by decide⟩) 133 (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8141_0_0v (by simp) n8141_0_0t7
private theorem n8141_0_0j8 : SpanFeatureComponent (atomOwner ⟨8141,by decide⟩) 133 (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8141_0_0v (by simp) n8141_0_0t8
private theorem n8141_0_0j9 : SpanFeatureComponent (atomOwner ⟨8141,by decide⟩) 133 (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8141_0_0v (by simp) n8141_0_0t9
private theorem n8141_0_0j4 : SpanFeatureComponent (atomOwner ⟨8141,by decide⟩) 133 (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8141_valid endpointValue8142_valid endpointPass8141_4
private theorem n8141_0_0j10 : SpanFeatureComponent (atomOwner ⟨8141,by decide⟩) 133 (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8141_valid endpointValue8142_valid endpointPass8141_10
theorem atomReplay8141 : Numerics.SpanFeatureBounds (atomOwner ⟨8141,by decide⟩) (atomSpan ⟨8141,by decide⟩) (atomLeft ⟨8141,by decide⟩) (atomRight ⟨8141,by decide⟩) := by
  have hs : atomSpan ⟨8141,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8141,by decide⟩ = (⟨3773676007,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8141,by decide⟩ = (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8141_0_0j0
  · exact n8141_0_0j1
  · exact n8141_0_0j2
  · exact n8141_0_0j3
  · exact n8141_0_0j4
  · exact n8141_0_0j5
  · exact n8141_0_0j6
  · exact n8141_0_0j7
  · exact n8141_0_0j8
  · exact n8141_0_0j9
  · exact n8141_0_0j10
private theorem n8142_0_0j0 : SpanFeatureComponent (atomOwner ⟨8142,by decide⟩) 133 (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) (⟨17471193,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8142_0_0v (by simp) n8142_0_0t0
private theorem n8142_0_0j1 : SpanFeatureComponent (atomOwner ⟨8142,by decide⟩) 133 (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) (⟨17471193,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8142_0_0v (by simp) n8142_0_0t1
private theorem n8142_0_0j2 : SpanFeatureComponent (atomOwner ⟨8142,by decide⟩) 133 (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) (⟨17471193,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8142_0_0v (by simp) n8142_0_0t2
private theorem n8142_0_0j3 : SpanFeatureComponent (atomOwner ⟨8142,by decide⟩) 133 (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) (⟨17471193,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8142_0_0v (by simp) n8142_0_0t3
private theorem n8142_0_0j5 : SpanFeatureComponent (atomOwner ⟨8142,by decide⟩) 133 (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) (⟨17471193,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8142_0_0v (by simp) n8142_0_0t5
private theorem n8142_0_0j6 : SpanFeatureComponent (atomOwner ⟨8142,by decide⟩) 133 (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) (⟨17471193,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8142_0_0v (fun _ => activeSpan133) n8142_0_0t6
private theorem n8142_0_0j7 : SpanFeatureComponent (atomOwner ⟨8142,by decide⟩) 133 (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) (⟨17471193,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8142_0_0v (by simp) n8142_0_0t7
private theorem n8142_0_0j8 : SpanFeatureComponent (atomOwner ⟨8142,by decide⟩) 133 (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) (⟨17471193,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8142_0_0v (by simp) n8142_0_0t8
private theorem n8142_0_0j9 : SpanFeatureComponent (atomOwner ⟨8142,by decide⟩) 133 (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) (⟨17471193,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8142_0_0v (by simp) n8142_0_0t9
private theorem n8142_0_0j4 : SpanFeatureComponent (atomOwner ⟨8142,by decide⟩) 133 (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) (⟨17471193,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8142_valid endpointValue8143_valid endpointPass8142_4
private theorem n8142_0_0j10 : SpanFeatureComponent (atomOwner ⟨8142,by decide⟩) 133 (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) (⟨17471193,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8142_valid endpointValue8143_valid endpointPass8142_10
theorem atomReplay8142 : Numerics.SpanFeatureBounds (atomOwner ⟨8142,by decide⟩) (atomSpan ⟨8142,by decide⟩) (atomLeft ⟨8142,by decide⟩) (atomRight ⟨8142,by decide⟩) := by
  have hs : atomSpan ⟨8142,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8142,by decide⟩ = (⟨30189814453,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8142,by decide⟩ = (⟨17471193,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8142_0_0j0
  · exact n8142_0_0j1
  · exact n8142_0_0j2
  · exact n8142_0_0j3
  · exact n8142_0_0j4
  · exact n8142_0_0j5
  · exact n8142_0_0j6
  · exact n8142_0_0j7
  · exact n8142_0_0j8
  · exact n8142_0_0j9
  · exact n8142_0_0j10
private theorem n8143_0_0j0 : SpanFeatureComponent (atomOwner ⟨8143,by decide⟩) 133 (⟨17471193,26214400,by decide,by decide⟩ : ℚ) (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8143_0_0v (by simp) n8143_0_0t0
private theorem n8143_0_0j1 : SpanFeatureComponent (atomOwner ⟨8143,by decide⟩) 133 (⟨17471193,26214400,by decide,by decide⟩ : ℚ) (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8143_0_0v (by simp) n8143_0_0t1
private theorem n8143_0_0j2 : SpanFeatureComponent (atomOwner ⟨8143,by decide⟩) 133 (⟨17471193,26214400,by decide,by decide⟩ : ℚ) (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8143_0_0v (by simp) n8143_0_0t2
private theorem n8143_0_0j3 : SpanFeatureComponent (atomOwner ⟨8143,by decide⟩) 133 (⟨17471193,26214400,by decide,by decide⟩ : ℚ) (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8143_0_0v (by simp) n8143_0_0t3
private theorem n8143_0_0j5 : SpanFeatureComponent (atomOwner ⟨8143,by decide⟩) 133 (⟨17471193,26214400,by decide,by decide⟩ : ℚ) (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8143_0_0v (by simp) n8143_0_0t5
private theorem n8143_0_0j6 : SpanFeatureComponent (atomOwner ⟨8143,by decide⟩) 133 (⟨17471193,26214400,by decide,by decide⟩ : ℚ) (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8143_0_0v (fun _ => activeSpan133) n8143_0_0t6
private theorem n8143_0_0j7 : SpanFeatureComponent (atomOwner ⟨8143,by decide⟩) 133 (⟨17471193,26214400,by decide,by decide⟩ : ℚ) (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8143_0_0v (by simp) n8143_0_0t7
private theorem n8143_0_0j8 : SpanFeatureComponent (atomOwner ⟨8143,by decide⟩) 133 (⟨17471193,26214400,by decide,by decide⟩ : ℚ) (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8143_0_0v (by simp) n8143_0_0t8
private theorem n8143_0_0j9 : SpanFeatureComponent (atomOwner ⟨8143,by decide⟩) 133 (⟨17471193,26214400,by decide,by decide⟩ : ℚ) (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8143_0_0v (by simp) n8143_0_0t9
private theorem n8143_0_0j4 : SpanFeatureComponent (atomOwner ⟨8143,by decide⟩) 133 (⟨17471193,26214400,by decide,by decide⟩ : ℚ) (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8143_valid endpointValue8144_valid endpointPass8143_4
private theorem n8143_0_0j10 : SpanFeatureComponent (atomOwner ⟨8143,by decide⟩) 133 (⟨17471193,26214400,by decide,by decide⟩ : ℚ) (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8143_valid endpointValue8144_valid endpointPass8143_10
theorem atomReplay8143 : Numerics.SpanFeatureBounds (atomOwner ⟨8143,by decide⟩) (atomSpan ⟨8143,by decide⟩) (atomLeft ⟨8143,by decide⟩) (atomRight ⟨8143,by decide⟩) := by
  have hs : atomSpan ⟨8143,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8143,by decide⟩ = (⟨17471193,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8143,by decide⟩ = (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8143_0_0j0
  · exact n8143_0_0j1
  · exact n8143_0_0j2
  · exact n8143_0_0j3
  · exact n8143_0_0j4
  · exact n8143_0_0j5
  · exact n8143_0_0j6
  · exact n8143_0_0j7
  · exact n8143_0_0j8
  · exact n8143_0_0j9
  · exact n8143_0_0j10
private theorem n8144_0_0j0 : SpanFeatureComponent (atomOwner ⟨8144,by decide⟩) 133 (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8144_0_0v (by simp) n8144_0_0t0
private theorem n8144_0_0j1 : SpanFeatureComponent (atomOwner ⟨8144,by decide⟩) 133 (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8144_0_0v (by simp) n8144_0_0t1
private theorem n8144_0_0j2 : SpanFeatureComponent (atomOwner ⟨8144,by decide⟩) 133 (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8144_0_0v (by simp) n8144_0_0t2
private theorem n8144_0_0j3 : SpanFeatureComponent (atomOwner ⟨8144,by decide⟩) 133 (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8144_0_0v (by simp) n8144_0_0t3
private theorem n8144_0_0j5 : SpanFeatureComponent (atomOwner ⟨8144,by decide⟩) 133 (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8144_0_0v (by simp) n8144_0_0t5
private theorem n8144_0_0j6 : SpanFeatureComponent (atomOwner ⟨8144,by decide⟩) 133 (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8144_0_0v (fun _ => activeSpan133) n8144_0_0t6
private theorem n8144_0_0j7 : SpanFeatureComponent (atomOwner ⟨8144,by decide⟩) 133 (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8144_0_0v (by simp) n8144_0_0t7
private theorem n8144_0_0j8 : SpanFeatureComponent (atomOwner ⟨8144,by decide⟩) 133 (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8144_0_0v (by simp) n8144_0_0t8
private theorem n8144_0_0j9 : SpanFeatureComponent (atomOwner ⟨8144,by decide⟩) 133 (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8144_0_0v (by simp) n8144_0_0t9
private theorem n8144_0_0j4 : SpanFeatureComponent (atomOwner ⟨8144,by decide⟩) 133 (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8144_valid endpointValue8145_valid endpointPass8144_4
private theorem n8144_0_0j10 : SpanFeatureComponent (atomOwner ⟨8144,by decide⟩) 133 (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8144_valid endpointValue8145_valid endpointPass8144_10
theorem atomReplay8144 : Numerics.SpanFeatureBounds (atomOwner ⟨8144,by decide⟩) (atomSpan ⟨8144,by decide⟩) (atomLeft ⟨8144,by decide⟩) (atomRight ⟨8144,by decide⟩) := by
  have hs : atomSpan ⟨8144,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8144,by decide⟩ = (⟨30190629203,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8144,by decide⟩ = (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8144_0_0j0
  · exact n8144_0_0j1
  · exact n8144_0_0j2
  · exact n8144_0_0j3
  · exact n8144_0_0j4
  · exact n8144_0_0j5
  · exact n8144_0_0j6
  · exact n8144_0_0j7
  · exact n8144_0_0j8
  · exact n8144_0_0j9
  · exact n8144_0_0j10
private theorem n8145_0_0j0 : SpanFeatureComponent (atomOwner ⟨8145,by decide⟩) 133 (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8145_0_0v (by simp) n8145_0_0t0
private theorem n8145_0_0j1 : SpanFeatureComponent (atomOwner ⟨8145,by decide⟩) 133 (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8145_0_0v (by simp) n8145_0_0t1
private theorem n8145_0_0j2 : SpanFeatureComponent (atomOwner ⟨8145,by decide⟩) 133 (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8145_0_0v (by simp) n8145_0_0t2
private theorem n8145_0_0j3 : SpanFeatureComponent (atomOwner ⟨8145,by decide⟩) 133 (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8145_0_0v (by simp) n8145_0_0t3
private theorem n8145_0_0j5 : SpanFeatureComponent (atomOwner ⟨8145,by decide⟩) 133 (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8145_0_0v (by simp) n8145_0_0t5
private theorem n8145_0_0j6 : SpanFeatureComponent (atomOwner ⟨8145,by decide⟩) 133 (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8145_0_0v (fun _ => activeSpan133) n8145_0_0t6
private theorem n8145_0_0j7 : SpanFeatureComponent (atomOwner ⟨8145,by decide⟩) 133 (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8145_0_0v (by simp) n8145_0_0t7
private theorem n8145_0_0j8 : SpanFeatureComponent (atomOwner ⟨8145,by decide⟩) 133 (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8145_0_0v (by simp) n8145_0_0t8
private theorem n8145_0_0j9 : SpanFeatureComponent (atomOwner ⟨8145,by decide⟩) 133 (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8145_0_0v (by simp) n8145_0_0t9
private theorem n8145_0_0j4 : SpanFeatureComponent (atomOwner ⟨8145,by decide⟩) 133 (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8145_valid endpointValue8146_valid endpointPass8145_4
private theorem n8145_0_0j10 : SpanFeatureComponent (atomOwner ⟨8145,by decide⟩) 133 (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8145_valid endpointValue8146_valid endpointPass8145_10
theorem atomReplay8145 : Numerics.SpanFeatureBounds (atomOwner ⟨8145,by decide⟩) (atomSpan ⟨8145,by decide⟩) (atomLeft ⟨8145,by decide⟩) (atomRight ⟨8145,by decide⟩) := by
  have hs : atomSpan ⟨8145,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8145,by decide⟩ = (⟨3773879693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8145,by decide⟩ = (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8145_0_0j0
  · exact n8145_0_0j1
  · exact n8145_0_0j2
  · exact n8145_0_0j3
  · exact n8145_0_0j4
  · exact n8145_0_0j5
  · exact n8145_0_0j6
  · exact n8145_0_0j7
  · exact n8145_0_0j8
  · exact n8145_0_0j9
  · exact n8145_0_0j10
private theorem n8146_0_0j0 : SpanFeatureComponent (atomOwner ⟨8146,by decide⟩) 133 (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) (⟨58968469,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8146_0_0v (by simp) n8146_0_0t0
private theorem n8146_0_0j1 : SpanFeatureComponent (atomOwner ⟨8146,by decide⟩) 133 (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) (⟨58968469,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8146_0_0v (by simp) n8146_0_0t1
private theorem n8146_0_0j2 : SpanFeatureComponent (atomOwner ⟨8146,by decide⟩) 133 (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) (⟨58968469,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8146_0_0v (by simp) n8146_0_0t2
private theorem n8146_0_0j3 : SpanFeatureComponent (atomOwner ⟨8146,by decide⟩) 133 (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) (⟨58968469,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8146_0_0v (by simp) n8146_0_0t3
private theorem n8146_0_0j5 : SpanFeatureComponent (atomOwner ⟨8146,by decide⟩) 133 (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) (⟨58968469,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8146_0_0v (by simp) n8146_0_0t5
private theorem n8146_0_0j6 : SpanFeatureComponent (atomOwner ⟨8146,by decide⟩) 133 (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) (⟨58968469,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8146_0_0v (fun _ => activeSpan133) n8146_0_0t6
private theorem n8146_0_0j7 : SpanFeatureComponent (atomOwner ⟨8146,by decide⟩) 133 (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) (⟨58968469,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8146_0_0v (by simp) n8146_0_0t7
private theorem n8146_0_0j8 : SpanFeatureComponent (atomOwner ⟨8146,by decide⟩) 133 (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) (⟨58968469,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8146_0_0v (by simp) n8146_0_0t8
private theorem n8146_0_0j9 : SpanFeatureComponent (atomOwner ⟨8146,by decide⟩) 133 (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) (⟨58968469,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8146_0_0v (by simp) n8146_0_0t9
private theorem n8146_0_0j4 : SpanFeatureComponent (atomOwner ⟨8146,by decide⟩) 133 (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) (⟨58968469,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8146_valid endpointValue8147_valid endpointPass8146_4
private theorem n8146_0_0j10 : SpanFeatureComponent (atomOwner ⟨8146,by decide⟩) 133 (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) (⟨58968469,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8146_valid endpointValue8147_valid endpointPass8146_10
theorem atomReplay8146 : Numerics.SpanFeatureBounds (atomOwner ⟨8146,by decide⟩) (atomSpan ⟨8146,by decide⟩) (atomLeft ⟨8146,by decide⟩) (atomRight ⟨8146,by decide⟩) := by
  have hs : atomSpan ⟨8146,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8146,by decide⟩ = (⟨1118201723,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8146,by decide⟩ = (⟨58968469,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8146_0_0j0
  · exact n8146_0_0j1
  · exact n8146_0_0j2
  · exact n8146_0_0j3
  · exact n8146_0_0j4
  · exact n8146_0_0j5
  · exact n8146_0_0j6
  · exact n8146_0_0j7
  · exact n8146_0_0j8
  · exact n8146_0_0j9
  · exact n8146_0_0j10
private theorem n8147_0_0j0 : SpanFeatureComponent (atomOwner ⟨8147,by decide⟩) 133 (⟨58968469,88473600,by decide,by decide⟩ : ℚ) (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8147_0_0v (by simp) n8147_0_0t0
private theorem n8147_0_0j1 : SpanFeatureComponent (atomOwner ⟨8147,by decide⟩) 133 (⟨58968469,88473600,by decide,by decide⟩ : ℚ) (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8147_0_0v (by simp) n8147_0_0t1
private theorem n8147_0_0j2 : SpanFeatureComponent (atomOwner ⟨8147,by decide⟩) 133 (⟨58968469,88473600,by decide,by decide⟩ : ℚ) (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8147_0_0v (by simp) n8147_0_0t2
private theorem n8147_0_0j3 : SpanFeatureComponent (atomOwner ⟨8147,by decide⟩) 133 (⟨58968469,88473600,by decide,by decide⟩ : ℚ) (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8147_0_0v (by simp) n8147_0_0t3
private theorem n8147_0_0j5 : SpanFeatureComponent (atomOwner ⟨8147,by decide⟩) 133 (⟨58968469,88473600,by decide,by decide⟩ : ℚ) (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8147_0_0v (by simp) n8147_0_0t5
private theorem n8147_0_0j6 : SpanFeatureComponent (atomOwner ⟨8147,by decide⟩) 133 (⟨58968469,88473600,by decide,by decide⟩ : ℚ) (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8147_0_0v (fun _ => activeSpan133) n8147_0_0t6
private theorem n8147_0_0j7 : SpanFeatureComponent (atomOwner ⟨8147,by decide⟩) 133 (⟨58968469,88473600,by decide,by decide⟩ : ℚ) (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8147_0_0v (by simp) n8147_0_0t7
private theorem n8147_0_0j8 : SpanFeatureComponent (atomOwner ⟨8147,by decide⟩) 133 (⟨58968469,88473600,by decide,by decide⟩ : ℚ) (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8147_0_0v (by simp) n8147_0_0t8
private theorem n8147_0_0j9 : SpanFeatureComponent (atomOwner ⟨8147,by decide⟩) 133 (⟨58968469,88473600,by decide,by decide⟩ : ℚ) (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8147_0_0v (by simp) n8147_0_0t9
private theorem n8147_0_0j4 : SpanFeatureComponent (atomOwner ⟨8147,by decide⟩) 133 (⟨58968469,88473600,by decide,by decide⟩ : ℚ) (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8147_valid endpointValue8148_valid endpointPass8147_4
private theorem n8147_0_0j10 : SpanFeatureComponent (atomOwner ⟨8147,by decide⟩) 133 (⟨58968469,88473600,by decide,by decide⟩ : ℚ) (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8147_valid endpointValue8148_valid endpointPass8147_10
theorem atomReplay8147 : Numerics.SpanFeatureBounds (atomOwner ⟨8147,by decide⟩) (atomSpan ⟨8147,by decide⟩) (atomLeft ⟨8147,by decide⟩) (atomRight ⟨8147,by decide⟩) := by
  have hs : atomSpan ⟨8147,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8147,by decide⟩ = (⟨58968469,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8147,by decide⟩ = (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8147_0_0j0
  · exact n8147_0_0j1
  · exact n8147_0_0j2
  · exact n8147_0_0j3
  · exact n8147_0_0j4
  · exact n8147_0_0j5
  · exact n8147_0_0j6
  · exact n8147_0_0j7
  · exact n8147_0_0j8
  · exact n8147_0_0j9
  · exact n8147_0_0j10
private theorem n8148_0_0j0 : SpanFeatureComponent (atomOwner ⟨8148,by decide⟩) 133 (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) (⟨139780913,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8148_0_0v (by simp) n8148_0_0t0
private theorem n8148_0_0j1 : SpanFeatureComponent (atomOwner ⟨8148,by decide⟩) 133 (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) (⟨139780913,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8148_0_0v (by simp) n8148_0_0t1
private theorem n8148_0_0j2 : SpanFeatureComponent (atomOwner ⟨8148,by decide⟩) 133 (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) (⟨139780913,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8148_0_0v (by simp) n8148_0_0t2
private theorem n8148_0_0j3 : SpanFeatureComponent (atomOwner ⟨8148,by decide⟩) 133 (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) (⟨139780913,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8148_0_0v (by simp) n8148_0_0t3
private theorem n8148_0_0j5 : SpanFeatureComponent (atomOwner ⟨8148,by decide⟩) 133 (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) (⟨139780913,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8148_0_0v (by simp) n8148_0_0t5
private theorem n8148_0_0j6 : SpanFeatureComponent (atomOwner ⟨8148,by decide⟩) 133 (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) (⟨139780913,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8148_0_0v (fun _ => activeSpan133) n8148_0_0t6
private theorem n8148_0_0j7 : SpanFeatureComponent (atomOwner ⟨8148,by decide⟩) 133 (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) (⟨139780913,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8148_0_0v (by simp) n8148_0_0t7
private theorem n8148_0_0j8 : SpanFeatureComponent (atomOwner ⟨8148,by decide⟩) 133 (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) (⟨139780913,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8148_0_0v (by simp) n8148_0_0t8
private theorem n8148_0_0j9 : SpanFeatureComponent (atomOwner ⟨8148,by decide⟩) 133 (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) (⟨139780913,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8148_0_0v (by simp) n8148_0_0t9
private theorem n8148_0_0j4 : SpanFeatureComponent (atomOwner ⟨8148,by decide⟩) 133 (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) (⟨139780913,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8148_valid endpointValue8149_valid endpointPass8148_4
private theorem n8148_0_0j10 : SpanFeatureComponent (atomOwner ⟨8148,by decide⟩) 133 (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) (⟨139780913,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8148_valid endpointValue8149_valid endpointPass8148_10
theorem atomReplay8148 : Numerics.SpanFeatureBounds (atomOwner ⟨8148,by decide⟩) (atomSpan ⟨8148,by decide⟩) (atomLeft ⟨8148,by decide⟩) (atomRight ⟨8148,by decide⟩) := by
  have hs : atomSpan ⟨8148,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8148,by decide⟩ = (⟨30192266359,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8148,by decide⟩ = (⟨139780913,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8148_0_0j0
  · exact n8148_0_0j1
  · exact n8148_0_0j2
  · exact n8148_0_0j3
  · exact n8148_0_0j4
  · exact n8148_0_0j5
  · exact n8148_0_0j6
  · exact n8148_0_0j7
  · exact n8148_0_0j8
  · exact n8148_0_0j9
  · exact n8148_0_0j10
private theorem n8149_0_0j0 : SpanFeatureComponent (atomOwner ⟨8149,by decide⟩) 133 (⟨139780913,209715200,by decide,by decide⟩ : ℚ) (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8149_0_0v (by simp) n8149_0_0t0
private theorem n8149_0_0j1 : SpanFeatureComponent (atomOwner ⟨8149,by decide⟩) 133 (⟨139780913,209715200,by decide,by decide⟩ : ℚ) (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8149_0_0v (by simp) n8149_0_0t1
private theorem n8149_0_0j2 : SpanFeatureComponent (atomOwner ⟨8149,by decide⟩) 133 (⟨139780913,209715200,by decide,by decide⟩ : ℚ) (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8149_0_0v (by simp) n8149_0_0t2
private theorem n8149_0_0j3 : SpanFeatureComponent (atomOwner ⟨8149,by decide⟩) 133 (⟨139780913,209715200,by decide,by decide⟩ : ℚ) (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8149_0_0v (by simp) n8149_0_0t3
private theorem n8149_0_0j5 : SpanFeatureComponent (atomOwner ⟨8149,by decide⟩) 133 (⟨139780913,209715200,by decide,by decide⟩ : ℚ) (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8149_0_0v (by simp) n8149_0_0t5
private theorem n8149_0_0j6 : SpanFeatureComponent (atomOwner ⟨8149,by decide⟩) 133 (⟨139780913,209715200,by decide,by decide⟩ : ℚ) (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8149_0_0v (fun _ => activeSpan133) n8149_0_0t6
private theorem n8149_0_0j7 : SpanFeatureComponent (atomOwner ⟨8149,by decide⟩) 133 (⟨139780913,209715200,by decide,by decide⟩ : ℚ) (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8149_0_0v (by simp) n8149_0_0t7
private theorem n8149_0_0j8 : SpanFeatureComponent (atomOwner ⟨8149,by decide⟩) 133 (⟨139780913,209715200,by decide,by decide⟩ : ℚ) (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8149_0_0v (by simp) n8149_0_0t8
private theorem n8149_0_0j9 : SpanFeatureComponent (atomOwner ⟨8149,by decide⟩) 133 (⟨139780913,209715200,by decide,by decide⟩ : ℚ) (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8149_0_0v (by simp) n8149_0_0t9
private theorem n8149_0_0j4 : SpanFeatureComponent (atomOwner ⟨8149,by decide⟩) 133 (⟨139780913,209715200,by decide,by decide⟩ : ℚ) (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8149_valid endpointValue8150_valid endpointPass8149_4
private theorem n8149_0_0j10 : SpanFeatureComponent (atomOwner ⟨8149,by decide⟩) 133 (⟨139780913,209715200,by decide,by decide⟩ : ℚ) (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8149_valid endpointValue8150_valid endpointPass8149_10
theorem atomReplay8149 : Numerics.SpanFeatureBounds (atomOwner ⟨8149,by decide⟩) (atomSpan ⟨8149,by decide⟩) (atomLeft ⟨8149,by decide⟩) (atomRight ⟨8149,by decide⟩) := by
  have hs : atomSpan ⟨8149,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8149,by decide⟩ = (⟨139780913,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8149,by decide⟩ = (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8149_0_0j0
  · exact n8149_0_0j1
  · exact n8149_0_0j2
  · exact n8149_0_0j3
  · exact n8149_0_0j4
  · exact n8149_0_0j5
  · exact n8149_0_0j6
  · exact n8149_0_0j7
  · exact n8149_0_0j8
  · exact n8149_0_0j9
  · exact n8149_0_0j10
private theorem n8150_0_0j0 : SpanFeatureComponent (atomOwner ⟨8150,by decide⟩) 133 (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) (⟨471773449,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8150_0_0v (by simp) n8150_0_0t0
private theorem n8150_0_0j1 : SpanFeatureComponent (atomOwner ⟨8150,by decide⟩) 133 (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) (⟨471773449,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8150_0_0v (by simp) n8150_0_0t1
private theorem n8150_0_0j2 : SpanFeatureComponent (atomOwner ⟨8150,by decide⟩) 133 (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) (⟨471773449,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8150_0_0v (by simp) n8150_0_0t2
private theorem n8150_0_0j3 : SpanFeatureComponent (atomOwner ⟨8150,by decide⟩) 133 (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) (⟨471773449,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8150_0_0v (by simp) n8150_0_0t3
private theorem n8150_0_0j5 : SpanFeatureComponent (atomOwner ⟨8150,by decide⟩) 133 (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) (⟨471773449,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8150_0_0v (by simp) n8150_0_0t5
private theorem n8150_0_0j6 : SpanFeatureComponent (atomOwner ⟨8150,by decide⟩) 133 (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) (⟨471773449,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8150_0_0v (fun _ => activeSpan133) n8150_0_0t6
private theorem n8150_0_0j7 : SpanFeatureComponent (atomOwner ⟨8150,by decide⟩) 133 (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) (⟨471773449,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8150_0_0v (by simp) n8150_0_0t7
private theorem n8150_0_0j8 : SpanFeatureComponent (atomOwner ⟨8150,by decide⟩) 133 (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) (⟨471773449,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8150_0_0v (by simp) n8150_0_0t8
private theorem n8150_0_0j9 : SpanFeatureComponent (atomOwner ⟨8150,by decide⟩) 133 (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) (⟨471773449,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8150_0_0v (by simp) n8150_0_0t9
private theorem n8150_0_0j4 : SpanFeatureComponent (atomOwner ⟨8150,by decide⟩) 133 (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) (⟨471773449,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8150_valid endpointValue8151_valid endpointPass8150_4
private theorem n8150_0_0j10 : SpanFeatureComponent (atomOwner ⟨8150,by decide⟩) 133 (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) (⟨471773449,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8150_valid endpointValue8151_valid endpointPass8150_10
theorem atomReplay8150 : Numerics.SpanFeatureBounds (atomOwner ⟨8150,by decide⟩) (atomSpan ⟨8150,by decide⟩) (atomLeft ⟨8150,by decide⟩) (atomRight ⟨8150,by decide⟩) := by
  have hs : atomSpan ⟨8150,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8150,by decide⟩ = (⟨30193088669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8150,by decide⟩ = (⟨471773449,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8150_0_0j0
  · exact n8150_0_0j1
  · exact n8150_0_0j2
  · exact n8150_0_0j3
  · exact n8150_0_0j4
  · exact n8150_0_0j5
  · exact n8150_0_0j6
  · exact n8150_0_0j7
  · exact n8150_0_0j8
  · exact n8150_0_0j9
  · exact n8150_0_0j10
private theorem n8151_0_0j0 : SpanFeatureComponent (atomOwner ⟨8151,by decide⟩) 133 (⟨471773449,707788800,by decide,by decide⟩ : ℚ) (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8151_0_0v (by simp) n8151_0_0t0
private theorem n8151_0_0j1 : SpanFeatureComponent (atomOwner ⟨8151,by decide⟩) 133 (⟨471773449,707788800,by decide,by decide⟩ : ℚ) (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8151_0_0v (by simp) n8151_0_0t1
private theorem n8151_0_0j2 : SpanFeatureComponent (atomOwner ⟨8151,by decide⟩) 133 (⟨471773449,707788800,by decide,by decide⟩ : ℚ) (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8151_0_0v (by simp) n8151_0_0t2
private theorem n8151_0_0j3 : SpanFeatureComponent (atomOwner ⟨8151,by decide⟩) 133 (⟨471773449,707788800,by decide,by decide⟩ : ℚ) (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8151_0_0v (by simp) n8151_0_0t3
private theorem n8151_0_0j5 : SpanFeatureComponent (atomOwner ⟨8151,by decide⟩) 133 (⟨471773449,707788800,by decide,by decide⟩ : ℚ) (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8151_0_0v (by simp) n8151_0_0t5
private theorem n8151_0_0j6 : SpanFeatureComponent (atomOwner ⟨8151,by decide⟩) 133 (⟨471773449,707788800,by decide,by decide⟩ : ℚ) (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8151_0_0v (fun _ => activeSpan133) n8151_0_0t6
private theorem n8151_0_0j7 : SpanFeatureComponent (atomOwner ⟨8151,by decide⟩) 133 (⟨471773449,707788800,by decide,by decide⟩ : ℚ) (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8151_0_0v (by simp) n8151_0_0t7
private theorem n8151_0_0j8 : SpanFeatureComponent (atomOwner ⟨8151,by decide⟩) 133 (⟨471773449,707788800,by decide,by decide⟩ : ℚ) (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8151_0_0v (by simp) n8151_0_0t8
private theorem n8151_0_0j9 : SpanFeatureComponent (atomOwner ⟨8151,by decide⟩) 133 (⟨471773449,707788800,by decide,by decide⟩ : ℚ) (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8151_0_0v (by simp) n8151_0_0t9
private theorem n8151_0_0j4 : SpanFeatureComponent (atomOwner ⟨8151,by decide⟩) 133 (⟨471773449,707788800,by decide,by decide⟩ : ℚ) (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8151_valid endpointValue8152_valid endpointPass8151_4
private theorem n8151_0_0j10 : SpanFeatureComponent (atomOwner ⟨8151,by decide⟩) 133 (⟨471773449,707788800,by decide,by decide⟩ : ℚ) (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8151_valid endpointValue8152_valid endpointPass8151_10
theorem atomReplay8151 : Numerics.SpanFeatureBounds (atomOwner ⟨8151,by decide⟩) (atomSpan ⟨8151,by decide⟩) (atomLeft ⟨8151,by decide⟩) (atomRight ⟨8151,by decide⟩) := by
  have hs : atomSpan ⟨8151,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8151,by decide⟩ = (⟨471773449,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8151,by decide⟩ = (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8151_0_0j0
  · exact n8151_0_0j1
  · exact n8151_0_0j2
  · exact n8151_0_0j3
  · exact n8151_0_0j4
  · exact n8151_0_0j5
  · exact n8151_0_0j6
  · exact n8151_0_0j7
  · exact n8151_0_0j8
  · exact n8151_0_0j9
  · exact n8151_0_0j10
private theorem n8152_0_0j0 : SpanFeatureComponent (atomOwner ⟨8152,by decide⟩) 133 (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8152_0_0v (by simp) n8152_0_0t0
private theorem n8152_0_0j1 : SpanFeatureComponent (atomOwner ⟨8152,by decide⟩) 133 (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8152_0_0v (by simp) n8152_0_0t1
private theorem n8152_0_0j2 : SpanFeatureComponent (atomOwner ⟨8152,by decide⟩) 133 (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8152_0_0v (by simp) n8152_0_0t2
private theorem n8152_0_0j3 : SpanFeatureComponent (atomOwner ⟨8152,by decide⟩) 133 (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8152_0_0v (by simp) n8152_0_0t3
private theorem n8152_0_0j5 : SpanFeatureComponent (atomOwner ⟨8152,by decide⟩) 133 (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8152_0_0v (by simp) n8152_0_0t5
private theorem n8152_0_0j6 : SpanFeatureComponent (atomOwner ⟨8152,by decide⟩) 133 (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8152_0_0v (fun _ => activeSpan133) n8152_0_0t6
private theorem n8152_0_0j7 : SpanFeatureComponent (atomOwner ⟨8152,by decide⟩) 133 (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8152_0_0v (by simp) n8152_0_0t7
private theorem n8152_0_0j8 : SpanFeatureComponent (atomOwner ⟨8152,by decide⟩) 133 (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8152_0_0v (by simp) n8152_0_0t8
private theorem n8152_0_0j9 : SpanFeatureComponent (atomOwner ⟨8152,by decide⟩) 133 (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8152_0_0v (by simp) n8152_0_0t9
private theorem n8152_0_0j4 : SpanFeatureComponent (atomOwner ⟨8152,by decide⟩) 133 (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8152_valid endpointValue8153_valid endpointPass8152_4
private theorem n8152_0_0j10 : SpanFeatureComponent (atomOwner ⟨8152,by decide⟩) 133 (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8152_valid endpointValue8153_valid endpointPass8152_10
theorem atomReplay8152 : Numerics.SpanFeatureBounds (atomOwner ⟨8152,by decide⟩) (atomSpan ⟨8152,by decide⟩) (atomLeft ⟨8152,by decide⟩) (atomRight ⟨8152,by decide⟩) := by
  have hs : atomSpan ⟨8152,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8152,by decide⟩ = (⟨1118293089,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8152,by decide⟩ = (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8152_0_0j0
  · exact n8152_0_0j1
  · exact n8152_0_0j2
  · exact n8152_0_0j3
  · exact n8152_0_0j4
  · exact n8152_0_0j5
  · exact n8152_0_0j6
  · exact n8152_0_0j7
  · exact n8152_0_0j8
  · exact n8152_0_0j9
  · exact n8152_0_0j10
private theorem n8153_0_0j0 : SpanFeatureComponent (atomOwner ⟨8153,by decide⟩) 133 (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8153_0_0v (by simp) n8153_0_0t0
private theorem n8153_0_0j1 : SpanFeatureComponent (atomOwner ⟨8153,by decide⟩) 133 (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8153_0_0v (by simp) n8153_0_0t1
private theorem n8153_0_0j2 : SpanFeatureComponent (atomOwner ⟨8153,by decide⟩) 133 (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8153_0_0v (by simp) n8153_0_0t2
private theorem n8153_0_0j3 : SpanFeatureComponent (atomOwner ⟨8153,by decide⟩) 133 (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8153_0_0v (by simp) n8153_0_0t3
private theorem n8153_0_0j5 : SpanFeatureComponent (atomOwner ⟨8153,by decide⟩) 133 (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8153_0_0v (by simp) n8153_0_0t5
private theorem n8153_0_0j6 : SpanFeatureComponent (atomOwner ⟨8153,by decide⟩) 133 (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8153_0_0v (fun _ => activeSpan133) n8153_0_0t6
private theorem n8153_0_0j7 : SpanFeatureComponent (atomOwner ⟨8153,by decide⟩) 133 (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8153_0_0v (by simp) n8153_0_0t7
private theorem n8153_0_0j8 : SpanFeatureComponent (atomOwner ⟨8153,by decide⟩) 133 (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8153_0_0v (by simp) n8153_0_0t8
private theorem n8153_0_0j9 : SpanFeatureComponent (atomOwner ⟨8153,by decide⟩) 133 (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8153_0_0v (by simp) n8153_0_0t9
private theorem n8153_0_0j4 : SpanFeatureComponent (atomOwner ⟨8153,by decide⟩) 133 (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8153_valid endpointValue8154_valid endpointPass8153_4
private theorem n8153_0_0j10 : SpanFeatureComponent (atomOwner ⟨8153,by decide⟩) 133 (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8153_valid endpointValue8154_valid endpointPass8153_10
theorem atomReplay8153 : Numerics.SpanFeatureBounds (atomOwner ⟨8153,by decide⟩) (atomSpan ⟨8153,by decide⟩) (atomLeft ⟨8153,by decide⟩) (atomRight ⟨8153,by decide⟩) := by
  have hs : atomSpan ⟨8153,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8153,by decide⟩ = (⟨3774290833,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8153,by decide⟩ = (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8153_0_0j0
  · exact n8153_0_0j1
  · exact n8153_0_0j2
  · exact n8153_0_0j3
  · exact n8153_0_0j4
  · exact n8153_0_0j5
  · exact n8153_0_0j6
  · exact n8153_0_0j7
  · exact n8153_0_0j8
  · exact n8153_0_0j9
  · exact n8153_0_0j10
private theorem n8154_0_0j0 : SpanFeatureComponent (atomOwner ⟨8154,by decide⟩) 133 (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) (⟨34129,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8154_0_0v (by simp) n8154_0_0t0
private theorem n8154_0_0j1 : SpanFeatureComponent (atomOwner ⟨8154,by decide⟩) 133 (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) (⟨34129,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8154_0_0v (by simp) n8154_0_0t1
private theorem n8154_0_0j2 : SpanFeatureComponent (atomOwner ⟨8154,by decide⟩) 133 (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) (⟨34129,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8154_0_0v (by simp) n8154_0_0t2
private theorem n8154_0_0j3 : SpanFeatureComponent (atomOwner ⟨8154,by decide⟩) 133 (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) (⟨34129,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8154_0_0v (by simp) n8154_0_0t3
private theorem n8154_0_0j5 : SpanFeatureComponent (atomOwner ⟨8154,by decide⟩) 133 (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) (⟨34129,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8154_0_0v (by simp) n8154_0_0t5
private theorem n8154_0_0j6 : SpanFeatureComponent (atomOwner ⟨8154,by decide⟩) 133 (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) (⟨34129,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8154_0_0v (fun _ => activeSpan133) n8154_0_0t6
private theorem n8154_0_0j7 : SpanFeatureComponent (atomOwner ⟨8154,by decide⟩) 133 (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) (⟨34129,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8154_0_0v (by simp) n8154_0_0t7
private theorem n8154_0_0j8 : SpanFeatureComponent (atomOwner ⟨8154,by decide⟩) 133 (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) (⟨34129,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8154_0_0v (by simp) n8154_0_0t8
private theorem n8154_0_0j9 : SpanFeatureComponent (atomOwner ⟨8154,by decide⟩) 133 (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) (⟨34129,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8154_0_0v (by simp) n8154_0_0t9
private theorem n8154_0_0j4 : SpanFeatureComponent (atomOwner ⟨8154,by decide⟩) 133 (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) (⟨34129,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8154_valid endpointValue8155_valid endpointPass8154_4
private theorem n8154_0_0j10 : SpanFeatureComponent (atomOwner ⟨8154,by decide⟩) 133 (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) (⟨34129,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8154_valid endpointValue8155_valid endpointPass8154_10
theorem atomReplay8154 : Numerics.SpanFeatureBounds (atomOwner ⟨8154,by decide⟩) (atomSpan ⟨8154,by decide⟩) (atomLeft ⟨8154,by decide⟩) (atomRight ⟨8154,by decide⟩) := by
  have hs : atomSpan ⟨8154,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8154,by decide⟩ = (⟨30194740513,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8154,by decide⟩ = (⟨34129,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8154_0_0j0
  · exact n8154_0_0j1
  · exact n8154_0_0j2
  · exact n8154_0_0j3
  · exact n8154_0_0j4
  · exact n8154_0_0j5
  · exact n8154_0_0j6
  · exact n8154_0_0j7
  · exact n8154_0_0j8
  · exact n8154_0_0j9
  · exact n8154_0_0j10
private theorem n8155_0_0j0 : SpanFeatureComponent (atomOwner ⟨8155,by decide⟩) 133 (⟨34129,51200,by decide,by decide⟩ : ℚ) (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8155_0_0v (by simp) n8155_0_0t0
private theorem n8155_0_0j1 : SpanFeatureComponent (atomOwner ⟨8155,by decide⟩) 133 (⟨34129,51200,by decide,by decide⟩ : ℚ) (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8155_0_0v (by simp) n8155_0_0t1
private theorem n8155_0_0j2 : SpanFeatureComponent (atomOwner ⟨8155,by decide⟩) 133 (⟨34129,51200,by decide,by decide⟩ : ℚ) (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8155_0_0v (by simp) n8155_0_0t2
private theorem n8155_0_0j3 : SpanFeatureComponent (atomOwner ⟨8155,by decide⟩) 133 (⟨34129,51200,by decide,by decide⟩ : ℚ) (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8155_0_0v (by simp) n8155_0_0t3
private theorem n8155_0_0j5 : SpanFeatureComponent (atomOwner ⟨8155,by decide⟩) 133 (⟨34129,51200,by decide,by decide⟩ : ℚ) (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8155_0_0v (by simp) n8155_0_0t5
private theorem n8155_0_0j6 : SpanFeatureComponent (atomOwner ⟨8155,by decide⟩) 133 (⟨34129,51200,by decide,by decide⟩ : ℚ) (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8155_0_0v (fun _ => activeSpan133) n8155_0_0t6
private theorem n8155_0_0j7 : SpanFeatureComponent (atomOwner ⟨8155,by decide⟩) 133 (⟨34129,51200,by decide,by decide⟩ : ℚ) (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8155_0_0v (by simp) n8155_0_0t7
private theorem n8155_0_0j8 : SpanFeatureComponent (atomOwner ⟨8155,by decide⟩) 133 (⟨34129,51200,by decide,by decide⟩ : ℚ) (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8155_0_0v (by simp) n8155_0_0t8
private theorem n8155_0_0j9 : SpanFeatureComponent (atomOwner ⟨8155,by decide⟩) 133 (⟨34129,51200,by decide,by decide⟩ : ℚ) (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8155_0_0v (by simp) n8155_0_0t9
private theorem n8155_0_0j4 : SpanFeatureComponent (atomOwner ⟨8155,by decide⟩) 133 (⟨34129,51200,by decide,by decide⟩ : ℚ) (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8155_valid endpointValue8156_valid endpointPass8155_4
private theorem n8155_0_0j10 : SpanFeatureComponent (atomOwner ⟨8155,by decide⟩) 133 (⟨34129,51200,by decide,by decide⟩ : ℚ) (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8155_valid endpointValue8156_valid endpointPass8155_10
theorem atomReplay8155 : Numerics.SpanFeatureBounds (atomOwner ⟨8155,by decide⟩) (atomSpan ⟨8155,by decide⟩) (atomLeft ⟨8155,by decide⟩) (atomRight ⟨8155,by decide⟩) := by
  have hs : atomSpan ⟨8155,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8155,by decide⟩ = (⟨34129,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8155,by decide⟩ = (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8155_0_0j0
  · exact n8155_0_0j1
  · exact n8155_0_0j2
  · exact n8155_0_0j3
  · exact n8155_0_0j4
  · exact n8155_0_0j5
  · exact n8155_0_0j6
  · exact n8155_0_0j7
  · exact n8155_0_0j8
  · exact n8155_0_0j9
  · exact n8155_0_0j10
private theorem n8156_0_0j0 : SpanFeatureComponent (atomOwner ⟨8156,by decide⟩) 133 (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8156_0_0v (by simp) n8156_0_0t0
private theorem n8156_0_0j1 : SpanFeatureComponent (atomOwner ⟨8156,by decide⟩) 133 (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8156_0_0v (by simp) n8156_0_0t1
private theorem n8156_0_0j2 : SpanFeatureComponent (atomOwner ⟨8156,by decide⟩) 133 (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8156_0_0v (by simp) n8156_0_0t2
private theorem n8156_0_0j3 : SpanFeatureComponent (atomOwner ⟨8156,by decide⟩) 133 (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8156_0_0v (by simp) n8156_0_0t3
private theorem n8156_0_0j5 : SpanFeatureComponent (atomOwner ⟨8156,by decide⟩) 133 (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8156_0_0v (by simp) n8156_0_0t5
private theorem n8156_0_0j6 : SpanFeatureComponent (atomOwner ⟨8156,by decide⟩) 133 (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8156_0_0v (fun _ => activeSpan133) n8156_0_0t6
private theorem n8156_0_0j7 : SpanFeatureComponent (atomOwner ⟨8156,by decide⟩) 133 (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8156_0_0v (by simp) n8156_0_0t7
private theorem n8156_0_0j8 : SpanFeatureComponent (atomOwner ⟨8156,by decide⟩) 133 (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8156_0_0v (by simp) n8156_0_0t8
private theorem n8156_0_0j9 : SpanFeatureComponent (atomOwner ⟨8156,by decide⟩) 133 (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8156_0_0v (by simp) n8156_0_0t9
private theorem n8156_0_0j4 : SpanFeatureComponent (atomOwner ⟨8156,by decide⟩) 133 (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8156_valid endpointValue8157_valid endpointPass8156_4
private theorem n8156_0_0j10 : SpanFeatureComponent (atomOwner ⟨8156,by decide⟩) 133 (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8156_valid endpointValue8157_valid endpointPass8156_10
theorem atomReplay8156 : Numerics.SpanFeatureBounds (atomOwner ⟨8156,by decide⟩) (atomSpan ⟨8156,by decide⟩) (atomLeft ⟨8156,by decide⟩) (atomRight ⟨8156,by decide⟩) := by
  have hs : atomSpan ⟨8156,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8156,by decide⟩ = (⟨30195569951,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8156,by decide⟩ = (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8156_0_0j0
  · exact n8156_0_0j1
  · exact n8156_0_0j2
  · exact n8156_0_0j3
  · exact n8156_0_0j4
  · exact n8156_0_0j5
  · exact n8156_0_0j6
  · exact n8156_0_0j7
  · exact n8156_0_0j8
  · exact n8156_0_0j9
  · exact n8156_0_0j10
private theorem n8157_0_0j0 : SpanFeatureComponent (atomOwner ⟨8157,by decide⟩) 133 (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8157_0_0v (by simp) n8157_0_0t0
private theorem n8157_0_0j1 : SpanFeatureComponent (atomOwner ⟨8157,by decide⟩) 133 (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8157_0_0v (by simp) n8157_0_0t1
private theorem n8157_0_0j2 : SpanFeatureComponent (atomOwner ⟨8157,by decide⟩) 133 (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8157_0_0v (by simp) n8157_0_0t2
private theorem n8157_0_0j3 : SpanFeatureComponent (atomOwner ⟨8157,by decide⟩) 133 (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8157_0_0v (by simp) n8157_0_0t3
private theorem n8157_0_0j5 : SpanFeatureComponent (atomOwner ⟨8157,by decide⟩) 133 (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8157_0_0v (by simp) n8157_0_0t5
private theorem n8157_0_0j6 : SpanFeatureComponent (atomOwner ⟨8157,by decide⟩) 133 (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8157_0_0v (fun _ => activeSpan133) n8157_0_0t6
private theorem n8157_0_0j7 : SpanFeatureComponent (atomOwner ⟨8157,by decide⟩) 133 (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8157_0_0v (by simp) n8157_0_0t7
private theorem n8157_0_0j8 : SpanFeatureComponent (atomOwner ⟨8157,by decide⟩) 133 (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8157_0_0v (by simp) n8157_0_0t8
private theorem n8157_0_0j9 : SpanFeatureComponent (atomOwner ⟨8157,by decide⟩) 133 (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8157_0_0v (by simp) n8157_0_0t9
private theorem n8157_0_0j4 : SpanFeatureComponent (atomOwner ⟨8157,by decide⟩) 133 (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8157_valid endpointValue8158_valid endpointPass8157_4
private theorem n8157_0_0j10 : SpanFeatureComponent (atomOwner ⟨8157,by decide⟩) 133 (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8157_valid endpointValue8158_valid endpointPass8157_10
theorem atomReplay8157 : Numerics.SpanFeatureBounds (atomOwner ⟨8157,by decide⟩) (atomSpan ⟨8157,by decide⟩) (atomLeft ⟨8157,by decide⟩) (atomRight ⟨8157,by decide⟩) := by
  have hs : atomSpan ⟨8157,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8157,by decide⟩ = (⟨3774498191,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8157,by decide⟩ = (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8157_0_0j0
  · exact n8157_0_0j1
  · exact n8157_0_0j2
  · exact n8157_0_0j3
  · exact n8157_0_0j4
  · exact n8157_0_0j5
  · exact n8157_0_0j6
  · exact n8157_0_0j7
  · exact n8157_0_0j8
  · exact n8157_0_0j9
  · exact n8157_0_0j10
private theorem n8158_0_0j0 : SpanFeatureComponent (atomOwner ⟨8158,by decide⟩) 133 (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) (⟨471825287,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8158_0_0v (by simp) n8158_0_0t0
private theorem n8158_0_0j1 : SpanFeatureComponent (atomOwner ⟨8158,by decide⟩) 133 (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) (⟨471825287,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8158_0_0v (by simp) n8158_0_0t1
private theorem n8158_0_0j2 : SpanFeatureComponent (atomOwner ⟨8158,by decide⟩) 133 (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) (⟨471825287,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8158_0_0v (by simp) n8158_0_0t2
private theorem n8158_0_0j3 : SpanFeatureComponent (atomOwner ⟨8158,by decide⟩) 133 (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) (⟨471825287,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8158_0_0v (by simp) n8158_0_0t3
private theorem n8158_0_0j5 : SpanFeatureComponent (atomOwner ⟨8158,by decide⟩) 133 (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) (⟨471825287,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8158_0_0v (by simp) n8158_0_0t5
private theorem n8158_0_0j6 : SpanFeatureComponent (atomOwner ⟨8158,by decide⟩) 133 (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) (⟨471825287,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8158_0_0v (fun _ => activeSpan133) n8158_0_0t6
private theorem n8158_0_0j7 : SpanFeatureComponent (atomOwner ⟨8158,by decide⟩) 133 (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) (⟨471825287,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8158_0_0v (by simp) n8158_0_0t7
private theorem n8158_0_0j8 : SpanFeatureComponent (atomOwner ⟨8158,by decide⟩) 133 (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) (⟨471825287,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8158_0_0v (by simp) n8158_0_0t8
private theorem n8158_0_0j9 : SpanFeatureComponent (atomOwner ⟨8158,by decide⟩) 133 (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) (⟨471825287,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8158_0_0v (by simp) n8158_0_0t9
private theorem n8158_0_0j4 : SpanFeatureComponent (atomOwner ⟨8158,by decide⟩) 133 (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) (⟨471825287,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8158_valid endpointValue8159_valid endpointPass8158_4
private theorem n8158_0_0j10 : SpanFeatureComponent (atomOwner ⟨8158,by decide⟩) 133 (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) (⟨471825287,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8158_valid endpointValue8159_valid endpointPass8158_10
theorem atomReplay8158 : Numerics.SpanFeatureBounds (atomOwner ⟨8158,by decide⟩) (atomSpan ⟨8158,by decide⟩) (atomLeft ⟨8158,by decide⟩) (atomRight ⟨8158,by decide⟩) := by
  have hs : atomSpan ⟨8158,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8158,by decide⟩ = (⟨1118385247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8158,by decide⟩ = (⟨471825287,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8158_0_0j0
  · exact n8158_0_0j1
  · exact n8158_0_0j2
  · exact n8158_0_0j3
  · exact n8158_0_0j4
  · exact n8158_0_0j5
  · exact n8158_0_0j6
  · exact n8158_0_0j7
  · exact n8158_0_0j8
  · exact n8158_0_0j9
  · exact n8158_0_0j10
private theorem n8159_0_0j0 : SpanFeatureComponent (atomOwner ⟨8159,by decide⟩) 133 (⟨471825287,707788800,by decide,by decide⟩ : ℚ) (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8159_0_0v (by simp) n8159_0_0t0
private theorem n8159_0_0j1 : SpanFeatureComponent (atomOwner ⟨8159,by decide⟩) 133 (⟨471825287,707788800,by decide,by decide⟩ : ℚ) (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8159_0_0v (by simp) n8159_0_0t1
private theorem n8159_0_0j2 : SpanFeatureComponent (atomOwner ⟨8159,by decide⟩) 133 (⟨471825287,707788800,by decide,by decide⟩ : ℚ) (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8159_0_0v (by simp) n8159_0_0t2
private theorem n8159_0_0j3 : SpanFeatureComponent (atomOwner ⟨8159,by decide⟩) 133 (⟨471825287,707788800,by decide,by decide⟩ : ℚ) (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8159_0_0v (by simp) n8159_0_0t3
private theorem n8159_0_0j5 : SpanFeatureComponent (atomOwner ⟨8159,by decide⟩) 133 (⟨471825287,707788800,by decide,by decide⟩ : ℚ) (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8159_0_0v (by simp) n8159_0_0t5
private theorem n8159_0_0j6 : SpanFeatureComponent (atomOwner ⟨8159,by decide⟩) 133 (⟨471825287,707788800,by decide,by decide⟩ : ℚ) (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8159_0_0v (fun _ => activeSpan133) n8159_0_0t6
private theorem n8159_0_0j7 : SpanFeatureComponent (atomOwner ⟨8159,by decide⟩) 133 (⟨471825287,707788800,by decide,by decide⟩ : ℚ) (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8159_0_0v (by simp) n8159_0_0t7
private theorem n8159_0_0j8 : SpanFeatureComponent (atomOwner ⟨8159,by decide⟩) 133 (⟨471825287,707788800,by decide,by decide⟩ : ℚ) (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8159_0_0v (by simp) n8159_0_0t8
private theorem n8159_0_0j9 : SpanFeatureComponent (atomOwner ⟨8159,by decide⟩) 133 (⟨471825287,707788800,by decide,by decide⟩ : ℚ) (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8159_0_0v (by simp) n8159_0_0t9
private theorem n8159_0_0j4 : SpanFeatureComponent (atomOwner ⟨8159,by decide⟩) 133 (⟨471825287,707788800,by decide,by decide⟩ : ℚ) (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8159_valid endpointValue8160_valid endpointPass8159_4
private theorem n8159_0_0j10 : SpanFeatureComponent (atomOwner ⟨8159,by decide⟩) 133 (⟨471825287,707788800,by decide,by decide⟩ : ℚ) (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8159_valid endpointValue8160_valid endpointPass8159_10
theorem atomReplay8159 : Numerics.SpanFeatureBounds (atomOwner ⟨8159,by decide⟩) (atomSpan ⟨8159,by decide⟩) (atomLeft ⟨8159,by decide⟩) (atomRight ⟨8159,by decide⟩) := by
  have hs : atomSpan ⟨8159,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8159,by decide⟩ = (⟨471825287,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8159,by decide⟩ = (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8159_0_0j0
  · exact n8159_0_0j1
  · exact n8159_0_0j2
  · exact n8159_0_0j3
  · exact n8159_0_0j4
  · exact n8159_0_0j5
  · exact n8159_0_0j6
  · exact n8159_0_0j7
  · exact n8159_0_0j8
  · exact n8159_0_0j9
  · exact n8159_0_0j10

theorem replayPart254 : CoversIndices AtomReplayed 8128 8160 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8128 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8128
  · intro h
    exact atomReplay8129
  · intro h
    exact atomReplay8130
  · intro h
    exact atomReplay8131
  · intro h
    exact atomReplay8132
  · intro h
    exact atomReplay8133
  · intro h
    exact atomReplay8134
  · intro h
    exact atomReplay8135
  · intro h
    exact atomReplay8136
  · intro h
    exact atomReplay8137
  · intro h
    exact atomReplay8138
  · intro h
    exact atomReplay8139
  · intro h
    exact atomReplay8140
  · intro h
    exact atomReplay8141
  · intro h
    exact atomReplay8142
  · intro h
    exact atomReplay8143
  · intro h
    exact atomReplay8144
  · intro h
    exact atomReplay8145
  · intro h
    exact atomReplay8146
  · intro h
    exact atomReplay8147
  · intro h
    exact atomReplay8148
  · intro h
    exact atomReplay8149
  · intro h
    exact atomReplay8150
  · intro h
    exact atomReplay8151
  · intro h
    exact atomReplay8152
  · intro h
    exact atomReplay8153
  · intro h
    exact atomReplay8154
  · intro h
    exact atomReplay8155
  · intro h
    exact atomReplay8156
  · intro h
    exact atomReplay8157
  · intro h
    exact atomReplay8158
  · intro h
    exact atomReplay8159
end Frankl.CertificateFeature
