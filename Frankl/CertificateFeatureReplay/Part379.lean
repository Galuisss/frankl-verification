import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part379
import Frankl.CertificateFeatureReplay.Part377
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12128_0_0j0 : SpanFeatureComponent (atomOwner ⟨12128,by decide⟩) 140 (⟨147637021,209715200,by decide,by decide⟩ : ℚ) (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12128_0_0v (by simp) n12128_0_0t0
private theorem n12128_0_0j1 : SpanFeatureComponent (atomOwner ⟨12128,by decide⟩) 140 (⟨147637021,209715200,by decide,by decide⟩ : ℚ) (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12128_0_0v (by simp) n12128_0_0t1
private theorem n12128_0_0j2 : SpanFeatureComponent (atomOwner ⟨12128,by decide⟩) 140 (⟨147637021,209715200,by decide,by decide⟩ : ℚ) (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12128_0_0v (by simp) n12128_0_0t2
private theorem n12128_0_0j3 : SpanFeatureComponent (atomOwner ⟨12128,by decide⟩) 140 (⟨147637021,209715200,by decide,by decide⟩ : ℚ) (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12128_0_0v (by simp) n12128_0_0t3
private theorem n12128_0_0j5 : SpanFeatureComponent (atomOwner ⟨12128,by decide⟩) 140 (⟨147637021,209715200,by decide,by decide⟩ : ℚ) (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12128_0_0v (by simp) n12128_0_0t5
private theorem n12128_0_0j6 : SpanFeatureComponent (atomOwner ⟨12128,by decide⟩) 140 (⟨147637021,209715200,by decide,by decide⟩ : ℚ) (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12128_0_0v (fun _ => activeSpan140) n12128_0_0t6
private theorem n12128_0_0j7 : SpanFeatureComponent (atomOwner ⟨12128,by decide⟩) 140 (⟨147637021,209715200,by decide,by decide⟩ : ℚ) (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12128_0_0v (by simp) n12128_0_0t7
private theorem n12128_0_0j8 : SpanFeatureComponent (atomOwner ⟨12128,by decide⟩) 140 (⟨147637021,209715200,by decide,by decide⟩ : ℚ) (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12128_0_0v (by simp) n12128_0_0t8
private theorem n12128_0_0j9 : SpanFeatureComponent (atomOwner ⟨12128,by decide⟩) 140 (⟨147637021,209715200,by decide,by decide⟩ : ℚ) (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12128_0_0v (by simp) n12128_0_0t9
private theorem n12128_0_0j4 : SpanFeatureComponent (atomOwner ⟨12128,by decide⟩) 140 (⟨147637021,209715200,by decide,by decide⟩ : ℚ) (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12128_valid endpointValue12129_valid endpointPass12128_4
private theorem n12128_0_0j10 : SpanFeatureComponent (atomOwner ⟨12128,by decide⟩) 140 (⟨147637021,209715200,by decide,by decide⟩ : ℚ) (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12128_valid endpointValue12129_valid endpointPass12128_10
theorem atomReplay12128 : Numerics.SpanFeatureBounds (atomOwner ⟨12128,by decide⟩) (atomSpan ⟨12128,by decide⟩) (atomLeft ⟨12128,by decide⟩) (atomRight ⟨12128,by decide⟩) := by
  have hs : atomSpan ⟨12128,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12128,by decide⟩ = (⟨147637021,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12128,by decide⟩ = (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12128_0_0j0
  · exact n12128_0_0j1
  · exact n12128_0_0j2
  · exact n12128_0_0j3
  · exact n12128_0_0j4
  · exact n12128_0_0j5
  · exact n12128_0_0j6
  · exact n12128_0_0j7
  · exact n12128_0_0j8
  · exact n12128_0_0j9
  · exact n12128_0_0j10
private theorem n12129_0_0j0 : SpanFeatureComponent (atomOwner ⟨12129,by decide⟩) 140 (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) (⟨498286279,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12129_0_0v (by simp) n12129_0_0t0
private theorem n12129_0_0j1 : SpanFeatureComponent (atomOwner ⟨12129,by decide⟩) 140 (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) (⟨498286279,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12129_0_0v (by simp) n12129_0_0t1
private theorem n12129_0_0j2 : SpanFeatureComponent (atomOwner ⟨12129,by decide⟩) 140 (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) (⟨498286279,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12129_0_0v (by simp) n12129_0_0t2
private theorem n12129_0_0j3 : SpanFeatureComponent (atomOwner ⟨12129,by decide⟩) 140 (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) (⟨498286279,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12129_0_0v (by simp) n12129_0_0t3
private theorem n12129_0_0j5 : SpanFeatureComponent (atomOwner ⟨12129,by decide⟩) 140 (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) (⟨498286279,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12129_0_0v (by simp) n12129_0_0t5
private theorem n12129_0_0j6 : SpanFeatureComponent (atomOwner ⟨12129,by decide⟩) 140 (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) (⟨498286279,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12129_0_0v (fun _ => activeSpan140) n12129_0_0t6
private theorem n12129_0_0j7 : SpanFeatureComponent (atomOwner ⟨12129,by decide⟩) 140 (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) (⟨498286279,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12129_0_0v (by simp) n12129_0_0t7
private theorem n12129_0_0j8 : SpanFeatureComponent (atomOwner ⟨12129,by decide⟩) 140 (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) (⟨498286279,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12129_0_0v (by simp) n12129_0_0t8
private theorem n12129_0_0j9 : SpanFeatureComponent (atomOwner ⟨12129,by decide⟩) 140 (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) (⟨498286279,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12129_0_0v (by simp) n12129_0_0t9
private theorem n12129_0_0j4 : SpanFeatureComponent (atomOwner ⟨12129,by decide⟩) 140 (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) (⟨498286279,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12129_valid endpointValue12130_valid endpointPass12129_4
private theorem n12129_0_0j10 : SpanFeatureComponent (atomOwner ⟨12129,by decide⟩) 140 (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) (⟨498286279,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12129_valid endpointValue12130_valid endpointPass12129_10
theorem atomReplay12129 : Numerics.SpanFeatureBounds (atomOwner ⟨12129,by decide⟩) (atomSpan ⟨12129,by decide⟩) (atomLeft ⟨12129,by decide⟩) (atomRight ⟨12129,by decide⟩) := by
  have hs : atomSpan ⟨12129,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12129,by decide⟩ = (⟨6377991937,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12129,by decide⟩ = (⟨498286279,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12129_0_0j0
  · exact n12129_0_0j1
  · exact n12129_0_0j2
  · exact n12129_0_0j3
  · exact n12129_0_0j4
  · exact n12129_0_0j5
  · exact n12129_0_0j6
  · exact n12129_0_0j7
  · exact n12129_0_0j8
  · exact n12129_0_0j9
  · exact n12129_0_0j10
private theorem n12130_0_0j0 : SpanFeatureComponent (atomOwner ⟨12130,by decide⟩) 140 (⟨498286279,707788800,by decide,by decide⟩ : ℚ) (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12130_0_0v (by simp) n12130_0_0t0
private theorem n12130_0_0j1 : SpanFeatureComponent (atomOwner ⟨12130,by decide⟩) 140 (⟨498286279,707788800,by decide,by decide⟩ : ℚ) (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12130_0_0v (by simp) n12130_0_0t1
private theorem n12130_0_0j2 : SpanFeatureComponent (atomOwner ⟨12130,by decide⟩) 140 (⟨498286279,707788800,by decide,by decide⟩ : ℚ) (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12130_0_0v (by simp) n12130_0_0t2
private theorem n12130_0_0j3 : SpanFeatureComponent (atomOwner ⟨12130,by decide⟩) 140 (⟨498286279,707788800,by decide,by decide⟩ : ℚ) (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12130_0_0v (by simp) n12130_0_0t3
private theorem n12130_0_0j5 : SpanFeatureComponent (atomOwner ⟨12130,by decide⟩) 140 (⟨498286279,707788800,by decide,by decide⟩ : ℚ) (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12130_0_0v (by simp) n12130_0_0t5
private theorem n12130_0_0j6 : SpanFeatureComponent (atomOwner ⟨12130,by decide⟩) 140 (⟨498286279,707788800,by decide,by decide⟩ : ℚ) (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12130_0_0v (fun _ => activeSpan140) n12130_0_0t6
private theorem n12130_0_0j7 : SpanFeatureComponent (atomOwner ⟨12130,by decide⟩) 140 (⟨498286279,707788800,by decide,by decide⟩ : ℚ) (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12130_0_0v (by simp) n12130_0_0t7
private theorem n12130_0_0j8 : SpanFeatureComponent (atomOwner ⟨12130,by decide⟩) 140 (⟨498286279,707788800,by decide,by decide⟩ : ℚ) (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12130_0_0v (by simp) n12130_0_0t8
private theorem n12130_0_0j9 : SpanFeatureComponent (atomOwner ⟨12130,by decide⟩) 140 (⟨498286279,707788800,by decide,by decide⟩ : ℚ) (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12130_0_0v (by simp) n12130_0_0t9
private theorem n12130_0_0j4 : SpanFeatureComponent (atomOwner ⟨12130,by decide⟩) 140 (⟨498286279,707788800,by decide,by decide⟩ : ℚ) (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12130_valid endpointValue12131_valid endpointPass12130_4
private theorem n12130_0_0j10 : SpanFeatureComponent (atomOwner ⟨12130,by decide⟩) 140 (⟨498286279,707788800,by decide,by decide⟩ : ℚ) (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12130_valid endpointValue12131_valid endpointPass12130_10
theorem atomReplay12130 : Numerics.SpanFeatureBounds (atomOwner ⟨12130,by decide⟩) (atomSpan ⟨12130,by decide⟩) (atomLeft ⟨12130,by decide⟩) (atomRight ⟨12130,by decide⟩) := by
  have hs : atomSpan ⟨12130,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12130,by decide⟩ = (⟨498286279,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12130,by decide⟩ = (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12130_0_0j0
  · exact n12130_0_0j1
  · exact n12130_0_0j2
  · exact n12130_0_0j3
  · exact n12130_0_0j4
  · exact n12130_0_0j5
  · exact n12130_0_0j6
  · exact n12130_0_0j7
  · exact n12130_0_0j8
  · exact n12130_0_0j9
  · exact n12130_0_0j10
private theorem n12131_0_0j0 : SpanFeatureComponent (atomOwner ⟨12131,by decide⟩) 140 (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12131_0_0v (by simp) n12131_0_0t0
private theorem n12131_0_0j1 : SpanFeatureComponent (atomOwner ⟨12131,by decide⟩) 140 (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12131_0_0v (by simp) n12131_0_0t1
private theorem n12131_0_0j2 : SpanFeatureComponent (atomOwner ⟨12131,by decide⟩) 140 (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12131_0_0v (by simp) n12131_0_0t2
private theorem n12131_0_0j3 : SpanFeatureComponent (atomOwner ⟨12131,by decide⟩) 140 (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12131_0_0v (by simp) n12131_0_0t3
private theorem n12131_0_0j5 : SpanFeatureComponent (atomOwner ⟨12131,by decide⟩) 140 (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12131_0_0v (by simp) n12131_0_0t5
private theorem n12131_0_0j6 : SpanFeatureComponent (atomOwner ⟨12131,by decide⟩) 140 (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12131_0_0v (fun _ => activeSpan140) n12131_0_0t6
private theorem n12131_0_0j7 : SpanFeatureComponent (atomOwner ⟨12131,by decide⟩) 140 (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12131_0_0v (by simp) n12131_0_0t7
private theorem n12131_0_0j8 : SpanFeatureComponent (atomOwner ⟨12131,by decide⟩) 140 (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12131_0_0v (by simp) n12131_0_0t8
private theorem n12131_0_0j9 : SpanFeatureComponent (atomOwner ⟨12131,by decide⟩) 140 (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12131_0_0v (by simp) n12131_0_0t9
private theorem n12131_0_0j4 : SpanFeatureComponent (atomOwner ⟨12131,by decide⟩) 140 (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12131_valid endpointValue12132_valid endpointPass12131_4
private theorem n12131_0_0j10 : SpanFeatureComponent (atomOwner ⟨12131,by decide⟩) 140 (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12131_valid endpointValue12132_valid endpointPass12131_10
theorem atomReplay12131 : Numerics.SpanFeatureBounds (atomOwner ⟨12131,by decide⟩) (atomSpan ⟨12131,by decide⟩) (atomLeft ⟨12131,by decide⟩) (atomRight ⟨12131,by decide⟩) := by
  have hs : atomSpan ⟨12131,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12131,by decide⟩ = (⟨1181136409,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12131,by decide⟩ = (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12131_0_0j0
  · exact n12131_0_0j1
  · exact n12131_0_0j2
  · exact n12131_0_0j3
  · exact n12131_0_0j4
  · exact n12131_0_0j5
  · exact n12131_0_0j6
  · exact n12131_0_0j7
  · exact n12131_0_0j8
  · exact n12131_0_0j9
  · exact n12131_0_0j10
private theorem n12132_0_0j0 : SpanFeatureComponent (atomOwner ⟨12132,by decide⟩) 140 (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12132_0_0v (by simp) n12132_0_0t0
private theorem n12132_0_0j1 : SpanFeatureComponent (atomOwner ⟨12132,by decide⟩) 140 (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12132_0_0v (by simp) n12132_0_0t1
private theorem n12132_0_0j2 : SpanFeatureComponent (atomOwner ⟨12132,by decide⟩) 140 (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12132_0_0v (by simp) n12132_0_0t2
private theorem n12132_0_0j3 : SpanFeatureComponent (atomOwner ⟨12132,by decide⟩) 140 (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12132_0_0v (by simp) n12132_0_0t3
private theorem n12132_0_0j5 : SpanFeatureComponent (atomOwner ⟨12132,by decide⟩) 140 (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12132_0_0v (by simp) n12132_0_0t5
private theorem n12132_0_0j6 : SpanFeatureComponent (atomOwner ⟨12132,by decide⟩) 140 (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12132_0_0v (fun _ => activeSpan140) n12132_0_0t6
private theorem n12132_0_0j7 : SpanFeatureComponent (atomOwner ⟨12132,by decide⟩) 140 (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12132_0_0v (by simp) n12132_0_0t7
private theorem n12132_0_0j8 : SpanFeatureComponent (atomOwner ⟨12132,by decide⟩) 140 (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12132_0_0v (by simp) n12132_0_0t8
private theorem n12132_0_0j9 : SpanFeatureComponent (atomOwner ⟨12132,by decide⟩) 140 (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12132_0_0v (by simp) n12132_0_0t9
private theorem n12132_0_0j4 : SpanFeatureComponent (atomOwner ⟨12132,by decide⟩) 140 (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12132_valid endpointValue12133_valid endpointPass12132_4
private theorem n12132_0_0j10 : SpanFeatureComponent (atomOwner ⟨12132,by decide⟩) 140 (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12132_valid endpointValue12133_valid endpointPass12132_10
theorem atomReplay12132 : Numerics.SpanFeatureBounds (atomOwner ⟨12132,by decide⟩) (atomSpan ⟨12132,by decide⟩) (atomLeft ⟨12132,by decide⟩) (atomRight ⟨12132,by decide⟩) := by
  have hs : atomSpan ⟨12132,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12132,by decide⟩ = (⟨797276081,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12132,by decide⟩ = (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12132_0_0j0
  · exact n12132_0_0j1
  · exact n12132_0_0j2
  · exact n12132_0_0j3
  · exact n12132_0_0j4
  · exact n12132_0_0j5
  · exact n12132_0_0j6
  · exact n12132_0_0j7
  · exact n12132_0_0j8
  · exact n12132_0_0j9
  · exact n12132_0_0j10
private theorem n12133_0_0j0 : SpanFeatureComponent (atomOwner ⟨12133,by decide⟩) 140 (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) (⟨461397,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12133_0_0v (by simp) n12133_0_0t0
private theorem n12133_0_0j1 : SpanFeatureComponent (atomOwner ⟨12133,by decide⟩) 140 (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) (⟨461397,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12133_0_0v (by simp) n12133_0_0t1
private theorem n12133_0_0j2 : SpanFeatureComponent (atomOwner ⟨12133,by decide⟩) 140 (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) (⟨461397,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12133_0_0v (by simp) n12133_0_0t2
private theorem n12133_0_0j3 : SpanFeatureComponent (atomOwner ⟨12133,by decide⟩) 140 (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) (⟨461397,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12133_0_0v (by simp) n12133_0_0t3
private theorem n12133_0_0j5 : SpanFeatureComponent (atomOwner ⟨12133,by decide⟩) 140 (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) (⟨461397,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12133_0_0v (by simp) n12133_0_0t5
private theorem n12133_0_0j6 : SpanFeatureComponent (atomOwner ⟨12133,by decide⟩) 140 (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) (⟨461397,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12133_0_0v (fun _ => activeSpan140) n12133_0_0t6
private theorem n12133_0_0j7 : SpanFeatureComponent (atomOwner ⟨12133,by decide⟩) 140 (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) (⟨461397,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12133_0_0v (by simp) n12133_0_0t7
private theorem n12133_0_0j8 : SpanFeatureComponent (atomOwner ⟨12133,by decide⟩) 140 (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) (⟨461397,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12133_0_0v (by simp) n12133_0_0t8
private theorem n12133_0_0j9 : SpanFeatureComponent (atomOwner ⟨12133,by decide⟩) 140 (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) (⟨461397,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12133_0_0v (by simp) n12133_0_0t9
private theorem n12133_0_0j4 : SpanFeatureComponent (atomOwner ⟨12133,by decide⟩) 140 (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) (⟨461397,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12133_valid endpointValue12134_valid endpointPass12133_4
private theorem n12133_0_0j10 : SpanFeatureComponent (atomOwner ⟨12133,by decide⟩) 140 (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) (⟨461397,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12133_valid endpointValue12134_valid endpointPass12133_10
theorem atomReplay12133 : Numerics.SpanFeatureBounds (atomOwner ⟨12133,by decide⟩) (atomSpan ⟨12133,by decide⟩) (atomLeft ⟨12133,by decide⟩) (atomRight ⟨12133,by decide⟩) := by
  have hs : atomSpan ⟨12133,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12133,by decide⟩ = (⟨31891402441,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12133,by decide⟩ = (⟨461397,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12133_0_0j0
  · exact n12133_0_0j1
  · exact n12133_0_0j2
  · exact n12133_0_0j3
  · exact n12133_0_0j4
  · exact n12133_0_0j5
  · exact n12133_0_0j6
  · exact n12133_0_0j7
  · exact n12133_0_0j8
  · exact n12133_0_0j9
  · exact n12133_0_0j10
private theorem n12134_0_0j0 : SpanFeatureComponent (atomOwner ⟨12134,by decide⟩) 140 (⟨461397,655360,by decide,by decide⟩ : ℚ) (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12134_0_0v (by simp) n12134_0_0t0
private theorem n12134_0_0j1 : SpanFeatureComponent (atomOwner ⟨12134,by decide⟩) 140 (⟨461397,655360,by decide,by decide⟩ : ℚ) (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12134_0_0v (by simp) n12134_0_0t1
private theorem n12134_0_0j2 : SpanFeatureComponent (atomOwner ⟨12134,by decide⟩) 140 (⟨461397,655360,by decide,by decide⟩ : ℚ) (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12134_0_0v (by simp) n12134_0_0t2
private theorem n12134_0_0j3 : SpanFeatureComponent (atomOwner ⟨12134,by decide⟩) 140 (⟨461397,655360,by decide,by decide⟩ : ℚ) (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12134_0_0v (by simp) n12134_0_0t3
private theorem n12134_0_0j5 : SpanFeatureComponent (atomOwner ⟨12134,by decide⟩) 140 (⟨461397,655360,by decide,by decide⟩ : ℚ) (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12134_0_0v (by simp) n12134_0_0t5
private theorem n12134_0_0j6 : SpanFeatureComponent (atomOwner ⟨12134,by decide⟩) 140 (⟨461397,655360,by decide,by decide⟩ : ℚ) (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12134_0_0v (fun _ => activeSpan140) n12134_0_0t6
private theorem n12134_0_0j7 : SpanFeatureComponent (atomOwner ⟨12134,by decide⟩) 140 (⟨461397,655360,by decide,by decide⟩ : ℚ) (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12134_0_0v (by simp) n12134_0_0t7
private theorem n12134_0_0j8 : SpanFeatureComponent (atomOwner ⟨12134,by decide⟩) 140 (⟨461397,655360,by decide,by decide⟩ : ℚ) (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12134_0_0v (by simp) n12134_0_0t8
private theorem n12134_0_0j9 : SpanFeatureComponent (atomOwner ⟨12134,by decide⟩) 140 (⟨461397,655360,by decide,by decide⟩ : ℚ) (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12134_0_0v (by simp) n12134_0_0t9
private theorem n12134_0_0j4 : SpanFeatureComponent (atomOwner ⟨12134,by decide⟩) 140 (⟨461397,655360,by decide,by decide⟩ : ℚ) (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12134_valid endpointValue12135_valid endpointPass12134_4
private theorem n12134_0_0j10 : SpanFeatureComponent (atomOwner ⟨12134,by decide⟩) 140 (⟨461397,655360,by decide,by decide⟩ : ℚ) (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12134_valid endpointValue12135_valid endpointPass12134_10
theorem atomReplay12134 : Numerics.SpanFeatureBounds (atomOwner ⟨12134,by decide⟩) (atomSpan ⟨12134,by decide⟩) (atomLeft ⟨12134,by decide⟩) (atomRight ⟨12134,by decide⟩) := by
  have hs : atomSpan ⟨12134,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12134,by decide⟩ = (⟨461397,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12134,by decide⟩ = (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12134_0_0j0
  · exact n12134_0_0j1
  · exact n12134_0_0j2
  · exact n12134_0_0j3
  · exact n12134_0_0j4
  · exact n12134_0_0j5
  · exact n12134_0_0j6
  · exact n12134_0_0j7
  · exact n12134_0_0j8
  · exact n12134_0_0j9
  · exact n12134_0_0j10
private theorem n12135_0_0j0 : SpanFeatureComponent (atomOwner ⟨12135,by decide⟩) 140 (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12135_0_0v (by simp) n12135_0_0t0
private theorem n12135_0_0j1 : SpanFeatureComponent (atomOwner ⟨12135,by decide⟩) 140 (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12135_0_0v (by simp) n12135_0_0t1
private theorem n12135_0_0j2 : SpanFeatureComponent (atomOwner ⟨12135,by decide⟩) 140 (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12135_0_0v (by simp) n12135_0_0t2
private theorem n12135_0_0j3 : SpanFeatureComponent (atomOwner ⟨12135,by decide⟩) 140 (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12135_0_0v (by simp) n12135_0_0t3
private theorem n12135_0_0j5 : SpanFeatureComponent (atomOwner ⟨12135,by decide⟩) 140 (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12135_0_0v (by simp) n12135_0_0t5
private theorem n12135_0_0j6 : SpanFeatureComponent (atomOwner ⟨12135,by decide⟩) 140 (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12135_0_0v (fun _ => activeSpan140) n12135_0_0t6
private theorem n12135_0_0j7 : SpanFeatureComponent (atomOwner ⟨12135,by decide⟩) 140 (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12135_0_0v (by simp) n12135_0_0t7
private theorem n12135_0_0j8 : SpanFeatureComponent (atomOwner ⟨12135,by decide⟩) 140 (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12135_0_0v (by simp) n12135_0_0t8
private theorem n12135_0_0j9 : SpanFeatureComponent (atomOwner ⟨12135,by decide⟩) 140 (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12135_0_0v (by simp) n12135_0_0t9
private theorem n12135_0_0j4 : SpanFeatureComponent (atomOwner ⟨12135,by decide⟩) 140 (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12135_valid endpointValue12136_valid endpointPass12135_4
private theorem n12135_0_0j10 : SpanFeatureComponent (atomOwner ⟨12135,by decide⟩) 140 (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12135_valid endpointValue12136_valid endpointPass12135_10
theorem atomReplay12135 : Numerics.SpanFeatureBounds (atomOwner ⟨12135,by decide⟩) (atomSpan ⟨12135,by decide⟩) (atomLeft ⟨12135,by decide⟩) (atomRight ⟨12135,by decide⟩) := by
  have hs : atomSpan ⟨12135,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12135,by decide⟩ = (⟨31892117831,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12135,by decide⟩ = (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12135_0_0j0
  · exact n12135_0_0j1
  · exact n12135_0_0j2
  · exact n12135_0_0j3
  · exact n12135_0_0j4
  · exact n12135_0_0j5
  · exact n12135_0_0j6
  · exact n12135_0_0j7
  · exact n12135_0_0j8
  · exact n12135_0_0j9
  · exact n12135_0_0j10
private theorem n12136_0_0j0 : SpanFeatureComponent (atomOwner ⟨12136,by decide⟩) 140 (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) (⟨236243179,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12136_0_0v (by simp) n12136_0_0t0
private theorem n12136_0_0j1 : SpanFeatureComponent (atomOwner ⟨12136,by decide⟩) 140 (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) (⟨236243179,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12136_0_0v (by simp) n12136_0_0t1
private theorem n12136_0_0j2 : SpanFeatureComponent (atomOwner ⟨12136,by decide⟩) 140 (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) (⟨236243179,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12136_0_0v (by simp) n12136_0_0t2
private theorem n12136_0_0j3 : SpanFeatureComponent (atomOwner ⟨12136,by decide⟩) 140 (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) (⟨236243179,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12136_0_0v (by simp) n12136_0_0t3
private theorem n12136_0_0j5 : SpanFeatureComponent (atomOwner ⟨12136,by decide⟩) 140 (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) (⟨236243179,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12136_0_0v (by simp) n12136_0_0t5
private theorem n12136_0_0j6 : SpanFeatureComponent (atomOwner ⟨12136,by decide⟩) 140 (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) (⟨236243179,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12136_0_0v (fun _ => activeSpan140) n12136_0_0t6
private theorem n12136_0_0j7 : SpanFeatureComponent (atomOwner ⟨12136,by decide⟩) 140 (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) (⟨236243179,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12136_0_0v (by simp) n12136_0_0t7
private theorem n12136_0_0j8 : SpanFeatureComponent (atomOwner ⟨12136,by decide⟩) 140 (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) (⟨236243179,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12136_0_0v (by simp) n12136_0_0t8
private theorem n12136_0_0j9 : SpanFeatureComponent (atomOwner ⟨12136,by decide⟩) 140 (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) (⟨236243179,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12136_0_0v (by simp) n12136_0_0t9
private theorem n12136_0_0j4 : SpanFeatureComponent (atomOwner ⟨12136,by decide⟩) 140 (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) (⟨236243179,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12136_valid endpointValue12137_valid endpointPass12136_4
private theorem n12136_0_0j10 : SpanFeatureComponent (atomOwner ⟨12136,by decide⟩) 140 (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) (⟨236243179,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12136_valid endpointValue12137_valid endpointPass12136_10
theorem atomReplay12136 : Numerics.SpanFeatureBounds (atomOwner ⟨12136,by decide⟩) (atomSpan ⟨12136,by decide⟩) (atomLeft ⟨12136,by decide⟩) (atomRight ⟨12136,by decide⟩) := by
  have hs : atomSpan ⟨12136,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12136,by decide⟩ = (⟨3986559251,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12136,by decide⟩ = (⟨236243179,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12136_0_0j0
  · exact n12136_0_0j1
  · exact n12136_0_0j2
  · exact n12136_0_0j3
  · exact n12136_0_0j4
  · exact n12136_0_0j5
  · exact n12136_0_0j6
  · exact n12136_0_0j7
  · exact n12136_0_0j8
  · exact n12136_0_0j9
  · exact n12136_0_0j10
private theorem n12137_0_0j0 : SpanFeatureComponent (atomOwner ⟨12137,by decide⟩) 140 (⟨236243179,335544320,by decide,by decide⟩ : ℚ) (⟨498330989,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12137_0_0v (by simp) n12137_0_0t0
private theorem n12137_0_0j1 : SpanFeatureComponent (atomOwner ⟨12137,by decide⟩) 140 (⟨236243179,335544320,by decide,by decide⟩ : ℚ) (⟨498330989,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12137_0_0v (by simp) n12137_0_0t1
private theorem n12137_0_0j2 : SpanFeatureComponent (atomOwner ⟨12137,by decide⟩) 140 (⟨236243179,335544320,by decide,by decide⟩ : ℚ) (⟨498330989,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12137_0_0v (by simp) n12137_0_0t2
private theorem n12137_0_0j3 : SpanFeatureComponent (atomOwner ⟨12137,by decide⟩) 140 (⟨236243179,335544320,by decide,by decide⟩ : ℚ) (⟨498330989,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12137_0_0v (by simp) n12137_0_0t3
private theorem n12137_0_0j5 : SpanFeatureComponent (atomOwner ⟨12137,by decide⟩) 140 (⟨236243179,335544320,by decide,by decide⟩ : ℚ) (⟨498330989,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12137_0_0v (by simp) n12137_0_0t5
private theorem n12137_0_0j6 : SpanFeatureComponent (atomOwner ⟨12137,by decide⟩) 140 (⟨236243179,335544320,by decide,by decide⟩ : ℚ) (⟨498330989,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12137_0_0v (fun _ => activeSpan140) n12137_0_0t6
private theorem n12137_0_0j7 : SpanFeatureComponent (atomOwner ⟨12137,by decide⟩) 140 (⟨236243179,335544320,by decide,by decide⟩ : ℚ) (⟨498330989,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12137_0_0v (by simp) n12137_0_0t7
private theorem n12137_0_0j8 : SpanFeatureComponent (atomOwner ⟨12137,by decide⟩) 140 (⟨236243179,335544320,by decide,by decide⟩ : ℚ) (⟨498330989,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12137_0_0v (by simp) n12137_0_0t8
private theorem n12137_0_0j9 : SpanFeatureComponent (atomOwner ⟨12137,by decide⟩) 140 (⟨236243179,335544320,by decide,by decide⟩ : ℚ) (⟨498330989,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12137_0_0v (by simp) n12137_0_0t9
private theorem n12137_0_0j4 : SpanFeatureComponent (atomOwner ⟨12137,by decide⟩) 140 (⟨236243179,335544320,by decide,by decide⟩ : ℚ) (⟨498330989,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12137_valid endpointValue12138_valid endpointPass12137_4
private theorem n12137_0_0j10 : SpanFeatureComponent (atomOwner ⟨12137,by decide⟩) 140 (⟨236243179,335544320,by decide,by decide⟩ : ℚ) (⟨498330989,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12137_valid endpointValue12138_valid endpointPass12137_10
theorem atomReplay12137 : Numerics.SpanFeatureBounds (atomOwner ⟨12137,by decide⟩) (atomSpan ⟨12137,by decide⟩) (atomLeft ⟨12137,by decide⟩) (atomRight ⟨12137,by decide⟩) := by
  have hs : atomSpan ⟨12137,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12137,by decide⟩ = (⟨236243179,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12137,by decide⟩ = (⟨498330989,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12137_0_0j0
  · exact n12137_0_0j1
  · exact n12137_0_0j2
  · exact n12137_0_0j3
  · exact n12137_0_0j4
  · exact n12137_0_0j5
  · exact n12137_0_0j6
  · exact n12137_0_0j7
  · exact n12137_0_0j8
  · exact n12137_0_0j9
  · exact n12137_0_0j10
private theorem n12138_0_0j0 : SpanFeatureComponent (atomOwner ⟨12138,by decide⟩) 140 (⟨498330989,707788800,by decide,by decide⟩ : ℚ) (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12138_0_0v (by simp) n12138_0_0t0
private theorem n12138_0_0j1 : SpanFeatureComponent (atomOwner ⟨12138,by decide⟩) 140 (⟨498330989,707788800,by decide,by decide⟩ : ℚ) (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12138_0_0v (by simp) n12138_0_0t1
private theorem n12138_0_0j2 : SpanFeatureComponent (atomOwner ⟨12138,by decide⟩) 140 (⟨498330989,707788800,by decide,by decide⟩ : ℚ) (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12138_0_0v (by simp) n12138_0_0t2
private theorem n12138_0_0j3 : SpanFeatureComponent (atomOwner ⟨12138,by decide⟩) 140 (⟨498330989,707788800,by decide,by decide⟩ : ℚ) (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12138_0_0v (by simp) n12138_0_0t3
private theorem n12138_0_0j5 : SpanFeatureComponent (atomOwner ⟨12138,by decide⟩) 140 (⟨498330989,707788800,by decide,by decide⟩ : ℚ) (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12138_0_0v (by simp) n12138_0_0t5
private theorem n12138_0_0j6 : SpanFeatureComponent (atomOwner ⟨12138,by decide⟩) 140 (⟨498330989,707788800,by decide,by decide⟩ : ℚ) (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12138_0_0v (fun _ => activeSpan140) n12138_0_0t6
private theorem n12138_0_0j7 : SpanFeatureComponent (atomOwner ⟨12138,by decide⟩) 140 (⟨498330989,707788800,by decide,by decide⟩ : ℚ) (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12138_0_0v (by simp) n12138_0_0t7
private theorem n12138_0_0j8 : SpanFeatureComponent (atomOwner ⟨12138,by decide⟩) 140 (⟨498330989,707788800,by decide,by decide⟩ : ℚ) (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12138_0_0v (by simp) n12138_0_0t8
private theorem n12138_0_0j9 : SpanFeatureComponent (atomOwner ⟨12138,by decide⟩) 140 (⟨498330989,707788800,by decide,by decide⟩ : ℚ) (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12138_0_0v (by simp) n12138_0_0t9
private theorem n12138_0_0j4 : SpanFeatureComponent (atomOwner ⟨12138,by decide⟩) 140 (⟨498330989,707788800,by decide,by decide⟩ : ℚ) (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12138_valid endpointValue12139_valid endpointPass12138_4
private theorem n12138_0_0j10 : SpanFeatureComponent (atomOwner ⟨12138,by decide⟩) 140 (⟨498330989,707788800,by decide,by decide⟩ : ℚ) (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12138_valid endpointValue12139_valid endpointPass12138_10
theorem atomReplay12138 : Numerics.SpanFeatureBounds (atomOwner ⟨12138,by decide⟩) (atomSpan ⟨12138,by decide⟩) (atomLeft ⟨12138,by decide⟩) (atomRight ⟨12138,by decide⟩) := by
  have hs : atomSpan ⟨12138,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12138,by decide⟩ = (⟨498330989,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12138,by decide⟩ = (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12138_0_0j0
  · exact n12138_0_0j1
  · exact n12138_0_0j2
  · exact n12138_0_0j3
  · exact n12138_0_0j4
  · exact n12138_0_0j5
  · exact n12138_0_0j6
  · exact n12138_0_0j7
  · exact n12138_0_0j8
  · exact n12138_0_0j9
  · exact n12138_0_0j10
private theorem n12139_0_0j0 : SpanFeatureComponent (atomOwner ⟨12139,by decide⟩) 140 (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) (⟨147656891,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12139_0_0v (by simp) n12139_0_0t0
private theorem n12139_0_0j1 : SpanFeatureComponent (atomOwner ⟨12139,by decide⟩) 140 (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) (⟨147656891,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12139_0_0v (by simp) n12139_0_0t1
private theorem n12139_0_0j2 : SpanFeatureComponent (atomOwner ⟨12139,by decide⟩) 140 (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) (⟨147656891,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12139_0_0v (by simp) n12139_0_0t2
private theorem n12139_0_0j3 : SpanFeatureComponent (atomOwner ⟨12139,by decide⟩) 140 (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) (⟨147656891,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12139_0_0v (by simp) n12139_0_0t3
private theorem n12139_0_0j5 : SpanFeatureComponent (atomOwner ⟨12139,by decide⟩) 140 (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) (⟨147656891,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12139_0_0v (by simp) n12139_0_0t5
private theorem n12139_0_0j6 : SpanFeatureComponent (atomOwner ⟨12139,by decide⟩) 140 (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) (⟨147656891,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12139_0_0v (fun _ => activeSpan140) n12139_0_0t6
private theorem n12139_0_0j7 : SpanFeatureComponent (atomOwner ⟨12139,by decide⟩) 140 (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) (⟨147656891,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12139_0_0v (by simp) n12139_0_0t7
private theorem n12139_0_0j8 : SpanFeatureComponent (atomOwner ⟨12139,by decide⟩) 140 (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) (⟨147656891,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12139_0_0v (by simp) n12139_0_0t8
private theorem n12139_0_0j9 : SpanFeatureComponent (atomOwner ⟨12139,by decide⟩) 140 (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) (⟨147656891,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12139_0_0v (by simp) n12139_0_0t9
private theorem n12139_0_0j4 : SpanFeatureComponent (atomOwner ⟨12139,by decide⟩) 140 (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) (⟨147656891,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12139_valid endpointValue12140_valid endpointPass12139_4
private theorem n12139_0_0j10 : SpanFeatureComponent (atomOwner ⟨12139,by decide⟩) 140 (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) (⟨147656891,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12139_valid endpointValue12140_valid endpointPass12139_10
theorem atomReplay12139 : Numerics.SpanFeatureBounds (atomOwner ⟨12139,by decide⟩) (atomSpan ⟨12139,by decide⟩) (atomLeft ⟨12139,by decide⟩) (atomRight ⟨12139,by decide⟩) := by
  have hs : atomSpan ⟨12139,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12139,by decide⟩ = (⟨6378707279,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12139,by decide⟩ = (⟨147656891,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12139_0_0j0
  · exact n12139_0_0j1
  · exact n12139_0_0j2
  · exact n12139_0_0j3
  · exact n12139_0_0j4
  · exact n12139_0_0j5
  · exact n12139_0_0j6
  · exact n12139_0_0j7
  · exact n12139_0_0j8
  · exact n12139_0_0j9
  · exact n12139_0_0j10
private theorem n12140_0_0j0 : SpanFeatureComponent (atomOwner ⟨12140,by decide⟩) 140 (⟨147656891,209715200,by decide,by decide⟩ : ℚ) (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12140_0_0v (by simp) n12140_0_0t0
private theorem n12140_0_0j1 : SpanFeatureComponent (atomOwner ⟨12140,by decide⟩) 140 (⟨147656891,209715200,by decide,by decide⟩ : ℚ) (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12140_0_0v (by simp) n12140_0_0t1
private theorem n12140_0_0j2 : SpanFeatureComponent (atomOwner ⟨12140,by decide⟩) 140 (⟨147656891,209715200,by decide,by decide⟩ : ℚ) (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12140_0_0v (by simp) n12140_0_0t2
private theorem n12140_0_0j3 : SpanFeatureComponent (atomOwner ⟨12140,by decide⟩) 140 (⟨147656891,209715200,by decide,by decide⟩ : ℚ) (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12140_0_0v (by simp) n12140_0_0t3
private theorem n12140_0_0j5 : SpanFeatureComponent (atomOwner ⟨12140,by decide⟩) 140 (⟨147656891,209715200,by decide,by decide⟩ : ℚ) (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12140_0_0v (by simp) n12140_0_0t5
private theorem n12140_0_0j6 : SpanFeatureComponent (atomOwner ⟨12140,by decide⟩) 140 (⟨147656891,209715200,by decide,by decide⟩ : ℚ) (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12140_0_0v (fun _ => activeSpan140) n12140_0_0t6
private theorem n12140_0_0j7 : SpanFeatureComponent (atomOwner ⟨12140,by decide⟩) 140 (⟨147656891,209715200,by decide,by decide⟩ : ℚ) (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12140_0_0v (by simp) n12140_0_0t7
private theorem n12140_0_0j8 : SpanFeatureComponent (atomOwner ⟨12140,by decide⟩) 140 (⟨147656891,209715200,by decide,by decide⟩ : ℚ) (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12140_0_0v (by simp) n12140_0_0t8
private theorem n12140_0_0j9 : SpanFeatureComponent (atomOwner ⟨12140,by decide⟩) 140 (⟨147656891,209715200,by decide,by decide⟩ : ℚ) (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12140_0_0v (by simp) n12140_0_0t9
private theorem n12140_0_0j4 : SpanFeatureComponent (atomOwner ⟨12140,by decide⟩) 140 (⟨147656891,209715200,by decide,by decide⟩ : ℚ) (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12140_valid endpointValue12141_valid endpointPass12140_4
private theorem n12140_0_0j10 : SpanFeatureComponent (atomOwner ⟨12140,by decide⟩) 140 (⟨147656891,209715200,by decide,by decide⟩ : ℚ) (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12140_valid endpointValue12141_valid endpointPass12140_10
theorem atomReplay12140 : Numerics.SpanFeatureBounds (atomOwner ⟨12140,by decide⟩) (atomSpan ⟨12140,by decide⟩) (atomLeft ⟨12140,by decide⟩) (atomRight ⟨12140,by decide⟩) := by
  have hs : atomSpan ⟨12140,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12140,by decide⟩ = (⟨147656891,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12140,by decide⟩ = (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12140_0_0j0
  · exact n12140_0_0j1
  · exact n12140_0_0j2
  · exact n12140_0_0j3
  · exact n12140_0_0j4
  · exact n12140_0_0j5
  · exact n12140_0_0j6
  · exact n12140_0_0j7
  · exact n12140_0_0j8
  · exact n12140_0_0j9
  · exact n12140_0_0j10
private theorem n12141_0_0j0 : SpanFeatureComponent (atomOwner ⟨12141,by decide⟩) 140 (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) (⟨1557353,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12141_0_0v (by simp) n12141_0_0t0
private theorem n12141_0_0j1 : SpanFeatureComponent (atomOwner ⟨12141,by decide⟩) 140 (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) (⟨1557353,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12141_0_0v (by simp) n12141_0_0t1
private theorem n12141_0_0j2 : SpanFeatureComponent (atomOwner ⟨12141,by decide⟩) 140 (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) (⟨1557353,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12141_0_0v (by simp) n12141_0_0t2
private theorem n12141_0_0j3 : SpanFeatureComponent (atomOwner ⟨12141,by decide⟩) 140 (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) (⟨1557353,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12141_0_0v (by simp) n12141_0_0t3
private theorem n12141_0_0j5 : SpanFeatureComponent (atomOwner ⟨12141,by decide⟩) 140 (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) (⟨1557353,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12141_0_0v (by simp) n12141_0_0t5
private theorem n12141_0_0j6 : SpanFeatureComponent (atomOwner ⟨12141,by decide⟩) 140 (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) (⟨1557353,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12141_0_0v (fun _ => activeSpan140) n12141_0_0t6
private theorem n12141_0_0j7 : SpanFeatureComponent (atomOwner ⟨12141,by decide⟩) 140 (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) (⟨1557353,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12141_0_0v (by simp) n12141_0_0t7
private theorem n12141_0_0j8 : SpanFeatureComponent (atomOwner ⟨12141,by decide⟩) 140 (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) (⟨1557353,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12141_0_0v (by simp) n12141_0_0t8
private theorem n12141_0_0j9 : SpanFeatureComponent (atomOwner ⟨12141,by decide⟩) 140 (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) (⟨1557353,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12141_0_0v (by simp) n12141_0_0t9
private theorem n12141_0_0j4 : SpanFeatureComponent (atomOwner ⟨12141,by decide⟩) 140 (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) (⟨1557353,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12141_valid endpointValue12142_valid endpointPass12141_4
private theorem n12141_0_0j10 : SpanFeatureComponent (atomOwner ⟨12141,by decide⟩) 140 (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) (⟨1557353,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12141_valid endpointValue12142_valid endpointPass12141_10
theorem atomReplay12141 : Numerics.SpanFeatureBounds (atomOwner ⟨12141,by decide⟩) (atomSpan ⟨12141,by decide⟩) (atomLeft ⟨12141,by decide⟩) (atomRight ⟨12141,by decide⟩) := by
  have hs : atomSpan ⟨12141,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12141,by decide⟩ = (⟨31894239473,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12141,by decide⟩ = (⟨1557353,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12141_0_0j0
  · exact n12141_0_0j1
  · exact n12141_0_0j2
  · exact n12141_0_0j3
  · exact n12141_0_0j4
  · exact n12141_0_0j5
  · exact n12141_0_0j6
  · exact n12141_0_0j7
  · exact n12141_0_0j8
  · exact n12141_0_0j9
  · exact n12141_0_0j10
private theorem n12142_0_0j0 : SpanFeatureComponent (atomOwner ⟨12142,by decide⟩) 140 (⟨1557353,2211840,by decide,by decide⟩ : ℚ) (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12142_0_0v (by simp) n12142_0_0t0
private theorem n12142_0_0j1 : SpanFeatureComponent (atomOwner ⟨12142,by decide⟩) 140 (⟨1557353,2211840,by decide,by decide⟩ : ℚ) (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12142_0_0v (by simp) n12142_0_0t1
private theorem n12142_0_0j2 : SpanFeatureComponent (atomOwner ⟨12142,by decide⟩) 140 (⟨1557353,2211840,by decide,by decide⟩ : ℚ) (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12142_0_0v (by simp) n12142_0_0t2
private theorem n12142_0_0j3 : SpanFeatureComponent (atomOwner ⟨12142,by decide⟩) 140 (⟨1557353,2211840,by decide,by decide⟩ : ℚ) (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12142_0_0v (by simp) n12142_0_0t3
private theorem n12142_0_0j5 : SpanFeatureComponent (atomOwner ⟨12142,by decide⟩) 140 (⟨1557353,2211840,by decide,by decide⟩ : ℚ) (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12142_0_0v (by simp) n12142_0_0t5
private theorem n12142_0_0j6 : SpanFeatureComponent (atomOwner ⟨12142,by decide⟩) 140 (⟨1557353,2211840,by decide,by decide⟩ : ℚ) (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12142_0_0v (fun _ => activeSpan140) n12142_0_0t6
private theorem n12142_0_0j7 : SpanFeatureComponent (atomOwner ⟨12142,by decide⟩) 140 (⟨1557353,2211840,by decide,by decide⟩ : ℚ) (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12142_0_0v (by simp) n12142_0_0t7
private theorem n12142_0_0j8 : SpanFeatureComponent (atomOwner ⟨12142,by decide⟩) 140 (⟨1557353,2211840,by decide,by decide⟩ : ℚ) (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12142_0_0v (by simp) n12142_0_0t8
private theorem n12142_0_0j9 : SpanFeatureComponent (atomOwner ⟨12142,by decide⟩) 140 (⟨1557353,2211840,by decide,by decide⟩ : ℚ) (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12142_0_0v (by simp) n12142_0_0t9
private theorem n12142_0_0j4 : SpanFeatureComponent (atomOwner ⟨12142,by decide⟩) 140 (⟨1557353,2211840,by decide,by decide⟩ : ℚ) (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12142_valid endpointValue12143_valid endpointPass12142_4
private theorem n12142_0_0j10 : SpanFeatureComponent (atomOwner ⟨12142,by decide⟩) 140 (⟨1557353,2211840,by decide,by decide⟩ : ℚ) (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12142_valid endpointValue12143_valid endpointPass12142_10
theorem atomReplay12142 : Numerics.SpanFeatureBounds (atomOwner ⟨12142,by decide⟩) (atomSpan ⟨12142,by decide⟩) (atomLeft ⟨12142,by decide⟩) (atomRight ⟨12142,by decide⟩) := by
  have hs : atomSpan ⟨12142,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12142,by decide⟩ = (⟨1557353,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12142,by decide⟩ = (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12142_0_0j0
  · exact n12142_0_0j1
  · exact n12142_0_0j2
  · exact n12142_0_0j3
  · exact n12142_0_0j4
  · exact n12142_0_0j5
  · exact n12142_0_0j6
  · exact n12142_0_0j7
  · exact n12142_0_0j8
  · exact n12142_0_0j9
  · exact n12142_0_0j10
private theorem n12143_0_0j0 : SpanFeatureComponent (atomOwner ⟨12143,by decide⟩) 140 (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) (⟨159476431,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12143_0_0v (by simp) n12143_0_0t0
private theorem n12143_0_0j1 : SpanFeatureComponent (atomOwner ⟨12143,by decide⟩) 140 (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) (⟨159476431,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12143_0_0v (by simp) n12143_0_0t1
private theorem n12143_0_0j2 : SpanFeatureComponent (atomOwner ⟨12143,by decide⟩) 140 (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) (⟨159476431,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12143_0_0v (by simp) n12143_0_0t2
private theorem n12143_0_0j3 : SpanFeatureComponent (atomOwner ⟨12143,by decide⟩) 140 (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) (⟨159476431,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12143_0_0v (by simp) n12143_0_0t3
private theorem n12143_0_0j5 : SpanFeatureComponent (atomOwner ⟨12143,by decide⟩) 140 (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) (⟨159476431,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12143_0_0v (by simp) n12143_0_0t5
private theorem n12143_0_0j6 : SpanFeatureComponent (atomOwner ⟨12143,by decide⟩) 140 (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) (⟨159476431,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12143_0_0v (fun _ => activeSpan140) n12143_0_0t6
private theorem n12143_0_0j7 : SpanFeatureComponent (atomOwner ⟨12143,by decide⟩) 140 (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) (⟨159476431,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12143_0_0v (by simp) n12143_0_0t7
private theorem n12143_0_0j8 : SpanFeatureComponent (atomOwner ⟨12143,by decide⟩) 140 (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) (⟨159476431,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12143_0_0v (by simp) n12143_0_0t8
private theorem n12143_0_0j9 : SpanFeatureComponent (atomOwner ⟨12143,by decide⟩) 140 (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) (⟨159476431,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12143_0_0v (by simp) n12143_0_0t9
private theorem n12143_0_0j4 : SpanFeatureComponent (atomOwner ⟨12143,by decide⟩) 140 (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) (⟨159476431,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12143_valid endpointValue12144_valid endpointPass12143_4
private theorem n12143_0_0j10 : SpanFeatureComponent (atomOwner ⟨12143,by decide⟩) 140 (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) (⟨159476431,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12143_valid endpointValue12144_valid endpointPass12143_10
theorem atomReplay12143 : Numerics.SpanFeatureBounds (atomOwner ⟨12143,by decide⟩) (atomSpan ⟨12143,by decide⟩) (atomLeft ⟨12143,by decide⟩) (atomRight ⟨12143,by decide⟩) := by
  have hs : atomSpan ⟨12143,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12143,by decide⟩ = (⟨1181294013,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12143,by decide⟩ = (⟨159476431,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12143_0_0j0
  · exact n12143_0_0j1
  · exact n12143_0_0j2
  · exact n12143_0_0j3
  · exact n12143_0_0j4
  · exact n12143_0_0j5
  · exact n12143_0_0j6
  · exact n12143_0_0j7
  · exact n12143_0_0j8
  · exact n12143_0_0j9
  · exact n12143_0_0j10
private theorem n12144_0_0j0 : SpanFeatureComponent (atomOwner ⟨12144,by decide⟩) 140 (⟨159476431,226492416,by decide,by decide⟩ : ℚ) (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12144_0_0v (by simp) n12144_0_0t0
private theorem n12144_0_0j1 : SpanFeatureComponent (atomOwner ⟨12144,by decide⟩) 140 (⟨159476431,226492416,by decide,by decide⟩ : ℚ) (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12144_0_0v (by simp) n12144_0_0t1
private theorem n12144_0_0j2 : SpanFeatureComponent (atomOwner ⟨12144,by decide⟩) 140 (⟨159476431,226492416,by decide,by decide⟩ : ℚ) (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12144_0_0v (by simp) n12144_0_0t2
private theorem n12144_0_0j3 : SpanFeatureComponent (atomOwner ⟨12144,by decide⟩) 140 (⟨159476431,226492416,by decide,by decide⟩ : ℚ) (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12144_0_0v (by simp) n12144_0_0t3
private theorem n12144_0_0j5 : SpanFeatureComponent (atomOwner ⟨12144,by decide⟩) 140 (⟨159476431,226492416,by decide,by decide⟩ : ℚ) (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12144_0_0v (by simp) n12144_0_0t5
private theorem n12144_0_0j6 : SpanFeatureComponent (atomOwner ⟨12144,by decide⟩) 140 (⟨159476431,226492416,by decide,by decide⟩ : ℚ) (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12144_0_0v (fun _ => activeSpan140) n12144_0_0t6
private theorem n12144_0_0j7 : SpanFeatureComponent (atomOwner ⟨12144,by decide⟩) 140 (⟨159476431,226492416,by decide,by decide⟩ : ℚ) (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12144_0_0v (by simp) n12144_0_0t7
private theorem n12144_0_0j8 : SpanFeatureComponent (atomOwner ⟨12144,by decide⟩) 140 (⟨159476431,226492416,by decide,by decide⟩ : ℚ) (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12144_0_0v (by simp) n12144_0_0t8
private theorem n12144_0_0j9 : SpanFeatureComponent (atomOwner ⟨12144,by decide⟩) 140 (⟨159476431,226492416,by decide,by decide⟩ : ℚ) (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12144_0_0v (by simp) n12144_0_0t9
private theorem n12144_0_0j4 : SpanFeatureComponent (atomOwner ⟨12144,by decide⟩) 140 (⟨159476431,226492416,by decide,by decide⟩ : ℚ) (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12144_valid endpointValue12145_valid endpointPass12144_4
private theorem n12144_0_0j10 : SpanFeatureComponent (atomOwner ⟨12144,by decide⟩) 140 (⟨159476431,226492416,by decide,by decide⟩ : ℚ) (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12144_valid endpointValue12145_valid endpointPass12144_10
theorem atomReplay12144 : Numerics.SpanFeatureBounds (atomOwner ⟨12144,by decide⟩) (atomSpan ⟨12144,by decide⟩) (atomLeft ⟨12144,by decide⟩) (atomRight ⟨12144,by decide⟩) := by
  have hs : atomSpan ⟨12144,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12144,by decide⟩ = (⟨159476431,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12144,by decide⟩ = (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12144_0_0j0
  · exact n12144_0_0j1
  · exact n12144_0_0j2
  · exact n12144_0_0j3
  · exact n12144_0_0j4
  · exact n12144_0_0j5
  · exact n12144_0_0j6
  · exact n12144_0_0j7
  · exact n12144_0_0j8
  · exact n12144_0_0j9
  · exact n12144_0_0j10
private theorem n12145_0_0j0 : SpanFeatureComponent (atomOwner ⟨12145,by decide⟩) 140 (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) (⟨18458321,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12145_0_0v (by simp) n12145_0_0t0
private theorem n12145_0_0j1 : SpanFeatureComponent (atomOwner ⟨12145,by decide⟩) 140 (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) (⟨18458321,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12145_0_0v (by simp) n12145_0_0t1
private theorem n12145_0_0j2 : SpanFeatureComponent (atomOwner ⟨12145,by decide⟩) 140 (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) (⟨18458321,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12145_0_0v (by simp) n12145_0_0t2
private theorem n12145_0_0j3 : SpanFeatureComponent (atomOwner ⟨12145,by decide⟩) 140 (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) (⟨18458321,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12145_0_0v (by simp) n12145_0_0t3
private theorem n12145_0_0j5 : SpanFeatureComponent (atomOwner ⟨12145,by decide⟩) 140 (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) (⟨18458321,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12145_0_0v (by simp) n12145_0_0t5
private theorem n12145_0_0j6 : SpanFeatureComponent (atomOwner ⟨12145,by decide⟩) 140 (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) (⟨18458321,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12145_0_0v (fun _ => activeSpan140) n12145_0_0t6
private theorem n12145_0_0j7 : SpanFeatureComponent (atomOwner ⟨12145,by decide⟩) 140 (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) (⟨18458321,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12145_0_0v (by simp) n12145_0_0t7
private theorem n12145_0_0j8 : SpanFeatureComponent (atomOwner ⟨12145,by decide⟩) 140 (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) (⟨18458321,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12145_0_0v (by simp) n12145_0_0t8
private theorem n12145_0_0j9 : SpanFeatureComponent (atomOwner ⟨12145,by decide⟩) 140 (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) (⟨18458321,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12145_0_0v (by simp) n12145_0_0t9
private theorem n12145_0_0j4 : SpanFeatureComponent (atomOwner ⟨12145,by decide⟩) 140 (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) (⟨18458321,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12145_valid endpointValue12146_valid endpointPass12145_4
private theorem n12145_0_0j10 : SpanFeatureComponent (atomOwner ⟨12145,by decide⟩) 140 (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) (⟨18458321,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12145_valid endpointValue12146_valid endpointPass12145_10
theorem atomReplay12145 : Numerics.SpanFeatureBounds (atomOwner ⟨12145,by decide⟩) (atomSpan ⟨12145,by decide⟩) (atomLeft ⟨12145,by decide⟩) (atomRight ⟨12145,by decide⟩) := by
  have hs : atomSpan ⟨12145,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12145,by decide⟩ = (⟨31895632981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12145,by decide⟩ = (⟨18458321,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12145_0_0j0
  · exact n12145_0_0j1
  · exact n12145_0_0j2
  · exact n12145_0_0j3
  · exact n12145_0_0j4
  · exact n12145_0_0j5
  · exact n12145_0_0j6
  · exact n12145_0_0j7
  · exact n12145_0_0j8
  · exact n12145_0_0j9
  · exact n12145_0_0j10
private theorem n12146_0_0j0 : SpanFeatureComponent (atomOwner ⟨12146,by decide⟩) 140 (⟨18458321,26214400,by decide,by decide⟩ : ℚ) (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12146_0_0v (by simp) n12146_0_0t0
private theorem n12146_0_0j1 : SpanFeatureComponent (atomOwner ⟨12146,by decide⟩) 140 (⟨18458321,26214400,by decide,by decide⟩ : ℚ) (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12146_0_0v (by simp) n12146_0_0t1
private theorem n12146_0_0j2 : SpanFeatureComponent (atomOwner ⟨12146,by decide⟩) 140 (⟨18458321,26214400,by decide,by decide⟩ : ℚ) (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12146_0_0v (by simp) n12146_0_0t2
private theorem n12146_0_0j3 : SpanFeatureComponent (atomOwner ⟨12146,by decide⟩) 140 (⟨18458321,26214400,by decide,by decide⟩ : ℚ) (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12146_0_0v (by simp) n12146_0_0t3
private theorem n12146_0_0j5 : SpanFeatureComponent (atomOwner ⟨12146,by decide⟩) 140 (⟨18458321,26214400,by decide,by decide⟩ : ℚ) (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12146_0_0v (by simp) n12146_0_0t5
private theorem n12146_0_0j6 : SpanFeatureComponent (atomOwner ⟨12146,by decide⟩) 140 (⟨18458321,26214400,by decide,by decide⟩ : ℚ) (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12146_0_0v (fun _ => activeSpan140) n12146_0_0t6
private theorem n12146_0_0j7 : SpanFeatureComponent (atomOwner ⟨12146,by decide⟩) 140 (⟨18458321,26214400,by decide,by decide⟩ : ℚ) (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12146_0_0v (by simp) n12146_0_0t7
private theorem n12146_0_0j8 : SpanFeatureComponent (atomOwner ⟨12146,by decide⟩) 140 (⟨18458321,26214400,by decide,by decide⟩ : ℚ) (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12146_0_0v (by simp) n12146_0_0t8
private theorem n12146_0_0j9 : SpanFeatureComponent (atomOwner ⟨12146,by decide⟩) 140 (⟨18458321,26214400,by decide,by decide⟩ : ℚ) (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12146_0_0v (by simp) n12146_0_0t9
private theorem n12146_0_0j4 : SpanFeatureComponent (atomOwner ⟨12146,by decide⟩) 140 (⟨18458321,26214400,by decide,by decide⟩ : ℚ) (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12146_valid endpointValue12147_valid endpointPass12146_4
private theorem n12146_0_0j10 : SpanFeatureComponent (atomOwner ⟨12146,by decide⟩) 140 (⟨18458321,26214400,by decide,by decide⟩ : ℚ) (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12146_valid endpointValue12147_valid endpointPass12146_10
theorem atomReplay12146 : Numerics.SpanFeatureBounds (atomOwner ⟨12146,by decide⟩) (atomSpan ⟨12146,by decide⟩) (atomLeft ⟨12146,by decide⟩) (atomRight ⟨12146,by decide⟩) := by
  have hs : atomSpan ⟨12146,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12146,by decide⟩ = (⟨18458321,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12146,by decide⟩ = (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12146_0_0j0
  · exact n12146_0_0j1
  · exact n12146_0_0j2
  · exact n12146_0_0j3
  · exact n12146_0_0j4
  · exact n12146_0_0j5
  · exact n12146_0_0j6
  · exact n12146_0_0j7
  · exact n12146_0_0j8
  · exact n12146_0_0j9
  · exact n12146_0_0j10
private theorem n12147_0_0j0 : SpanFeatureComponent (atomOwner ⟨12147,by decide⟩) 140 (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12147_0_0v (by simp) n12147_0_0t0
private theorem n12147_0_0j1 : SpanFeatureComponent (atomOwner ⟨12147,by decide⟩) 140 (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12147_0_0v (by simp) n12147_0_0t1
private theorem n12147_0_0j2 : SpanFeatureComponent (atomOwner ⟨12147,by decide⟩) 140 (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12147_0_0v (by simp) n12147_0_0t2
private theorem n12147_0_0j3 : SpanFeatureComponent (atomOwner ⟨12147,by decide⟩) 140 (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12147_0_0v (by simp) n12147_0_0t3
private theorem n12147_0_0j5 : SpanFeatureComponent (atomOwner ⟨12147,by decide⟩) 140 (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12147_0_0v (by simp) n12147_0_0t5
private theorem n12147_0_0j6 : SpanFeatureComponent (atomOwner ⟨12147,by decide⟩) 140 (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12147_0_0v (fun _ => activeSpan140) n12147_0_0t6
private theorem n12147_0_0j7 : SpanFeatureComponent (atomOwner ⟨12147,by decide⟩) 140 (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12147_0_0v (by simp) n12147_0_0t7
private theorem n12147_0_0j8 : SpanFeatureComponent (atomOwner ⟨12147,by decide⟩) 140 (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12147_0_0v (by simp) n12147_0_0t8
private theorem n12147_0_0j9 : SpanFeatureComponent (atomOwner ⟨12147,by decide⟩) 140 (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12147_0_0v (by simp) n12147_0_0t9
private theorem n12147_0_0j4 : SpanFeatureComponent (atomOwner ⟨12147,by decide⟩) 140 (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12147_valid endpointValue12148_valid endpointPass12147_4
private theorem n12147_0_0j10 : SpanFeatureComponent (atomOwner ⟨12147,by decide⟩) 140 (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12147_valid endpointValue12148_valid endpointPass12147_10
theorem atomReplay12147 : Numerics.SpanFeatureBounds (atomOwner ⟨12147,by decide⟩) (atomSpan ⟨12147,by decide⟩) (atomLeft ⟨12147,by decide⟩) (atomRight ⟨12147,by decide⟩) := by
  have hs : atomSpan ⟨12147,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12147,by decide⟩ = (⟨6379264663,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12147,by decide⟩ = (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12147_0_0j0
  · exact n12147_0_0j1
  · exact n12147_0_0j2
  · exact n12147_0_0j3
  · exact n12147_0_0j4
  · exact n12147_0_0j5
  · exact n12147_0_0j6
  · exact n12147_0_0j7
  · exact n12147_0_0j8
  · exact n12147_0_0j9
  · exact n12147_0_0j10
private theorem n12148_0_0j0 : SpanFeatureComponent (atomOwner ⟨12148,by decide⟩) 140 (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) (⟨236274143,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12148_0_0v (by simp) n12148_0_0t0
private theorem n12148_0_0j1 : SpanFeatureComponent (atomOwner ⟨12148,by decide⟩) 140 (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) (⟨236274143,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12148_0_0v (by simp) n12148_0_0t1
private theorem n12148_0_0j2 : SpanFeatureComponent (atomOwner ⟨12148,by decide⟩) 140 (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) (⟨236274143,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12148_0_0v (by simp) n12148_0_0t2
private theorem n12148_0_0j3 : SpanFeatureComponent (atomOwner ⟨12148,by decide⟩) 140 (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) (⟨236274143,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12148_0_0v (by simp) n12148_0_0t3
private theorem n12148_0_0j5 : SpanFeatureComponent (atomOwner ⟨12148,by decide⟩) 140 (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) (⟨236274143,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12148_0_0v (by simp) n12148_0_0t5
private theorem n12148_0_0j6 : SpanFeatureComponent (atomOwner ⟨12148,by decide⟩) 140 (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) (⟨236274143,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12148_0_0v (fun _ => activeSpan140) n12148_0_0t6
private theorem n12148_0_0j7 : SpanFeatureComponent (atomOwner ⟨12148,by decide⟩) 140 (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) (⟨236274143,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12148_0_0v (by simp) n12148_0_0t7
private theorem n12148_0_0j8 : SpanFeatureComponent (atomOwner ⟨12148,by decide⟩) 140 (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) (⟨236274143,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12148_0_0v (by simp) n12148_0_0t8
private theorem n12148_0_0j9 : SpanFeatureComponent (atomOwner ⟨12148,by decide⟩) 140 (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) (⟨236274143,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12148_0_0v (by simp) n12148_0_0t9
private theorem n12148_0_0j4 : SpanFeatureComponent (atomOwner ⟨12148,by decide⟩) 140 (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) (⟨236274143,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12148_valid endpointValue12149_valid endpointPass12148_4
private theorem n12148_0_0j10 : SpanFeatureComponent (atomOwner ⟨12148,by decide⟩) 140 (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) (⟨236274143,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12148_valid endpointValue12149_valid endpointPass12148_10
theorem atomReplay12148 : Numerics.SpanFeatureBounds (atomOwner ⟨12148,by decide⟩) (atomSpan ⟨12148,by decide⟩) (atomLeft ⟨12148,by decide⟩) (atomRight ⟨12148,by decide⟩) := by
  have hs : atomSpan ⟨12148,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12148,by decide⟩ = (⟨3987083357,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12148,by decide⟩ = (⟨236274143,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12148_0_0j0
  · exact n12148_0_0j1
  · exact n12148_0_0j2
  · exact n12148_0_0j3
  · exact n12148_0_0j4
  · exact n12148_0_0j5
  · exact n12148_0_0j6
  · exact n12148_0_0j7
  · exact n12148_0_0j8
  · exact n12148_0_0j9
  · exact n12148_0_0j10
private theorem n12149_0_0j0 : SpanFeatureComponent (atomOwner ⟨12149,by decide⟩) 140 (⟨236274143,335544320,by decide,by decide⟩ : ℚ) (⟨62299513,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12149_0_0v (by simp) n12149_0_0t0
private theorem n12149_0_0j1 : SpanFeatureComponent (atomOwner ⟨12149,by decide⟩) 140 (⟨236274143,335544320,by decide,by decide⟩ : ℚ) (⟨62299513,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12149_0_0v (by simp) n12149_0_0t1
private theorem n12149_0_0j2 : SpanFeatureComponent (atomOwner ⟨12149,by decide⟩) 140 (⟨236274143,335544320,by decide,by decide⟩ : ℚ) (⟨62299513,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12149_0_0v (by simp) n12149_0_0t2
private theorem n12149_0_0j3 : SpanFeatureComponent (atomOwner ⟨12149,by decide⟩) 140 (⟨236274143,335544320,by decide,by decide⟩ : ℚ) (⟨62299513,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12149_0_0v (by simp) n12149_0_0t3
private theorem n12149_0_0j5 : SpanFeatureComponent (atomOwner ⟨12149,by decide⟩) 140 (⟨236274143,335544320,by decide,by decide⟩ : ℚ) (⟨62299513,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12149_0_0v (by simp) n12149_0_0t5
private theorem n12149_0_0j6 : SpanFeatureComponent (atomOwner ⟨12149,by decide⟩) 140 (⟨236274143,335544320,by decide,by decide⟩ : ℚ) (⟨62299513,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12149_0_0v (fun _ => activeSpan140) n12149_0_0t6
private theorem n12149_0_0j7 : SpanFeatureComponent (atomOwner ⟨12149,by decide⟩) 140 (⟨236274143,335544320,by decide,by decide⟩ : ℚ) (⟨62299513,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12149_0_0v (by simp) n12149_0_0t7
private theorem n12149_0_0j8 : SpanFeatureComponent (atomOwner ⟨12149,by decide⟩) 140 (⟨236274143,335544320,by decide,by decide⟩ : ℚ) (⟨62299513,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12149_0_0v (by simp) n12149_0_0t8
private theorem n12149_0_0j9 : SpanFeatureComponent (atomOwner ⟨12149,by decide⟩) 140 (⟨236274143,335544320,by decide,by decide⟩ : ℚ) (⟨62299513,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12149_0_0v (by simp) n12149_0_0t9
private theorem n12149_0_0j4 : SpanFeatureComponent (atomOwner ⟨12149,by decide⟩) 140 (⟨236274143,335544320,by decide,by decide⟩ : ℚ) (⟨62299513,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12149_valid endpointValue12150_valid endpointPass12149_4
private theorem n12149_0_0j10 : SpanFeatureComponent (atomOwner ⟨12149,by decide⟩) 140 (⟨236274143,335544320,by decide,by decide⟩ : ℚ) (⟨62299513,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12149_valid endpointValue12150_valid endpointPass12149_10
theorem atomReplay12149 : Numerics.SpanFeatureBounds (atomOwner ⟨12149,by decide⟩) (atomSpan ⟨12149,by decide⟩) (atomLeft ⟨12149,by decide⟩) (atomRight ⟨12149,by decide⟩) := by
  have hs : atomSpan ⟨12149,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12149,by decide⟩ = (⟨236274143,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12149,by decide⟩ = (⟨62299513,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12149_0_0j0
  · exact n12149_0_0j1
  · exact n12149_0_0j2
  · exact n12149_0_0j3
  · exact n12149_0_0j4
  · exact n12149_0_0j5
  · exact n12149_0_0j6
  · exact n12149_0_0j7
  · exact n12149_0_0j8
  · exact n12149_0_0j9
  · exact n12149_0_0j10
private theorem n12150_0_0j0 : SpanFeatureComponent (atomOwner ⟨12150,by decide⟩) 140 (⟨62299513,88473600,by decide,by decide⟩ : ℚ) (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12150_0_0v (by simp) n12150_0_0t0
private theorem n12150_0_0j1 : SpanFeatureComponent (atomOwner ⟨12150,by decide⟩) 140 (⟨62299513,88473600,by decide,by decide⟩ : ℚ) (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12150_0_0v (by simp) n12150_0_0t1
private theorem n12150_0_0j2 : SpanFeatureComponent (atomOwner ⟨12150,by decide⟩) 140 (⟨62299513,88473600,by decide,by decide⟩ : ℚ) (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12150_0_0v (by simp) n12150_0_0t2
private theorem n12150_0_0j3 : SpanFeatureComponent (atomOwner ⟨12150,by decide⟩) 140 (⟨62299513,88473600,by decide,by decide⟩ : ℚ) (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12150_0_0v (by simp) n12150_0_0t3
private theorem n12150_0_0j5 : SpanFeatureComponent (atomOwner ⟨12150,by decide⟩) 140 (⟨62299513,88473600,by decide,by decide⟩ : ℚ) (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12150_0_0v (by simp) n12150_0_0t5
private theorem n12150_0_0j6 : SpanFeatureComponent (atomOwner ⟨12150,by decide⟩) 140 (⟨62299513,88473600,by decide,by decide⟩ : ℚ) (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12150_0_0v (fun _ => activeSpan140) n12150_0_0t6
private theorem n12150_0_0j7 : SpanFeatureComponent (atomOwner ⟨12150,by decide⟩) 140 (⟨62299513,88473600,by decide,by decide⟩ : ℚ) (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12150_0_0v (by simp) n12150_0_0t7
private theorem n12150_0_0j8 : SpanFeatureComponent (atomOwner ⟨12150,by decide⟩) 140 (⟨62299513,88473600,by decide,by decide⟩ : ℚ) (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12150_0_0v (by simp) n12150_0_0t8
private theorem n12150_0_0j9 : SpanFeatureComponent (atomOwner ⟨12150,by decide⟩) 140 (⟨62299513,88473600,by decide,by decide⟩ : ℚ) (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12150_0_0v (by simp) n12150_0_0t9
private theorem n12150_0_0j4 : SpanFeatureComponent (atomOwner ⟨12150,by decide⟩) 140 (⟨62299513,88473600,by decide,by decide⟩ : ℚ) (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12150_valid endpointValue12151_valid endpointPass12150_4
private theorem n12150_0_0j10 : SpanFeatureComponent (atomOwner ⟨12150,by decide⟩) 140 (⟨62299513,88473600,by decide,by decide⟩ : ℚ) (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12150_valid endpointValue12151_valid endpointPass12150_10
theorem atomReplay12150 : Numerics.SpanFeatureBounds (atomOwner ⟨12150,by decide⟩) (atomSpan ⟨12150,by decide⟩) (atomLeft ⟨12150,by decide⟩) (atomRight ⟨12150,by decide⟩) := by
  have hs : atomSpan ⟨12150,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12150,by decide⟩ = (⟨62299513,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12150,by decide⟩ = (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12150_0_0j0
  · exact n12150_0_0j1
  · exact n12150_0_0j2
  · exact n12150_0_0j3
  · exact n12150_0_0j4
  · exact n12150_0_0j5
  · exact n12150_0_0j6
  · exact n12150_0_0j7
  · exact n12150_0_0j8
  · exact n12150_0_0j9
  · exact n12150_0_0j10
private theorem n12151_0_0j0 : SpanFeatureComponent (atomOwner ⟨12151,by decide⟩) 140 (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) (⟨29535213,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12151_0_0v (by simp) n12151_0_0t0
private theorem n12151_0_0j1 : SpanFeatureComponent (atomOwner ⟨12151,by decide⟩) 140 (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) (⟨29535213,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12151_0_0v (by simp) n12151_0_0t1
private theorem n12151_0_0j2 : SpanFeatureComponent (atomOwner ⟨12151,by decide⟩) 140 (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) (⟨29535213,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12151_0_0v (by simp) n12151_0_0t2
private theorem n12151_0_0j3 : SpanFeatureComponent (atomOwner ⟨12151,by decide⟩) 140 (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) (⟨29535213,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12151_0_0v (by simp) n12151_0_0t3
private theorem n12151_0_0j5 : SpanFeatureComponent (atomOwner ⟨12151,by decide⟩) 140 (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) (⟨29535213,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12151_0_0v (by simp) n12151_0_0t5
private theorem n12151_0_0j6 : SpanFeatureComponent (atomOwner ⟨12151,by decide⟩) 140 (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) (⟨29535213,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12151_0_0v (fun _ => activeSpan140) n12151_0_0t6
private theorem n12151_0_0j7 : SpanFeatureComponent (atomOwner ⟨12151,by decide⟩) 140 (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) (⟨29535213,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12151_0_0v (by simp) n12151_0_0t7
private theorem n12151_0_0j8 : SpanFeatureComponent (atomOwner ⟨12151,by decide⟩) 140 (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) (⟨29535213,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12151_0_0v (by simp) n12151_0_0t8
private theorem n12151_0_0j9 : SpanFeatureComponent (atomOwner ⟨12151,by decide⟩) 140 (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) (⟨29535213,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12151_0_0v (by simp) n12151_0_0t9
private theorem n12151_0_0j4 : SpanFeatureComponent (atomOwner ⟨12151,by decide⟩) 140 (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) (⟨29535213,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12151_valid endpointValue12152_valid endpointPass12151_4
private theorem n12151_0_0j10 : SpanFeatureComponent (atomOwner ⟨12151,by decide⟩) 140 (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) (⟨29535213,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12151_valid endpointValue12152_valid endpointPass12151_10
theorem atomReplay12151 : Numerics.SpanFeatureBounds (atomOwner ⟨12151,by decide⟩) (atomSpan ⟨12151,by decide⟩) (atomLeft ⟨12151,by decide⟩) (atomRight ⟨12151,by decide⟩) := by
  have hs : atomSpan ⟨12151,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12151,by decide⟩ = (⟨31897690903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12151,by decide⟩ = (⟨29535213,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12151_0_0j0
  · exact n12151_0_0j1
  · exact n12151_0_0j2
  · exact n12151_0_0j3
  · exact n12151_0_0j4
  · exact n12151_0_0j5
  · exact n12151_0_0j6
  · exact n12151_0_0j7
  · exact n12151_0_0j8
  · exact n12151_0_0j9
  · exact n12151_0_0j10
private theorem n12152_0_0j0 : SpanFeatureComponent (atomOwner ⟨12152,by decide⟩) 140 (⟨29535213,41943040,by decide,by decide⟩ : ℚ) (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12152_0_0v (by simp) n12152_0_0t0
private theorem n12152_0_0j1 : SpanFeatureComponent (atomOwner ⟨12152,by decide⟩) 140 (⟨29535213,41943040,by decide,by decide⟩ : ℚ) (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12152_0_0v (by simp) n12152_0_0t1
private theorem n12152_0_0j2 : SpanFeatureComponent (atomOwner ⟨12152,by decide⟩) 140 (⟨29535213,41943040,by decide,by decide⟩ : ℚ) (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12152_0_0v (by simp) n12152_0_0t2
private theorem n12152_0_0j3 : SpanFeatureComponent (atomOwner ⟨12152,by decide⟩) 140 (⟨29535213,41943040,by decide,by decide⟩ : ℚ) (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12152_0_0v (by simp) n12152_0_0t3
private theorem n12152_0_0j5 : SpanFeatureComponent (atomOwner ⟨12152,by decide⟩) 140 (⟨29535213,41943040,by decide,by decide⟩ : ℚ) (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12152_0_0v (by simp) n12152_0_0t5
private theorem n12152_0_0j6 : SpanFeatureComponent (atomOwner ⟨12152,by decide⟩) 140 (⟨29535213,41943040,by decide,by decide⟩ : ℚ) (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12152_0_0v (fun _ => activeSpan140) n12152_0_0t6
private theorem n12152_0_0j7 : SpanFeatureComponent (atomOwner ⟨12152,by decide⟩) 140 (⟨29535213,41943040,by decide,by decide⟩ : ℚ) (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12152_0_0v (by simp) n12152_0_0t7
private theorem n12152_0_0j8 : SpanFeatureComponent (atomOwner ⟨12152,by decide⟩) 140 (⟨29535213,41943040,by decide,by decide⟩ : ℚ) (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12152_0_0v (by simp) n12152_0_0t8
private theorem n12152_0_0j9 : SpanFeatureComponent (atomOwner ⟨12152,by decide⟩) 140 (⟨29535213,41943040,by decide,by decide⟩ : ℚ) (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12152_0_0v (by simp) n12152_0_0t9
private theorem n12152_0_0j4 : SpanFeatureComponent (atomOwner ⟨12152,by decide⟩) 140 (⟨29535213,41943040,by decide,by decide⟩ : ℚ) (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12152_valid endpointValue12153_valid endpointPass12152_4
private theorem n12152_0_0j10 : SpanFeatureComponent (atomOwner ⟨12152,by decide⟩) 140 (⟨29535213,41943040,by decide,by decide⟩ : ℚ) (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12152_valid endpointValue12153_valid endpointPass12152_10
theorem atomReplay12152 : Numerics.SpanFeatureBounds (atomOwner ⟨12152,by decide⟩) (atomSpan ⟨12152,by decide⟩) (atomLeft ⟨12152,by decide⟩) (atomRight ⟨12152,by decide⟩) := by
  have hs : atomSpan ⟨12152,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12152,by decide⟩ = (⟨29535213,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12152,by decide⟩ = (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12152_0_0j0
  · exact n12152_0_0j1
  · exact n12152_0_0j2
  · exact n12152_0_0j3
  · exact n12152_0_0j4
  · exact n12152_0_0j5
  · exact n12152_0_0j6
  · exact n12152_0_0j7
  · exact n12152_0_0j8
  · exact n12152_0_0j9
  · exact n12152_0_0j10
private theorem n12153_0_0j0 : SpanFeatureComponent (atomOwner ⟨12153,by decide⟩) 140 (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) (⟨99683453,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12153_0_0v (by simp) n12153_0_0t0
private theorem n12153_0_0j1 : SpanFeatureComponent (atomOwner ⟨12153,by decide⟩) 140 (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) (⟨99683453,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12153_0_0v (by simp) n12153_0_0t1
private theorem n12153_0_0j2 : SpanFeatureComponent (atomOwner ⟨12153,by decide⟩) 140 (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) (⟨99683453,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12153_0_0v (by simp) n12153_0_0t2
private theorem n12153_0_0j3 : SpanFeatureComponent (atomOwner ⟨12153,by decide⟩) 140 (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) (⟨99683453,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12153_0_0v (by simp) n12153_0_0t3
private theorem n12153_0_0j5 : SpanFeatureComponent (atomOwner ⟨12153,by decide⟩) 140 (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) (⟨99683453,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12153_0_0v (by simp) n12153_0_0t5
private theorem n12153_0_0j6 : SpanFeatureComponent (atomOwner ⟨12153,by decide⟩) 140 (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) (⟨99683453,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12153_0_0v (fun _ => activeSpan140) n12153_0_0t6
private theorem n12153_0_0j7 : SpanFeatureComponent (atomOwner ⟨12153,by decide⟩) 140 (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) (⟨99683453,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12153_0_0v (by simp) n12153_0_0t7
private theorem n12153_0_0j8 : SpanFeatureComponent (atomOwner ⟨12153,by decide⟩) 140 (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) (⟨99683453,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12153_0_0v (by simp) n12153_0_0t8
private theorem n12153_0_0j9 : SpanFeatureComponent (atomOwner ⟨12153,by decide⟩) 140 (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) (⟨99683453,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12153_0_0v (by simp) n12153_0_0t9
private theorem n12153_0_0j4 : SpanFeatureComponent (atomOwner ⟨12153,by decide⟩) 140 (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) (⟨99683453,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12153_valid endpointValue12154_valid endpointPass12153_4
private theorem n12153_0_0j10 : SpanFeatureComponent (atomOwner ⟨12153,by decide⟩) 140 (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) (⟨99683453,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12153_valid endpointValue12154_valid endpointPass12153_10
theorem atomReplay12153 : Numerics.SpanFeatureBounds (atomOwner ⟨12153,by decide⟩) (atomSpan ⟨12153,by decide⟩) (atomLeft ⟨12153,by decide⟩) (atomRight ⟨12153,by decide⟩) := by
  have hs : atomSpan ⟨12153,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12153,by decide⟩ = (⟨31898368061,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12153,by decide⟩ = (⟨99683453,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12153_0_0j0
  · exact n12153_0_0j1
  · exact n12153_0_0j2
  · exact n12153_0_0j3
  · exact n12153_0_0j4
  · exact n12153_0_0j5
  · exact n12153_0_0j6
  · exact n12153_0_0j7
  · exact n12153_0_0j8
  · exact n12153_0_0j9
  · exact n12153_0_0j10
private theorem n12154_0_0j0 : SpanFeatureComponent (atomOwner ⟨12154,by decide⟩) 140 (⟨99683453,141557760,by decide,by decide⟩ : ℚ) (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12154_0_0v (by simp) n12154_0_0t0
private theorem n12154_0_0j1 : SpanFeatureComponent (atomOwner ⟨12154,by decide⟩) 140 (⟨99683453,141557760,by decide,by decide⟩ : ℚ) (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12154_0_0v (by simp) n12154_0_0t1
private theorem n12154_0_0j2 : SpanFeatureComponent (atomOwner ⟨12154,by decide⟩) 140 (⟨99683453,141557760,by decide,by decide⟩ : ℚ) (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12154_0_0v (by simp) n12154_0_0t2
private theorem n12154_0_0j3 : SpanFeatureComponent (atomOwner ⟨12154,by decide⟩) 140 (⟨99683453,141557760,by decide,by decide⟩ : ℚ) (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12154_0_0v (by simp) n12154_0_0t3
private theorem n12154_0_0j5 : SpanFeatureComponent (atomOwner ⟨12154,by decide⟩) 140 (⟨99683453,141557760,by decide,by decide⟩ : ℚ) (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12154_0_0v (by simp) n12154_0_0t5
private theorem n12154_0_0j6 : SpanFeatureComponent (atomOwner ⟨12154,by decide⟩) 140 (⟨99683453,141557760,by decide,by decide⟩ : ℚ) (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12154_0_0v (fun _ => activeSpan140) n12154_0_0t6
private theorem n12154_0_0j7 : SpanFeatureComponent (atomOwner ⟨12154,by decide⟩) 140 (⟨99683453,141557760,by decide,by decide⟩ : ℚ) (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12154_0_0v (by simp) n12154_0_0t7
private theorem n12154_0_0j8 : SpanFeatureComponent (atomOwner ⟨12154,by decide⟩) 140 (⟨99683453,141557760,by decide,by decide⟩ : ℚ) (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12154_0_0v (by simp) n12154_0_0t8
private theorem n12154_0_0j9 : SpanFeatureComponent (atomOwner ⟨12154,by decide⟩) 140 (⟨99683453,141557760,by decide,by decide⟩ : ℚ) (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12154_0_0v (by simp) n12154_0_0t9
private theorem n12154_0_0j4 : SpanFeatureComponent (atomOwner ⟨12154,by decide⟩) 140 (⟨99683453,141557760,by decide,by decide⟩ : ℚ) (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12154_valid endpointValue12155_valid endpointPass12154_4
private theorem n12154_0_0j10 : SpanFeatureComponent (atomOwner ⟨12154,by decide⟩) 140 (⟨99683453,141557760,by decide,by decide⟩ : ℚ) (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12154_valid endpointValue12155_valid endpointPass12154_10
theorem atomReplay12154 : Numerics.SpanFeatureBounds (atomOwner ⟨12154,by decide⟩) (atomSpan ⟨12154,by decide⟩) (atomLeft ⟨12154,by decide⟩) (atomRight ⟨12154,by decide⟩) := by
  have hs : atomSpan ⟨12154,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12154,by decide⟩ = (⟨99683453,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12154,by decide⟩ = (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12154_0_0j0
  · exact n12154_0_0j1
  · exact n12154_0_0j2
  · exact n12154_0_0j3
  · exact n12154_0_0j4
  · exact n12154_0_0j5
  · exact n12154_0_0j6
  · exact n12154_0_0j7
  · exact n12154_0_0j8
  · exact n12154_0_0j9
  · exact n12154_0_0j10
private theorem n12155_0_0j0 : SpanFeatureComponent (atomOwner ⟨12155,by decide⟩) 140 (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12155_0_0v (by simp) n12155_0_0t0
private theorem n12155_0_0j1 : SpanFeatureComponent (atomOwner ⟨12155,by decide⟩) 140 (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12155_0_0v (by simp) n12155_0_0t1
private theorem n12155_0_0j2 : SpanFeatureComponent (atomOwner ⟨12155,by decide⟩) 140 (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12155_0_0v (by simp) n12155_0_0t2
private theorem n12155_0_0j3 : SpanFeatureComponent (atomOwner ⟨12155,by decide⟩) 140 (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12155_0_0v (by simp) n12155_0_0t3
private theorem n12155_0_0j5 : SpanFeatureComponent (atomOwner ⟨12155,by decide⟩) 140 (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12155_0_0v (by simp) n12155_0_0t5
private theorem n12155_0_0j6 : SpanFeatureComponent (atomOwner ⟨12155,by decide⟩) 140 (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12155_0_0v (fun _ => activeSpan140) n12155_0_0t6
private theorem n12155_0_0j7 : SpanFeatureComponent (atomOwner ⟨12155,by decide⟩) 140 (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12155_0_0v (by simp) n12155_0_0t7
private theorem n12155_0_0j8 : SpanFeatureComponent (atomOwner ⟨12155,by decide⟩) 140 (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12155_0_0v (by simp) n12155_0_0t8
private theorem n12155_0_0j9 : SpanFeatureComponent (atomOwner ⟨12155,by decide⟩) 140 (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12155_0_0v (by simp) n12155_0_0t9
private theorem n12155_0_0j4 : SpanFeatureComponent (atomOwner ⟨12155,by decide⟩) 140 (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12155_valid endpointValue12156_valid endpointPass12155_4
private theorem n12155_0_0j10 : SpanFeatureComponent (atomOwner ⟨12155,by decide⟩) 140 (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12155_valid endpointValue12156_valid endpointPass12155_10
theorem atomReplay12155 : Numerics.SpanFeatureBounds (atomOwner ⟨12155,by decide⟩) (atomSpan ⟨12155,by decide⟩) (atomLeft ⟨12155,by decide⟩) (atomRight ⟨12155,by decide⟩) := by
  have hs : atomSpan ⟨12155,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12155,by decide⟩ = (⟨1181445953,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12155,by decide⟩ = (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12155_0_0j0
  · exact n12155_0_0j1
  · exact n12155_0_0j2
  · exact n12155_0_0j3
  · exact n12155_0_0j4
  · exact n12155_0_0j5
  · exact n12155_0_0j6
  · exact n12155_0_0j7
  · exact n12155_0_0j8
  · exact n12155_0_0j9
  · exact n12155_0_0j10
private theorem n12156_0_0j0 : SpanFeatureComponent (atomOwner ⟨12156,by decide⟩) 140 (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12156_0_0v (by simp) n12156_0_0t0
private theorem n12156_0_0j1 : SpanFeatureComponent (atomOwner ⟨12156,by decide⟩) 140 (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12156_0_0v (by simp) n12156_0_0t1
private theorem n12156_0_0j2 : SpanFeatureComponent (atomOwner ⟨12156,by decide⟩) 140 (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12156_0_0v (by simp) n12156_0_0t2
private theorem n12156_0_0j3 : SpanFeatureComponent (atomOwner ⟨12156,by decide⟩) 140 (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12156_0_0v (by simp) n12156_0_0t3
private theorem n12156_0_0j5 : SpanFeatureComponent (atomOwner ⟨12156,by decide⟩) 140 (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12156_0_0v (by simp) n12156_0_0t5
private theorem n12156_0_0j6 : SpanFeatureComponent (atomOwner ⟨12156,by decide⟩) 140 (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12156_0_0v (fun _ => activeSpan140) n12156_0_0t6
private theorem n12156_0_0j7 : SpanFeatureComponent (atomOwner ⟨12156,by decide⟩) 140 (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12156_0_0v (by simp) n12156_0_0t7
private theorem n12156_0_0j8 : SpanFeatureComponent (atomOwner ⟨12156,by decide⟩) 140 (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12156_0_0v (by simp) n12156_0_0t8
private theorem n12156_0_0j9 : SpanFeatureComponent (atomOwner ⟨12156,by decide⟩) 140 (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12156_0_0v (by simp) n12156_0_0t9
private theorem n12156_0_0j4 : SpanFeatureComponent (atomOwner ⟨12156,by decide⟩) 140 (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12156_valid endpointValue12157_valid endpointPass12156_4
private theorem n12156_0_0j10 : SpanFeatureComponent (atomOwner ⟨12156,by decide⟩) 140 (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12156_valid endpointValue12157_valid endpointPass12156_10
theorem atomReplay12156 : Numerics.SpanFeatureBounds (atomOwner ⟨12156,by decide⟩) (atomSpan ⟨12156,by decide⟩) (atomLeft ⟨12156,by decide⟩) (atomRight ⟨12156,by decide⟩) := by
  have hs : atomSpan ⟨12156,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12156,by decide⟩ = (⟨3987421921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12156,by decide⟩ = (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12156_0_0j0
  · exact n12156_0_0j1
  · exact n12156_0_0j2
  · exact n12156_0_0j3
  · exact n12156_0_0j4
  · exact n12156_0_0j5
  · exact n12156_0_0j6
  · exact n12156_0_0j7
  · exact n12156_0_0j8
  · exact n12156_0_0j9
  · exact n12156_0_0j10
private theorem n12157_0_0j0 : SpanFeatureComponent (atomOwner ⟨12157,by decide⟩) 140 (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) (⟨4507,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12157_0_0v (by simp) n12157_0_0t0
private theorem n12157_0_0j1 : SpanFeatureComponent (atomOwner ⟨12157,by decide⟩) 140 (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) (⟨4507,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12157_0_0v (by simp) n12157_0_0t1
private theorem n12157_0_0j2 : SpanFeatureComponent (atomOwner ⟨12157,by decide⟩) 140 (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) (⟨4507,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12157_0_0v (by simp) n12157_0_0t2
private theorem n12157_0_0j3 : SpanFeatureComponent (atomOwner ⟨12157,by decide⟩) 140 (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) (⟨4507,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12157_0_0v (by simp) n12157_0_0t3
private theorem n12157_0_0j5 : SpanFeatureComponent (atomOwner ⟨12157,by decide⟩) 140 (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) (⟨4507,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12157_0_0v (by simp) n12157_0_0t5
private theorem n12157_0_0j6 : SpanFeatureComponent (atomOwner ⟨12157,by decide⟩) 140 (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) (⟨4507,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12157_0_0v (fun _ => activeSpan140) n12157_0_0t6
private theorem n12157_0_0j7 : SpanFeatureComponent (atomOwner ⟨12157,by decide⟩) 140 (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) (⟨4507,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12157_0_0v (by simp) n12157_0_0t7
private theorem n12157_0_0j8 : SpanFeatureComponent (atomOwner ⟨12157,by decide⟩) 140 (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) (⟨4507,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12157_0_0v (by simp) n12157_0_0t8
private theorem n12157_0_0j9 : SpanFeatureComponent (atomOwner ⟨12157,by decide⟩) 140 (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) (⟨4507,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12157_0_0v (by simp) n12157_0_0t9
private theorem n12157_0_0j4 : SpanFeatureComponent (atomOwner ⟨12157,by decide⟩) 140 (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) (⟨4507,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12157_valid endpointValue12158_valid endpointPass12157_4
private theorem n12157_0_0j10 : SpanFeatureComponent (atomOwner ⟨12157,by decide⟩) 140 (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) (⟨4507,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12157_valid endpointValue12158_valid endpointPass12157_10
theorem atomReplay12157 : Numerics.SpanFeatureBounds (atomOwner ⟨12157,by decide⟩) (atomSpan ⟨12157,by decide⟩) (atomLeft ⟨12157,by decide⟩) (atomRight ⟨12157,by decide⟩) := by
  have hs : atomSpan ⟨12157,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12157,by decide⟩ = (⟨6379941773,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12157,by decide⟩ = (⟨4507,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12157_0_0j0
  · exact n12157_0_0j1
  · exact n12157_0_0j2
  · exact n12157_0_0j3
  · exact n12157_0_0j4
  · exact n12157_0_0j5
  · exact n12157_0_0j6
  · exact n12157_0_0j7
  · exact n12157_0_0j8
  · exact n12157_0_0j9
  · exact n12157_0_0j10
private theorem n12158_0_0j0 : SpanFeatureComponent (atomOwner ⟨12158,by decide⟩) 140 (⟨4507,6400,by decide,by decide⟩ : ℚ) (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12158_0_0v (by simp) n12158_0_0t0
private theorem n12158_0_0j1 : SpanFeatureComponent (atomOwner ⟨12158,by decide⟩) 140 (⟨4507,6400,by decide,by decide⟩ : ℚ) (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12158_0_0v (by simp) n12158_0_0t1
private theorem n12158_0_0j2 : SpanFeatureComponent (atomOwner ⟨12158,by decide⟩) 140 (⟨4507,6400,by decide,by decide⟩ : ℚ) (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12158_0_0v (by simp) n12158_0_0t2
private theorem n12158_0_0j3 : SpanFeatureComponent (atomOwner ⟨12158,by decide⟩) 140 (⟨4507,6400,by decide,by decide⟩ : ℚ) (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12158_0_0v (by simp) n12158_0_0t3
private theorem n12158_0_0j5 : SpanFeatureComponent (atomOwner ⟨12158,by decide⟩) 140 (⟨4507,6400,by decide,by decide⟩ : ℚ) (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12158_0_0v (by simp) n12158_0_0t5
private theorem n12158_0_0j6 : SpanFeatureComponent (atomOwner ⟨12158,by decide⟩) 140 (⟨4507,6400,by decide,by decide⟩ : ℚ) (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12158_0_0v (fun _ => activeSpan140) n12158_0_0t6
private theorem n12158_0_0j7 : SpanFeatureComponent (atomOwner ⟨12158,by decide⟩) 140 (⟨4507,6400,by decide,by decide⟩ : ℚ) (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12158_0_0v (by simp) n12158_0_0t7
private theorem n12158_0_0j8 : SpanFeatureComponent (atomOwner ⟨12158,by decide⟩) 140 (⟨4507,6400,by decide,by decide⟩ : ℚ) (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12158_0_0v (by simp) n12158_0_0t8
private theorem n12158_0_0j9 : SpanFeatureComponent (atomOwner ⟨12158,by decide⟩) 140 (⟨4507,6400,by decide,by decide⟩ : ℚ) (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12158_0_0v (by simp) n12158_0_0t9
private theorem n12158_0_0j4 : SpanFeatureComponent (atomOwner ⟨12158,by decide⟩) 140 (⟨4507,6400,by decide,by decide⟩ : ℚ) (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12158_valid endpointValue12159_valid endpointPass12158_4
private theorem n12158_0_0j10 : SpanFeatureComponent (atomOwner ⟨12158,by decide⟩) 140 (⟨4507,6400,by decide,by decide⟩ : ℚ) (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12158_valid endpointValue12159_valid endpointPass12158_10
theorem atomReplay12158 : Numerics.SpanFeatureBounds (atomOwner ⟨12158,by decide⟩) (atomSpan ⟨12158,by decide⟩) (atomLeft ⟨12158,by decide⟩) (atomRight ⟨12158,by decide⟩) := by
  have hs : atomSpan ⟨12158,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12158,by decide⟩ = (⟨4507,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12158,by decide⟩ = (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12158_0_0j0
  · exact n12158_0_0j1
  · exact n12158_0_0j2
  · exact n12158_0_0j3
  · exact n12158_0_0j4
  · exact n12158_0_0j5
  · exact n12158_0_0j6
  · exact n12158_0_0j7
  · exact n12158_0_0j8
  · exact n12158_0_0j9
  · exact n12158_0_0j10
private theorem n12159_0_0j0 : SpanFeatureComponent (atomOwner ⟨12159,by decide⟩) 140 (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12159_0_0v (by simp) n12159_0_0t0
private theorem n12159_0_0j1 : SpanFeatureComponent (atomOwner ⟨12159,by decide⟩) 140 (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12159_0_0v (by simp) n12159_0_0t1
private theorem n12159_0_0j2 : SpanFeatureComponent (atomOwner ⟨12159,by decide⟩) 140 (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12159_0_0v (by simp) n12159_0_0t2
private theorem n12159_0_0j3 : SpanFeatureComponent (atomOwner ⟨12159,by decide⟩) 140 (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12159_0_0v (by simp) n12159_0_0t3
private theorem n12159_0_0j5 : SpanFeatureComponent (atomOwner ⟨12159,by decide⟩) 140 (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12159_0_0v (by simp) n12159_0_0t5
private theorem n12159_0_0j6 : SpanFeatureComponent (atomOwner ⟨12159,by decide⟩) 140 (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12159_0_0v (fun _ => activeSpan140) n12159_0_0t6
private theorem n12159_0_0j7 : SpanFeatureComponent (atomOwner ⟨12159,by decide⟩) 140 (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12159_0_0v (by simp) n12159_0_0t7
private theorem n12159_0_0j8 : SpanFeatureComponent (atomOwner ⟨12159,by decide⟩) 140 (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12159_0_0v (by simp) n12159_0_0t8
private theorem n12159_0_0j9 : SpanFeatureComponent (atomOwner ⟨12159,by decide⟩) 140 (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12159_0_0v (by simp) n12159_0_0t9
private theorem n12159_0_0j4 : SpanFeatureComponent (atomOwner ⟨12159,by decide⟩) 140 (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12159_valid endpointValue12160_valid endpointPass12159_4
private theorem n12159_0_0j10 : SpanFeatureComponent (atomOwner ⟨12159,by decide⟩) 140 (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12159_valid endpointValue12160_valid endpointPass12159_10
theorem atomReplay12159 : Numerics.SpanFeatureBounds (atomOwner ⟨12159,by decide⟩) (atomSpan ⟨12159,by decide⟩) (atomLeft ⟨12159,by decide⟩) (atomRight ⟨12159,by decide⟩) := by
  have hs : atomSpan ⟨12159,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12159,by decide⟩ = (⟨6380074483,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12159,by decide⟩ = (⟨3987587807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12159_0_0j0
  · exact n12159_0_0j1
  · exact n12159_0_0j2
  · exact n12159_0_0j3
  · exact n12159_0_0j4
  · exact n12159_0_0j5
  · exact n12159_0_0j6
  · exact n12159_0_0j7
  · exact n12159_0_0j8
  · exact n12159_0_0j9
  · exact n12159_0_0j10

theorem replayPart379 : CoversIndices AtomReplayed 12128 12160 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12128 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12128
  · intro h
    exact atomReplay12129
  · intro h
    exact atomReplay12130
  · intro h
    exact atomReplay12131
  · intro h
    exact atomReplay12132
  · intro h
    exact atomReplay12133
  · intro h
    exact atomReplay12134
  · intro h
    exact atomReplay12135
  · intro h
    exact atomReplay12136
  · intro h
    exact atomReplay12137
  · intro h
    exact atomReplay12138
  · intro h
    exact atomReplay12139
  · intro h
    exact atomReplay12140
  · intro h
    exact atomReplay12141
  · intro h
    exact atomReplay12142
  · intro h
    exact atomReplay12143
  · intro h
    exact atomReplay12144
  · intro h
    exact atomReplay12145
  · intro h
    exact atomReplay12146
  · intro h
    exact atomReplay12147
  · intro h
    exact atomReplay12148
  · intro h
    exact atomReplay12149
  · intro h
    exact atomReplay12150
  · intro h
    exact atomReplay12151
  · intro h
    exact atomReplay12152
  · intro h
    exact atomReplay12153
  · intro h
    exact atomReplay12154
  · intro h
    exact atomReplay12155
  · intro h
    exact atomReplay12156
  · intro h
    exact atomReplay12157
  · intro h
    exact atomReplay12158
  · intro h
    exact atomReplay12159
end Frankl.CertificateFeature
