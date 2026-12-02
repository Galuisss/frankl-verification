import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part276
import Frankl.CertificateFeatureReplay.Part274
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8832_0_0j0 : SpanFeatureComponent (atomOwner ⟨8832,by decide⟩) 134 (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) (⟨17613949,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8832_0_0v (by simp) n8832_0_0t0
private theorem n8832_0_0j1 : SpanFeatureComponent (atomOwner ⟨8832,by decide⟩) 134 (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) (⟨17613949,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8832_0_0v (by simp) n8832_0_0t1
private theorem n8832_0_0j2 : SpanFeatureComponent (atomOwner ⟨8832,by decide⟩) 134 (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) (⟨17613949,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8832_0_0v (by simp) n8832_0_0t2
private theorem n8832_0_0j3 : SpanFeatureComponent (atomOwner ⟨8832,by decide⟩) 134 (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) (⟨17613949,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8832_0_0v (by simp) n8832_0_0t3
private theorem n8832_0_0j5 : SpanFeatureComponent (atomOwner ⟨8832,by decide⟩) 134 (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) (⟨17613949,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8832_0_0v (by simp) n8832_0_0t5
private theorem n8832_0_0j6 : SpanFeatureComponent (atomOwner ⟨8832,by decide⟩) 134 (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) (⟨17613949,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8832_0_0v (fun _ => activeSpan134) n8832_0_0t6
private theorem n8832_0_0j7 : SpanFeatureComponent (atomOwner ⟨8832,by decide⟩) 134 (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) (⟨17613949,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8832_0_0v (by simp) n8832_0_0t7
private theorem n8832_0_0j8 : SpanFeatureComponent (atomOwner ⟨8832,by decide⟩) 134 (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) (⟨17613949,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8832_0_0v (by simp) n8832_0_0t8
private theorem n8832_0_0j9 : SpanFeatureComponent (atomOwner ⟨8832,by decide⟩) 134 (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) (⟨17613949,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8832_0_0v (by simp) n8832_0_0t9
private theorem n8832_0_0j4 : SpanFeatureComponent (atomOwner ⟨8832,by decide⟩) 134 (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) (⟨17613949,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8832_valid endpointValue8833_valid endpointPass8832_4
private theorem n8832_0_0j10 : SpanFeatureComponent (atomOwner ⟨8832,by decide⟩) 134 (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) (⟨17613949,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8832_valid endpointValue8833_valid endpointPass8832_10
theorem atomReplay8832 : Numerics.SpanFeatureBounds (atomOwner ⟨8832,by decide⟩) (atomSpan ⟨8832,by decide⟩) (atomLeft ⟨8832,by decide⟩) (atomRight ⟨8832,by decide⟩) := by
  have hs : atomSpan ⟨8832,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8832,by decide⟩ = (⟨6087294497,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8832,by decide⟩ = (⟨17613949,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8832_0_0j0
  · exact n8832_0_0j1
  · exact n8832_0_0j2
  · exact n8832_0_0j3
  · exact n8832_0_0j4
  · exact n8832_0_0j5
  · exact n8832_0_0j6
  · exact n8832_0_0j7
  · exact n8832_0_0j8
  · exact n8832_0_0j9
  · exact n8832_0_0j10
private theorem n8833_0_0j0 : SpanFeatureComponent (atomOwner ⟨8833,by decide⟩) 134 (⟨17613949,26214400,by decide,by decide⟩ : ℚ) (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8833_0_0v (by simp) n8833_0_0t0
private theorem n8833_0_0j1 : SpanFeatureComponent (atomOwner ⟨8833,by decide⟩) 134 (⟨17613949,26214400,by decide,by decide⟩ : ℚ) (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8833_0_0v (by simp) n8833_0_0t1
private theorem n8833_0_0j2 : SpanFeatureComponent (atomOwner ⟨8833,by decide⟩) 134 (⟨17613949,26214400,by decide,by decide⟩ : ℚ) (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8833_0_0v (by simp) n8833_0_0t2
private theorem n8833_0_0j3 : SpanFeatureComponent (atomOwner ⟨8833,by decide⟩) 134 (⟨17613949,26214400,by decide,by decide⟩ : ℚ) (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8833_0_0v (by simp) n8833_0_0t3
private theorem n8833_0_0j5 : SpanFeatureComponent (atomOwner ⟨8833,by decide⟩) 134 (⟨17613949,26214400,by decide,by decide⟩ : ℚ) (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8833_0_0v (by simp) n8833_0_0t5
private theorem n8833_0_0j6 : SpanFeatureComponent (atomOwner ⟨8833,by decide⟩) 134 (⟨17613949,26214400,by decide,by decide⟩ : ℚ) (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8833_0_0v (fun _ => activeSpan134) n8833_0_0t6
private theorem n8833_0_0j7 : SpanFeatureComponent (atomOwner ⟨8833,by decide⟩) 134 (⟨17613949,26214400,by decide,by decide⟩ : ℚ) (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8833_0_0v (by simp) n8833_0_0t7
private theorem n8833_0_0j8 : SpanFeatureComponent (atomOwner ⟨8833,by decide⟩) 134 (⟨17613949,26214400,by decide,by decide⟩ : ℚ) (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8833_0_0v (by simp) n8833_0_0t8
private theorem n8833_0_0j9 : SpanFeatureComponent (atomOwner ⟨8833,by decide⟩) 134 (⟨17613949,26214400,by decide,by decide⟩ : ℚ) (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8833_0_0v (by simp) n8833_0_0t9
private theorem n8833_0_0j4 : SpanFeatureComponent (atomOwner ⟨8833,by decide⟩) 134 (⟨17613949,26214400,by decide,by decide⟩ : ℚ) (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8833_valid endpointValue8834_valid endpointPass8833_4
private theorem n8833_0_0j10 : SpanFeatureComponent (atomOwner ⟨8833,by decide⟩) 134 (⟨17613949,26214400,by decide,by decide⟩ : ℚ) (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8833_valid endpointValue8834_valid endpointPass8833_10
theorem atomReplay8833 : Numerics.SpanFeatureBounds (atomOwner ⟨8833,by decide⟩) (atomSpan ⟨8833,by decide⟩) (atomLeft ⟨8833,by decide⟩) (atomRight ⟨8833,by decide⟩) := by
  have hs : atomSpan ⟨8833,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8833,by decide⟩ = (⟨17613949,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8833,by decide⟩ = (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8833_0_0j0
  · exact n8833_0_0j1
  · exact n8833_0_0j2
  · exact n8833_0_0j3
  · exact n8833_0_0j4
  · exact n8833_0_0j5
  · exact n8833_0_0j6
  · exact n8833_0_0j7
  · exact n8833_0_0j8
  · exact n8833_0_0j9
  · exact n8833_0_0j10
private theorem n8834_0_0j0 : SpanFeatureComponent (atomOwner ⟨8834,by decide⟩) 134 (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8834_0_0v (by simp) n8834_0_0t0
private theorem n8834_0_0j1 : SpanFeatureComponent (atomOwner ⟨8834,by decide⟩) 134 (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8834_0_0v (by simp) n8834_0_0t1
private theorem n8834_0_0j2 : SpanFeatureComponent (atomOwner ⟨8834,by decide⟩) 134 (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8834_0_0v (by simp) n8834_0_0t2
private theorem n8834_0_0j3 : SpanFeatureComponent (atomOwner ⟨8834,by decide⟩) 134 (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8834_0_0v (by simp) n8834_0_0t3
private theorem n8834_0_0j5 : SpanFeatureComponent (atomOwner ⟨8834,by decide⟩) 134 (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8834_0_0v (by simp) n8834_0_0t5
private theorem n8834_0_0j6 : SpanFeatureComponent (atomOwner ⟨8834,by decide⟩) 134 (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8834_0_0v (fun _ => activeSpan134) n8834_0_0t6
private theorem n8834_0_0j7 : SpanFeatureComponent (atomOwner ⟨8834,by decide⟩) 134 (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8834_0_0v (by simp) n8834_0_0t7
private theorem n8834_0_0j8 : SpanFeatureComponent (atomOwner ⟨8834,by decide⟩) 134 (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8834_0_0v (by simp) n8834_0_0t8
private theorem n8834_0_0j9 : SpanFeatureComponent (atomOwner ⟨8834,by decide⟩) 134 (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8834_0_0v (by simp) n8834_0_0t9
private theorem n8834_0_0j4 : SpanFeatureComponent (atomOwner ⟨8834,by decide⟩) 134 (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8834_valid endpointValue8835_valid endpointPass8834_4
private theorem n8834_0_0j10 : SpanFeatureComponent (atomOwner ⟨8834,by decide⟩) 134 (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8834_valid endpointValue8835_valid endpointPass8834_10
theorem atomReplay8834 : Numerics.SpanFeatureBounds (atomOwner ⟨8834,by decide⟩) (atomSpan ⟨8834,by decide⟩) (atomLeft ⟨8834,by decide⟩) (atomRight ⟨8834,by decide⟩) := by
  have hs : atomSpan ⟨8834,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8834,by decide⟩ = (⟨30437335619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8834,by decide⟩ = (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8834_0_0j0
  · exact n8834_0_0j1
  · exact n8834_0_0j2
  · exact n8834_0_0j3
  · exact n8834_0_0j4
  · exact n8834_0_0j5
  · exact n8834_0_0j6
  · exact n8834_0_0j7
  · exact n8834_0_0j8
  · exact n8834_0_0j9
  · exact n8834_0_0j10
private theorem n8835_0_0j0 : SpanFeatureComponent (atomOwner ⟨8835,by decide⟩) 134 (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8835_0_0v (by simp) n8835_0_0t0
private theorem n8835_0_0j1 : SpanFeatureComponent (atomOwner ⟨8835,by decide⟩) 134 (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8835_0_0v (by simp) n8835_0_0t1
private theorem n8835_0_0j2 : SpanFeatureComponent (atomOwner ⟨8835,by decide⟩) 134 (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8835_0_0v (by simp) n8835_0_0t2
private theorem n8835_0_0j3 : SpanFeatureComponent (atomOwner ⟨8835,by decide⟩) 134 (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8835_0_0v (by simp) n8835_0_0t3
private theorem n8835_0_0j5 : SpanFeatureComponent (atomOwner ⟨8835,by decide⟩) 134 (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8835_0_0v (by simp) n8835_0_0t5
private theorem n8835_0_0j6 : SpanFeatureComponent (atomOwner ⟨8835,by decide⟩) 134 (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8835_0_0v (fun _ => activeSpan134) n8835_0_0t6
private theorem n8835_0_0j7 : SpanFeatureComponent (atomOwner ⟨8835,by decide⟩) 134 (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8835_0_0v (by simp) n8835_0_0t7
private theorem n8835_0_0j8 : SpanFeatureComponent (atomOwner ⟨8835,by decide⟩) 134 (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8835_0_0v (by simp) n8835_0_0t8
private theorem n8835_0_0j9 : SpanFeatureComponent (atomOwner ⟨8835,by decide⟩) 134 (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8835_0_0v (by simp) n8835_0_0t9
private theorem n8835_0_0j4 : SpanFeatureComponent (atomOwner ⟨8835,by decide⟩) 134 (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8835_valid endpointValue8836_valid endpointPass8835_4
private theorem n8835_0_0j10 : SpanFeatureComponent (atomOwner ⟨8835,by decide⟩) 134 (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8835_valid endpointValue8836_valid endpointPass8835_10
theorem atomReplay8835 : Numerics.SpanFeatureBounds (atomOwner ⟨8835,by decide⟩) (atomSpan ⟨8835,by decide⟩) (atomLeft ⟨8835,by decide⟩) (atomRight ⟨8835,by decide⟩) := by
  have hs : atomSpan ⟨8835,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8835,by decide⟩ = (⟨760944193,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8835,by decide⟩ = (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8835_0_0j0
  · exact n8835_0_0j1
  · exact n8835_0_0j2
  · exact n8835_0_0j3
  · exact n8835_0_0j4
  · exact n8835_0_0j5
  · exact n8835_0_0j6
  · exact n8835_0_0j7
  · exact n8835_0_0j8
  · exact n8835_0_0j9
  · exact n8835_0_0j10
private theorem n8836_0_0j0 : SpanFeatureComponent (atomOwner ⟨8836,by decide⟩) 134 (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) (⟨11890091,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8836_0_0v (by simp) n8836_0_0t0
private theorem n8836_0_0j1 : SpanFeatureComponent (atomOwner ⟨8836,by decide⟩) 134 (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) (⟨11890091,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8836_0_0v (by simp) n8836_0_0t1
private theorem n8836_0_0j2 : SpanFeatureComponent (atomOwner ⟨8836,by decide⟩) 134 (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) (⟨11890091,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8836_0_0v (by simp) n8836_0_0t2
private theorem n8836_0_0j3 : SpanFeatureComponent (atomOwner ⟨8836,by decide⟩) 134 (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) (⟨11890091,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8836_0_0v (by simp) n8836_0_0t3
private theorem n8836_0_0j5 : SpanFeatureComponent (atomOwner ⟨8836,by decide⟩) 134 (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) (⟨11890091,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8836_0_0v (by simp) n8836_0_0t5
private theorem n8836_0_0j6 : SpanFeatureComponent (atomOwner ⟨8836,by decide⟩) 134 (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) (⟨11890091,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8836_0_0v (fun _ => activeSpan134) n8836_0_0t6
private theorem n8836_0_0j7 : SpanFeatureComponent (atomOwner ⟨8836,by decide⟩) 134 (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) (⟨11890091,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8836_0_0v (by simp) n8836_0_0t7
private theorem n8836_0_0j8 : SpanFeatureComponent (atomOwner ⟨8836,by decide⟩) 134 (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) (⟨11890091,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8836_0_0v (by simp) n8836_0_0t8
private theorem n8836_0_0j9 : SpanFeatureComponent (atomOwner ⟨8836,by decide⟩) 134 (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) (⟨11890091,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8836_0_0v (by simp) n8836_0_0t9
private theorem n8836_0_0j4 : SpanFeatureComponent (atomOwner ⟨8836,by decide⟩) 134 (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) (⟨11890091,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8836_valid endpointValue8837_valid endpointPass8836_4
private theorem n8836_0_0j10 : SpanFeatureComponent (atomOwner ⟨8836,by decide⟩) 134 (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) (⟨11890091,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8836_valid endpointValue8837_valid endpointPass8836_10
theorem atomReplay8836 : Numerics.SpanFeatureBounds (atomOwner ⟨8836,by decide⟩) (atomSpan ⟨8836,by decide⟩) (atomLeft ⟨8836,by decide⟩) (atomRight ⟨8836,by decide⟩) := by
  have hs : atomSpan ⟨8836,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8836,by decide⟩ = (⟨1127340747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8836,by decide⟩ = (⟨11890091,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8836_0_0j0
  · exact n8836_0_0j1
  · exact n8836_0_0j2
  · exact n8836_0_0j3
  · exact n8836_0_0j4
  · exact n8836_0_0j5
  · exact n8836_0_0j6
  · exact n8836_0_0j7
  · exact n8836_0_0j8
  · exact n8836_0_0j9
  · exact n8836_0_0j10
private theorem n8837_0_0j0 : SpanFeatureComponent (atomOwner ⟨8837,by decide⟩) 134 (⟨11890091,17694720,by decide,by decide⟩ : ℚ) (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8837_0_0v (by simp) n8837_0_0t0
private theorem n8837_0_0j1 : SpanFeatureComponent (atomOwner ⟨8837,by decide⟩) 134 (⟨11890091,17694720,by decide,by decide⟩ : ℚ) (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8837_0_0v (by simp) n8837_0_0t1
private theorem n8837_0_0j2 : SpanFeatureComponent (atomOwner ⟨8837,by decide⟩) 134 (⟨11890091,17694720,by decide,by decide⟩ : ℚ) (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8837_0_0v (by simp) n8837_0_0t2
private theorem n8837_0_0j3 : SpanFeatureComponent (atomOwner ⟨8837,by decide⟩) 134 (⟨11890091,17694720,by decide,by decide⟩ : ℚ) (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8837_0_0v (by simp) n8837_0_0t3
private theorem n8837_0_0j5 : SpanFeatureComponent (atomOwner ⟨8837,by decide⟩) 134 (⟨11890091,17694720,by decide,by decide⟩ : ℚ) (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8837_0_0v (by simp) n8837_0_0t5
private theorem n8837_0_0j6 : SpanFeatureComponent (atomOwner ⟨8837,by decide⟩) 134 (⟨11890091,17694720,by decide,by decide⟩ : ℚ) (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8837_0_0v (fun _ => activeSpan134) n8837_0_0t6
private theorem n8837_0_0j7 : SpanFeatureComponent (atomOwner ⟨8837,by decide⟩) 134 (⟨11890091,17694720,by decide,by decide⟩ : ℚ) (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8837_0_0v (by simp) n8837_0_0t7
private theorem n8837_0_0j8 : SpanFeatureComponent (atomOwner ⟨8837,by decide⟩) 134 (⟨11890091,17694720,by decide,by decide⟩ : ℚ) (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8837_0_0v (by simp) n8837_0_0t8
private theorem n8837_0_0j9 : SpanFeatureComponent (atomOwner ⟨8837,by decide⟩) 134 (⟨11890091,17694720,by decide,by decide⟩ : ℚ) (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8837_0_0v (by simp) n8837_0_0t9
private theorem n8837_0_0j4 : SpanFeatureComponent (atomOwner ⟨8837,by decide⟩) 134 (⟨11890091,17694720,by decide,by decide⟩ : ℚ) (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8837_valid endpointValue8838_valid endpointPass8837_4
private theorem n8837_0_0j10 : SpanFeatureComponent (atomOwner ⟨8837,by decide⟩) 134 (⟨11890091,17694720,by decide,by decide⟩ : ℚ) (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8837_valid endpointValue8838_valid endpointPass8837_10
theorem atomReplay8837 : Numerics.SpanFeatureBounds (atomOwner ⟨8837,by decide⟩) (atomSpan ⟨8837,by decide⟩) (atomLeft ⟨8837,by decide⟩) (atomRight ⟨8837,by decide⟩) := by
  have hs : atomSpan ⟨8837,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8837,by decide⟩ = (⟨11890091,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8837,by decide⟩ = (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8837_0_0j0
  · exact n8837_0_0j1
  · exact n8837_0_0j2
  · exact n8837_0_0j3
  · exact n8837_0_0j4
  · exact n8837_0_0j5
  · exact n8837_0_0j6
  · exact n8837_0_0j7
  · exact n8837_0_0j8
  · exact n8837_0_0j9
  · exact n8837_0_0j10
private theorem n8838_0_0j0 : SpanFeatureComponent (atomOwner ⟨8838,by decide⟩) 134 (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) (⟨140923609,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8838_0_0v (by simp) n8838_0_0t0
private theorem n8838_0_0j1 : SpanFeatureComponent (atomOwner ⟨8838,by decide⟩) 134 (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) (⟨140923609,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8838_0_0v (by simp) n8838_0_0t1
private theorem n8838_0_0j2 : SpanFeatureComponent (atomOwner ⟨8838,by decide⟩) 134 (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) (⟨140923609,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8838_0_0v (by simp) n8838_0_0t2
private theorem n8838_0_0j3 : SpanFeatureComponent (atomOwner ⟨8838,by decide⟩) 134 (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) (⟨140923609,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8838_0_0v (by simp) n8838_0_0t3
private theorem n8838_0_0j5 : SpanFeatureComponent (atomOwner ⟨8838,by decide⟩) 134 (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) (⟨140923609,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8838_0_0v (by simp) n8838_0_0t5
private theorem n8838_0_0j6 : SpanFeatureComponent (atomOwner ⟨8838,by decide⟩) 134 (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) (⟨140923609,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8838_0_0v (fun _ => activeSpan134) n8838_0_0t6
private theorem n8838_0_0j7 : SpanFeatureComponent (atomOwner ⟨8838,by decide⟩) 134 (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) (⟨140923609,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8838_0_0v (by simp) n8838_0_0t7
private theorem n8838_0_0j8 : SpanFeatureComponent (atomOwner ⟨8838,by decide⟩) 134 (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) (⟨140923609,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8838_0_0v (by simp) n8838_0_0t8
private theorem n8838_0_0j9 : SpanFeatureComponent (atomOwner ⟨8838,by decide⟩) 134 (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) (⟨140923609,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8838_0_0v (by simp) n8838_0_0t9
private theorem n8838_0_0j4 : SpanFeatureComponent (atomOwner ⟨8838,by decide⟩) 134 (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) (⟨140923609,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8838_valid endpointValue8839_valid endpointPass8838_4
private theorem n8838_0_0j10 : SpanFeatureComponent (atomOwner ⟨8838,by decide⟩) 134 (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) (⟨140923609,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8838_valid endpointValue8839_valid endpointPass8838_10
theorem atomReplay8838 : Numerics.SpanFeatureBounds (atomOwner ⟨8838,by decide⟩) (atomSpan ⟨8838,by decide⟩) (atomLeft ⟨8838,by decide⟩) (atomRight ⟨8838,by decide⟩) := by
  have hs : atomSpan ⟨8838,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8838,by decide⟩ = (⟨30439066087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8838,by decide⟩ = (⟨140923609,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8838_0_0j0
  · exact n8838_0_0j1
  · exact n8838_0_0j2
  · exact n8838_0_0j3
  · exact n8838_0_0j4
  · exact n8838_0_0j5
  · exact n8838_0_0j6
  · exact n8838_0_0j7
  · exact n8838_0_0j8
  · exact n8838_0_0j9
  · exact n8838_0_0j10
private theorem n8839_0_0j0 : SpanFeatureComponent (atomOwner ⟨8839,by decide⟩) 134 (⟨140923609,209715200,by decide,by decide⟩ : ℚ) (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8839_0_0v (by simp) n8839_0_0t0
private theorem n8839_0_0j1 : SpanFeatureComponent (atomOwner ⟨8839,by decide⟩) 134 (⟨140923609,209715200,by decide,by decide⟩ : ℚ) (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8839_0_0v (by simp) n8839_0_0t1
private theorem n8839_0_0j2 : SpanFeatureComponent (atomOwner ⟨8839,by decide⟩) 134 (⟨140923609,209715200,by decide,by decide⟩ : ℚ) (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8839_0_0v (by simp) n8839_0_0t2
private theorem n8839_0_0j3 : SpanFeatureComponent (atomOwner ⟨8839,by decide⟩) 134 (⟨140923609,209715200,by decide,by decide⟩ : ℚ) (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8839_0_0v (by simp) n8839_0_0t3
private theorem n8839_0_0j5 : SpanFeatureComponent (atomOwner ⟨8839,by decide⟩) 134 (⟨140923609,209715200,by decide,by decide⟩ : ℚ) (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8839_0_0v (by simp) n8839_0_0t5
private theorem n8839_0_0j6 : SpanFeatureComponent (atomOwner ⟨8839,by decide⟩) 134 (⟨140923609,209715200,by decide,by decide⟩ : ℚ) (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8839_0_0v (fun _ => activeSpan134) n8839_0_0t6
private theorem n8839_0_0j7 : SpanFeatureComponent (atomOwner ⟨8839,by decide⟩) 134 (⟨140923609,209715200,by decide,by decide⟩ : ℚ) (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8839_0_0v (by simp) n8839_0_0t7
private theorem n8839_0_0j8 : SpanFeatureComponent (atomOwner ⟨8839,by decide⟩) 134 (⟨140923609,209715200,by decide,by decide⟩ : ℚ) (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8839_0_0v (by simp) n8839_0_0t8
private theorem n8839_0_0j9 : SpanFeatureComponent (atomOwner ⟨8839,by decide⟩) 134 (⟨140923609,209715200,by decide,by decide⟩ : ℚ) (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8839_0_0v (by simp) n8839_0_0t9
private theorem n8839_0_0j4 : SpanFeatureComponent (atomOwner ⟨8839,by decide⟩) 134 (⟨140923609,209715200,by decide,by decide⟩ : ℚ) (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8839_valid endpointValue8840_valid endpointPass8839_4
private theorem n8839_0_0j10 : SpanFeatureComponent (atomOwner ⟨8839,by decide⟩) 134 (⟨140923609,209715200,by decide,by decide⟩ : ℚ) (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8839_valid endpointValue8840_valid endpointPass8839_10
theorem atomReplay8839 : Numerics.SpanFeatureBounds (atomOwner ⟨8839,by decide⟩) (atomSpan ⟨8839,by decide⟩) (atomLeft ⟨8839,by decide⟩) (atomRight ⟨8839,by decide⟩) := by
  have hs : atomSpan ⟨8839,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8839,by decide⟩ = (⟨140923609,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8839,by decide⟩ = (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8839_0_0j0
  · exact n8839_0_0j1
  · exact n8839_0_0j2
  · exact n8839_0_0j3
  · exact n8839_0_0j4
  · exact n8839_0_0j5
  · exact n8839_0_0j6
  · exact n8839_0_0j7
  · exact n8839_0_0j8
  · exact n8839_0_0j9
  · exact n8839_0_0j10
private theorem n8840_0_0j0 : SpanFeatureComponent (atomOwner ⟨8840,by decide⟩) 134 (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) (⟨475630741,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8840_0_0v (by simp) n8840_0_0t0
private theorem n8840_0_0j1 : SpanFeatureComponent (atomOwner ⟨8840,by decide⟩) 134 (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) (⟨475630741,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8840_0_0v (by simp) n8840_0_0t1
private theorem n8840_0_0j2 : SpanFeatureComponent (atomOwner ⟨8840,by decide⟩) 134 (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) (⟨475630741,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8840_0_0v (by simp) n8840_0_0t2
private theorem n8840_0_0j3 : SpanFeatureComponent (atomOwner ⟨8840,by decide⟩) 134 (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) (⟨475630741,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8840_0_0v (by simp) n8840_0_0t3
private theorem n8840_0_0j5 : SpanFeatureComponent (atomOwner ⟨8840,by decide⟩) 134 (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) (⟨475630741,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8840_0_0v (by simp) n8840_0_0t5
private theorem n8840_0_0j6 : SpanFeatureComponent (atomOwner ⟨8840,by decide⟩) 134 (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) (⟨475630741,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8840_0_0v (fun _ => activeSpan134) n8840_0_0t6
private theorem n8840_0_0j7 : SpanFeatureComponent (atomOwner ⟨8840,by decide⟩) 134 (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) (⟨475630741,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8840_0_0v (by simp) n8840_0_0t7
private theorem n8840_0_0j8 : SpanFeatureComponent (atomOwner ⟨8840,by decide⟩) 134 (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) (⟨475630741,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8840_0_0v (by simp) n8840_0_0t8
private theorem n8840_0_0j9 : SpanFeatureComponent (atomOwner ⟨8840,by decide⟩) 134 (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) (⟨475630741,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8840_0_0v (by simp) n8840_0_0t9
private theorem n8840_0_0j4 : SpanFeatureComponent (atomOwner ⟨8840,by decide⟩) 134 (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) (⟨475630741,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8840_valid endpointValue8841_valid endpointPass8840_4
private theorem n8840_0_0j10 : SpanFeatureComponent (atomOwner ⟨8840,by decide⟩) 134 (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) (⟨475630741,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8840_valid endpointValue8841_valid endpointPass8840_10
theorem atomReplay8840 : Numerics.SpanFeatureBounds (atomOwner ⟨8840,by decide⟩) (atomSpan ⟨8840,by decide⟩) (atomLeft ⟨8840,by decide⟩) (atomRight ⟨8840,by decide⟩) := by
  have hs : atomSpan ⟨8840,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8840,by decide⟩ = (⟨1217597333,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8840,by decide⟩ = (⟨475630741,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8840_0_0j0
  · exact n8840_0_0j1
  · exact n8840_0_0j2
  · exact n8840_0_0j3
  · exact n8840_0_0j4
  · exact n8840_0_0j5
  · exact n8840_0_0j6
  · exact n8840_0_0j7
  · exact n8840_0_0j8
  · exact n8840_0_0j9
  · exact n8840_0_0j10
private theorem n8841_0_0j0 : SpanFeatureComponent (atomOwner ⟨8841,by decide⟩) 134 (⟨475630741,707788800,by decide,by decide⟩ : ℚ) (⟨225487421,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8841_0_0v (by simp) n8841_0_0t0
private theorem n8841_0_0j1 : SpanFeatureComponent (atomOwner ⟨8841,by decide⟩) 134 (⟨475630741,707788800,by decide,by decide⟩ : ℚ) (⟨225487421,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8841_0_0v (by simp) n8841_0_0t1
private theorem n8841_0_0j2 : SpanFeatureComponent (atomOwner ⟨8841,by decide⟩) 134 (⟨475630741,707788800,by decide,by decide⟩ : ℚ) (⟨225487421,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8841_0_0v (by simp) n8841_0_0t2
private theorem n8841_0_0j3 : SpanFeatureComponent (atomOwner ⟨8841,by decide⟩) 134 (⟨475630741,707788800,by decide,by decide⟩ : ℚ) (⟨225487421,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8841_0_0v (by simp) n8841_0_0t3
private theorem n8841_0_0j5 : SpanFeatureComponent (atomOwner ⟨8841,by decide⟩) 134 (⟨475630741,707788800,by decide,by decide⟩ : ℚ) (⟨225487421,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8841_0_0v (by simp) n8841_0_0t5
private theorem n8841_0_0j6 : SpanFeatureComponent (atomOwner ⟨8841,by decide⟩) 134 (⟨475630741,707788800,by decide,by decide⟩ : ℚ) (⟨225487421,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8841_0_0v (fun _ => activeSpan134) n8841_0_0t6
private theorem n8841_0_0j7 : SpanFeatureComponent (atomOwner ⟨8841,by decide⟩) 134 (⟨475630741,707788800,by decide,by decide⟩ : ℚ) (⟨225487421,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8841_0_0v (by simp) n8841_0_0t7
private theorem n8841_0_0j8 : SpanFeatureComponent (atomOwner ⟨8841,by decide⟩) 134 (⟨475630741,707788800,by decide,by decide⟩ : ℚ) (⟨225487421,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8841_0_0v (by simp) n8841_0_0t8
private theorem n8841_0_0j9 : SpanFeatureComponent (atomOwner ⟨8841,by decide⟩) 134 (⟨475630741,707788800,by decide,by decide⟩ : ℚ) (⟨225487421,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8841_0_0v (by simp) n8841_0_0t9
private theorem n8841_0_0j4 : SpanFeatureComponent (atomOwner ⟨8841,by decide⟩) 134 (⟨475630741,707788800,by decide,by decide⟩ : ℚ) (⟨225487421,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8841_valid endpointValue8842_valid endpointPass8841_4
private theorem n8841_0_0j10 : SpanFeatureComponent (atomOwner ⟨8841,by decide⟩) 134 (⟨475630741,707788800,by decide,by decide⟩ : ℚ) (⟨225487421,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8841_valid endpointValue8842_valid endpointPass8841_10
theorem atomReplay8841 : Numerics.SpanFeatureBounds (atomOwner ⟨8841,by decide⟩) (atomSpan ⟨8841,by decide⟩) (atomLeft ⟨8841,by decide⟩) (atomRight ⟨8841,by decide⟩) := by
  have hs : atomSpan ⟨8841,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8841,by decide⟩ = (⟨475630741,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8841,by decide⟩ = (⟨225487421,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8841_0_0j0
  · exact n8841_0_0j1
  · exact n8841_0_0j2
  · exact n8841_0_0j3
  · exact n8841_0_0j4
  · exact n8841_0_0j5
  · exact n8841_0_0j6
  · exact n8841_0_0j7
  · exact n8841_0_0j8
  · exact n8841_0_0j9
  · exact n8841_0_0j10
private theorem n8842_0_0j0 : SpanFeatureComponent (atomOwner ⟨8842,by decide⟩) 134 (⟨225487421,335544320,by decide,by decide⟩ : ℚ) (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8842_0_0v (by simp) n8842_0_0t0
private theorem n8842_0_0j1 : SpanFeatureComponent (atomOwner ⟨8842,by decide⟩) 134 (⟨225487421,335544320,by decide,by decide⟩ : ℚ) (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8842_0_0v (by simp) n8842_0_0t1
private theorem n8842_0_0j2 : SpanFeatureComponent (atomOwner ⟨8842,by decide⟩) 134 (⟨225487421,335544320,by decide,by decide⟩ : ℚ) (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8842_0_0v (by simp) n8842_0_0t2
private theorem n8842_0_0j3 : SpanFeatureComponent (atomOwner ⟨8842,by decide⟩) 134 (⟨225487421,335544320,by decide,by decide⟩ : ℚ) (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8842_0_0v (by simp) n8842_0_0t3
private theorem n8842_0_0j5 : SpanFeatureComponent (atomOwner ⟨8842,by decide⟩) 134 (⟨225487421,335544320,by decide,by decide⟩ : ℚ) (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8842_0_0v (by simp) n8842_0_0t5
private theorem n8842_0_0j6 : SpanFeatureComponent (atomOwner ⟨8842,by decide⟩) 134 (⟨225487421,335544320,by decide,by decide⟩ : ℚ) (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8842_0_0v (fun _ => activeSpan134) n8842_0_0t6
private theorem n8842_0_0j7 : SpanFeatureComponent (atomOwner ⟨8842,by decide⟩) 134 (⟨225487421,335544320,by decide,by decide⟩ : ℚ) (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8842_0_0v (by simp) n8842_0_0t7
private theorem n8842_0_0j8 : SpanFeatureComponent (atomOwner ⟨8842,by decide⟩) 134 (⟨225487421,335544320,by decide,by decide⟩ : ℚ) (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8842_0_0v (by simp) n8842_0_0t8
private theorem n8842_0_0j9 : SpanFeatureComponent (atomOwner ⟨8842,by decide⟩) 134 (⟨225487421,335544320,by decide,by decide⟩ : ℚ) (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8842_0_0v (by simp) n8842_0_0t9
private theorem n8842_0_0j4 : SpanFeatureComponent (atomOwner ⟨8842,by decide⟩) 134 (⟨225487421,335544320,by decide,by decide⟩ : ℚ) (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8842_valid endpointValue8843_valid endpointPass8842_4
private theorem n8842_0_0j10 : SpanFeatureComponent (atomOwner ⟨8842,by decide⟩) 134 (⟨225487421,335544320,by decide,by decide⟩ : ℚ) (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8842_valid endpointValue8843_valid endpointPass8842_10
theorem atomReplay8842 : Numerics.SpanFeatureBounds (atomOwner ⟨8842,by decide⟩) (atomSpan ⟨8842,by decide⟩) (atomLeft ⟨8842,by decide⟩) (atomRight ⟨8842,by decide⟩) := by
  have hs : atomSpan ⟨8842,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8842,by decide⟩ = (⟨225487421,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8842,by decide⟩ = (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8842_0_0j0
  · exact n8842_0_0j1
  · exact n8842_0_0j2
  · exact n8842_0_0j3
  · exact n8842_0_0j4
  · exact n8842_0_0j5
  · exact n8842_0_0j6
  · exact n8842_0_0j7
  · exact n8842_0_0j8
  · exact n8842_0_0j9
  · exact n8842_0_0j10
private theorem n8843_0_0j0 : SpanFeatureComponent (atomOwner ⟨8843,by decide⟩) 134 (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8843_0_0v (by simp) n8843_0_0t0
private theorem n8843_0_0j1 : SpanFeatureComponent (atomOwner ⟨8843,by decide⟩) 134 (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8843_0_0v (by simp) n8843_0_0t1
private theorem n8843_0_0j2 : SpanFeatureComponent (atomOwner ⟨8843,by decide⟩) 134 (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8843_0_0v (by simp) n8843_0_0t2
private theorem n8843_0_0j3 : SpanFeatureComponent (atomOwner ⟨8843,by decide⟩) 134 (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8843_0_0v (by simp) n8843_0_0t3
private theorem n8843_0_0j5 : SpanFeatureComponent (atomOwner ⟨8843,by decide⟩) 134 (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8843_0_0v (by simp) n8843_0_0t5
private theorem n8843_0_0j6 : SpanFeatureComponent (atomOwner ⟨8843,by decide⟩) 134 (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8843_0_0v (fun _ => activeSpan134) n8843_0_0t6
private theorem n8843_0_0j7 : SpanFeatureComponent (atomOwner ⟨8843,by decide⟩) 134 (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8843_0_0v (by simp) n8843_0_0t7
private theorem n8843_0_0j8 : SpanFeatureComponent (atomOwner ⟨8843,by decide⟩) 134 (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8843_0_0v (by simp) n8843_0_0t8
private theorem n8843_0_0j9 : SpanFeatureComponent (atomOwner ⟨8843,by decide⟩) 134 (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8843_0_0v (by simp) n8843_0_0t9
private theorem n8843_0_0j4 : SpanFeatureComponent (atomOwner ⟨8843,by decide⟩) 134 (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8843_valid endpointValue8844_valid endpointPass8843_4
private theorem n8843_0_0j10 : SpanFeatureComponent (atomOwner ⟨8843,by decide⟩) 134 (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8843_valid endpointValue8844_valid endpointPass8843_10
theorem atomReplay8843 : Numerics.SpanFeatureBounds (atomOwner ⟨8843,by decide⟩) (atomSpan ⟨8843,by decide⟩) (atomLeft ⟨8843,by decide⟩) (atomRight ⟨8843,by decide⟩) := by
  have hs : atomSpan ⟨8843,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8843,by decide⟩ = (⟨3805154569,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8843,by decide⟩ = (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8843_0_0j0
  · exact n8843_0_0j1
  · exact n8843_0_0j2
  · exact n8843_0_0j3
  · exact n8843_0_0j4
  · exact n8843_0_0j5
  · exact n8843_0_0j6
  · exact n8843_0_0j7
  · exact n8843_0_0j8
  · exact n8843_0_0j9
  · exact n8843_0_0j10
private theorem n8844_0_0j0 : SpanFeatureComponent (atomOwner ⟨8844,by decide⟩) 134 (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) (⟨55053,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8844_0_0v (by simp) n8844_0_0t0
private theorem n8844_0_0j1 : SpanFeatureComponent (atomOwner ⟨8844,by decide⟩) 134 (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) (⟨55053,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8844_0_0v (by simp) n8844_0_0t1
private theorem n8844_0_0j2 : SpanFeatureComponent (atomOwner ⟨8844,by decide⟩) 134 (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) (⟨55053,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8844_0_0v (by simp) n8844_0_0t2
private theorem n8844_0_0j3 : SpanFeatureComponent (atomOwner ⟨8844,by decide⟩) 134 (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) (⟨55053,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8844_0_0v (by simp) n8844_0_0t3
private theorem n8844_0_0j5 : SpanFeatureComponent (atomOwner ⟨8844,by decide⟩) 134 (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) (⟨55053,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8844_0_0v (by simp) n8844_0_0t5
private theorem n8844_0_0j6 : SpanFeatureComponent (atomOwner ⟨8844,by decide⟩) 134 (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) (⟨55053,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8844_0_0v (fun _ => activeSpan134) n8844_0_0t6
private theorem n8844_0_0j7 : SpanFeatureComponent (atomOwner ⟨8844,by decide⟩) 134 (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) (⟨55053,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8844_0_0v (by simp) n8844_0_0t7
private theorem n8844_0_0j8 : SpanFeatureComponent (atomOwner ⟨8844,by decide⟩) 134 (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) (⟨55053,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8844_0_0v (by simp) n8844_0_0t8
private theorem n8844_0_0j9 : SpanFeatureComponent (atomOwner ⟨8844,by decide⟩) 134 (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) (⟨55053,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8844_0_0v (by simp) n8844_0_0t9
private theorem n8844_0_0j4 : SpanFeatureComponent (atomOwner ⟨8844,by decide⟩) 134 (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) (⟨55053,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8844_valid endpointValue8845_valid endpointPass8844_4
private theorem n8844_0_0j10 : SpanFeatureComponent (atomOwner ⟨8844,by decide⟩) 134 (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) (⟨55053,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8844_valid endpointValue8845_valid endpointPass8844_10
theorem atomReplay8844 : Numerics.SpanFeatureBounds (atomOwner ⟨8844,by decide⟩) (atomSpan ⟨8844,by decide⟩) (atomLeft ⟨8844,by decide⟩) (atomRight ⟨8844,by decide⟩) := by
  have hs : atomSpan ⟨8844,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8844,by decide⟩ = (⟨30441671569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8844,by decide⟩ = (⟨55053,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8844_0_0j0
  · exact n8844_0_0j1
  · exact n8844_0_0j2
  · exact n8844_0_0j3
  · exact n8844_0_0j4
  · exact n8844_0_0j5
  · exact n8844_0_0j6
  · exact n8844_0_0j7
  · exact n8844_0_0j8
  · exact n8844_0_0j9
  · exact n8844_0_0j10
private theorem n8845_0_0j0 : SpanFeatureComponent (atomOwner ⟨8845,by decide⟩) 134 (⟨55053,81920,by decide,by decide⟩ : ℚ) (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8845_0_0v (by simp) n8845_0_0t0
private theorem n8845_0_0j1 : SpanFeatureComponent (atomOwner ⟨8845,by decide⟩) 134 (⟨55053,81920,by decide,by decide⟩ : ℚ) (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8845_0_0v (by simp) n8845_0_0t1
private theorem n8845_0_0j2 : SpanFeatureComponent (atomOwner ⟨8845,by decide⟩) 134 (⟨55053,81920,by decide,by decide⟩ : ℚ) (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8845_0_0v (by simp) n8845_0_0t2
private theorem n8845_0_0j3 : SpanFeatureComponent (atomOwner ⟨8845,by decide⟩) 134 (⟨55053,81920,by decide,by decide⟩ : ℚ) (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8845_0_0v (by simp) n8845_0_0t3
private theorem n8845_0_0j5 : SpanFeatureComponent (atomOwner ⟨8845,by decide⟩) 134 (⟨55053,81920,by decide,by decide⟩ : ℚ) (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8845_0_0v (by simp) n8845_0_0t5
private theorem n8845_0_0j6 : SpanFeatureComponent (atomOwner ⟨8845,by decide⟩) 134 (⟨55053,81920,by decide,by decide⟩ : ℚ) (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8845_0_0v (fun _ => activeSpan134) n8845_0_0t6
private theorem n8845_0_0j7 : SpanFeatureComponent (atomOwner ⟨8845,by decide⟩) 134 (⟨55053,81920,by decide,by decide⟩ : ℚ) (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8845_0_0v (by simp) n8845_0_0t7
private theorem n8845_0_0j8 : SpanFeatureComponent (atomOwner ⟨8845,by decide⟩) 134 (⟨55053,81920,by decide,by decide⟩ : ℚ) (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8845_0_0v (by simp) n8845_0_0t8
private theorem n8845_0_0j9 : SpanFeatureComponent (atomOwner ⟨8845,by decide⟩) 134 (⟨55053,81920,by decide,by decide⟩ : ℚ) (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8845_0_0v (by simp) n8845_0_0t9
private theorem n8845_0_0j4 : SpanFeatureComponent (atomOwner ⟨8845,by decide⟩) 134 (⟨55053,81920,by decide,by decide⟩ : ℚ) (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8845_valid endpointValue8846_valid endpointPass8845_4
private theorem n8845_0_0j10 : SpanFeatureComponent (atomOwner ⟨8845,by decide⟩) 134 (⟨55053,81920,by decide,by decide⟩ : ℚ) (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8845_valid endpointValue8846_valid endpointPass8845_10
theorem atomReplay8845 : Numerics.SpanFeatureBounds (atomOwner ⟨8845,by decide⟩) (atomSpan ⟨8845,by decide⟩) (atomLeft ⟨8845,by decide⟩) (atomRight ⟨8845,by decide⟩) := by
  have hs : atomSpan ⟨8845,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8845,by decide⟩ = (⟨55053,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8845,by decide⟩ = (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8845_0_0j0
  · exact n8845_0_0j1
  · exact n8845_0_0j2
  · exact n8845_0_0j3
  · exact n8845_0_0j4
  · exact n8845_0_0j5
  · exact n8845_0_0j6
  · exact n8845_0_0j7
  · exact n8845_0_0j8
  · exact n8845_0_0j9
  · exact n8845_0_0j10
private theorem n8846_0_0j0 : SpanFeatureComponent (atomOwner ⟨8846,by decide⟩) 134 (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8846_0_0v (by simp) n8846_0_0t0
private theorem n8846_0_0j1 : SpanFeatureComponent (atomOwner ⟨8846,by decide⟩) 134 (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8846_0_0v (by simp) n8846_0_0t1
private theorem n8846_0_0j2 : SpanFeatureComponent (atomOwner ⟨8846,by decide⟩) 134 (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8846_0_0v (by simp) n8846_0_0t2
private theorem n8846_0_0j3 : SpanFeatureComponent (atomOwner ⟨8846,by decide⟩) 134 (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8846_0_0v (by simp) n8846_0_0t3
private theorem n8846_0_0j5 : SpanFeatureComponent (atomOwner ⟨8846,by decide⟩) 134 (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8846_0_0v (by simp) n8846_0_0t5
private theorem n8846_0_0j6 : SpanFeatureComponent (atomOwner ⟨8846,by decide⟩) 134 (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8846_0_0v (fun _ => activeSpan134) n8846_0_0t6
private theorem n8846_0_0j7 : SpanFeatureComponent (atomOwner ⟨8846,by decide⟩) 134 (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8846_0_0v (by simp) n8846_0_0t7
private theorem n8846_0_0j8 : SpanFeatureComponent (atomOwner ⟨8846,by decide⟩) 134 (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8846_0_0v (by simp) n8846_0_0t8
private theorem n8846_0_0j9 : SpanFeatureComponent (atomOwner ⟨8846,by decide⟩) 134 (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8846_0_0v (by simp) n8846_0_0t9
private theorem n8846_0_0j4 : SpanFeatureComponent (atomOwner ⟨8846,by decide⟩) 134 (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8846_valid endpointValue8847_valid endpointPass8846_4
private theorem n8846_0_0j10 : SpanFeatureComponent (atomOwner ⟨8846,by decide⟩) 134 (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8846_valid endpointValue8847_valid endpointPass8846_10
theorem atomReplay8846 : Numerics.SpanFeatureBounds (atomOwner ⟨8846,by decide⟩) (atomSpan ⟨8846,by decide⟩) (atomLeft ⟨8846,by decide⟩) (atomRight ⟨8846,by decide⟩) := by
  have hs : atomSpan ⟨8846,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8846,by decide⟩ = (⟨30442542479,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8846,by decide⟩ = (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8846_0_0j0
  · exact n8846_0_0j1
  · exact n8846_0_0j2
  · exact n8846_0_0j3
  · exact n8846_0_0j4
  · exact n8846_0_0j5
  · exact n8846_0_0j6
  · exact n8846_0_0j7
  · exact n8846_0_0j8
  · exact n8846_0_0j9
  · exact n8846_0_0j10
private theorem n8847_0_0j0 : SpanFeatureComponent (atomOwner ⟨8847,by decide⟩) 134 (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8847_0_0v (by simp) n8847_0_0t0
private theorem n8847_0_0j1 : SpanFeatureComponent (atomOwner ⟨8847,by decide⟩) 134 (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8847_0_0v (by simp) n8847_0_0t1
private theorem n8847_0_0j2 : SpanFeatureComponent (atomOwner ⟨8847,by decide⟩) 134 (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8847_0_0v (by simp) n8847_0_0t2
private theorem n8847_0_0j3 : SpanFeatureComponent (atomOwner ⟨8847,by decide⟩) 134 (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8847_0_0v (by simp) n8847_0_0t3
private theorem n8847_0_0j5 : SpanFeatureComponent (atomOwner ⟨8847,by decide⟩) 134 (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8847_0_0v (by simp) n8847_0_0t5
private theorem n8847_0_0j6 : SpanFeatureComponent (atomOwner ⟨8847,by decide⟩) 134 (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8847_0_0v (fun _ => activeSpan134) n8847_0_0t6
private theorem n8847_0_0j7 : SpanFeatureComponent (atomOwner ⟨8847,by decide⟩) 134 (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8847_0_0v (by simp) n8847_0_0t7
private theorem n8847_0_0j8 : SpanFeatureComponent (atomOwner ⟨8847,by decide⟩) 134 (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8847_0_0v (by simp) n8847_0_0t8
private theorem n8847_0_0j9 : SpanFeatureComponent (atomOwner ⟨8847,by decide⟩) 134 (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8847_0_0v (by simp) n8847_0_0t9
private theorem n8847_0_0j4 : SpanFeatureComponent (atomOwner ⟨8847,by decide⟩) 134 (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8847_valid endpointValue8848_valid endpointPass8847_4
private theorem n8847_0_0j10 : SpanFeatureComponent (atomOwner ⟨8847,by decide⟩) 134 (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8847_valid endpointValue8848_valid endpointPass8847_10
theorem atomReplay8847 : Numerics.SpanFeatureBounds (atomOwner ⟨8847,by decide⟩) (atomSpan ⟨8847,by decide⟩) (atomLeft ⟨8847,by decide⟩) (atomRight ⟨8847,by decide⟩) := by
  have hs : atomSpan ⟨8847,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8847,by decide⟩ = (⟨761074459,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8847,by decide⟩ = (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8847_0_0j0
  · exact n8847_0_0j1
  · exact n8847_0_0j2
  · exact n8847_0_0j3
  · exact n8847_0_0j4
  · exact n8847_0_0j5
  · exact n8847_0_0j6
  · exact n8847_0_0j7
  · exact n8847_0_0j8
  · exact n8847_0_0j9
  · exact n8847_0_0j10
private theorem n8848_0_0j0 : SpanFeatureComponent (atomOwner ⟨8848,by decide⟩) 134 (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) (⟨475685171,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8848_0_0v (by simp) n8848_0_0t0
private theorem n8848_0_0j1 : SpanFeatureComponent (atomOwner ⟨8848,by decide⟩) 134 (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) (⟨475685171,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8848_0_0v (by simp) n8848_0_0t1
private theorem n8848_0_0j2 : SpanFeatureComponent (atomOwner ⟨8848,by decide⟩) 134 (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) (⟨475685171,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8848_0_0v (by simp) n8848_0_0t2
private theorem n8848_0_0j3 : SpanFeatureComponent (atomOwner ⟨8848,by decide⟩) 134 (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) (⟨475685171,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8848_0_0v (by simp) n8848_0_0t3
private theorem n8848_0_0j5 : SpanFeatureComponent (atomOwner ⟨8848,by decide⟩) 134 (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) (⟨475685171,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8848_0_0v (by simp) n8848_0_0t5
private theorem n8848_0_0j6 : SpanFeatureComponent (atomOwner ⟨8848,by decide⟩) 134 (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) (⟨475685171,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8848_0_0v (fun _ => activeSpan134) n8848_0_0t6
private theorem n8848_0_0j7 : SpanFeatureComponent (atomOwner ⟨8848,by decide⟩) 134 (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) (⟨475685171,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8848_0_0v (by simp) n8848_0_0t7
private theorem n8848_0_0j8 : SpanFeatureComponent (atomOwner ⟨8848,by decide⟩) 134 (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) (⟨475685171,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8848_0_0v (by simp) n8848_0_0t8
private theorem n8848_0_0j9 : SpanFeatureComponent (atomOwner ⟨8848,by decide⟩) 134 (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) (⟨475685171,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8848_0_0v (by simp) n8848_0_0t9
private theorem n8848_0_0j4 : SpanFeatureComponent (atomOwner ⟨8848,by decide⟩) 134 (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) (⟨475685171,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8848_valid endpointValue8849_valid endpointPass8848_4
private theorem n8848_0_0j10 : SpanFeatureComponent (atomOwner ⟨8848,by decide⟩) 134 (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) (⟨475685171,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8848_valid endpointValue8849_valid endpointPass8848_10
theorem atomReplay8848 : Numerics.SpanFeatureBounds (atomOwner ⟨8848,by decide⟩) (atomSpan ⟨8848,by decide⟩) (atomLeft ⟨8848,by decide⟩) (atomRight ⟨8848,by decide⟩) := by
  have hs : atomSpan ⟨8848,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8848,by decide⟩ = (⟨1127533871,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8848,by decide⟩ = (⟨475685171,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8848_0_0j0
  · exact n8848_0_0j1
  · exact n8848_0_0j2
  · exact n8848_0_0j3
  · exact n8848_0_0j4
  · exact n8848_0_0j5
  · exact n8848_0_0j6
  · exact n8848_0_0j7
  · exact n8848_0_0j8
  · exact n8848_0_0j9
  · exact n8848_0_0j10
private theorem n8849_0_0j0 : SpanFeatureComponent (atomOwner ⟨8849,by decide⟩) 134 (⟨475685171,707788800,by decide,by decide⟩ : ℚ) (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8849_0_0v (by simp) n8849_0_0t0
private theorem n8849_0_0j1 : SpanFeatureComponent (atomOwner ⟨8849,by decide⟩) 134 (⟨475685171,707788800,by decide,by decide⟩ : ℚ) (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8849_0_0v (by simp) n8849_0_0t1
private theorem n8849_0_0j2 : SpanFeatureComponent (atomOwner ⟨8849,by decide⟩) 134 (⟨475685171,707788800,by decide,by decide⟩ : ℚ) (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8849_0_0v (by simp) n8849_0_0t2
private theorem n8849_0_0j3 : SpanFeatureComponent (atomOwner ⟨8849,by decide⟩) 134 (⟨475685171,707788800,by decide,by decide⟩ : ℚ) (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8849_0_0v (by simp) n8849_0_0t3
private theorem n8849_0_0j5 : SpanFeatureComponent (atomOwner ⟨8849,by decide⟩) 134 (⟨475685171,707788800,by decide,by decide⟩ : ℚ) (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8849_0_0v (by simp) n8849_0_0t5
private theorem n8849_0_0j6 : SpanFeatureComponent (atomOwner ⟨8849,by decide⟩) 134 (⟨475685171,707788800,by decide,by decide⟩ : ℚ) (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8849_0_0v (fun _ => activeSpan134) n8849_0_0t6
private theorem n8849_0_0j7 : SpanFeatureComponent (atomOwner ⟨8849,by decide⟩) 134 (⟨475685171,707788800,by decide,by decide⟩ : ℚ) (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8849_0_0v (by simp) n8849_0_0t7
private theorem n8849_0_0j8 : SpanFeatureComponent (atomOwner ⟨8849,by decide⟩) 134 (⟨475685171,707788800,by decide,by decide⟩ : ℚ) (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8849_0_0v (by simp) n8849_0_0t8
private theorem n8849_0_0j9 : SpanFeatureComponent (atomOwner ⟨8849,by decide⟩) 134 (⟨475685171,707788800,by decide,by decide⟩ : ℚ) (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8849_0_0v (by simp) n8849_0_0t9
private theorem n8849_0_0j4 : SpanFeatureComponent (atomOwner ⟨8849,by decide⟩) 134 (⟨475685171,707788800,by decide,by decide⟩ : ℚ) (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8849_valid endpointValue8850_valid endpointPass8849_4
private theorem n8849_0_0j10 : SpanFeatureComponent (atomOwner ⟨8849,by decide⟩) 134 (⟨475685171,707788800,by decide,by decide⟩ : ℚ) (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8849_valid endpointValue8850_valid endpointPass8849_10
theorem atomReplay8849 : Numerics.SpanFeatureBounds (atomOwner ⟨8849,by decide⟩) (atomSpan ⟨8849,by decide⟩) (atomLeft ⟨8849,by decide⟩) (atomRight ⟨8849,by decide⟩) := by
  have hs : atomSpan ⟨8849,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8849,by decide⟩ = (⟨475685171,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8849,by decide⟩ = (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8849_0_0j0
  · exact n8849_0_0j1
  · exact n8849_0_0j2
  · exact n8849_0_0j3
  · exact n8849_0_0j4
  · exact n8849_0_0j5
  · exact n8849_0_0j6
  · exact n8849_0_0j7
  · exact n8849_0_0j8
  · exact n8849_0_0j9
  · exact n8849_0_0j10
private theorem n8850_0_0j0 : SpanFeatureComponent (atomOwner ⟨8850,by decide⟩) 134 (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) (⟨140947799,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8850_0_0v (by simp) n8850_0_0t0
private theorem n8850_0_0j1 : SpanFeatureComponent (atomOwner ⟨8850,by decide⟩) 134 (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) (⟨140947799,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8850_0_0v (by simp) n8850_0_0t1
private theorem n8850_0_0j2 : SpanFeatureComponent (atomOwner ⟨8850,by decide⟩) 134 (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) (⟨140947799,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8850_0_0v (by simp) n8850_0_0t2
private theorem n8850_0_0j3 : SpanFeatureComponent (atomOwner ⟨8850,by decide⟩) 134 (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) (⟨140947799,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8850_0_0v (by simp) n8850_0_0t3
private theorem n8850_0_0j5 : SpanFeatureComponent (atomOwner ⟨8850,by decide⟩) 134 (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) (⟨140947799,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8850_0_0v (by simp) n8850_0_0t5
private theorem n8850_0_0j6 : SpanFeatureComponent (atomOwner ⟨8850,by decide⟩) 134 (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) (⟨140947799,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8850_0_0v (fun _ => activeSpan134) n8850_0_0t6
private theorem n8850_0_0j7 : SpanFeatureComponent (atomOwner ⟨8850,by decide⟩) 134 (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) (⟨140947799,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8850_0_0v (by simp) n8850_0_0t7
private theorem n8850_0_0j8 : SpanFeatureComponent (atomOwner ⟨8850,by decide⟩) 134 (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) (⟨140947799,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8850_0_0v (by simp) n8850_0_0t8
private theorem n8850_0_0j9 : SpanFeatureComponent (atomOwner ⟨8850,by decide⟩) 134 (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) (⟨140947799,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8850_0_0v (by simp) n8850_0_0t9
private theorem n8850_0_0j4 : SpanFeatureComponent (atomOwner ⟨8850,by decide⟩) 134 (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) (⟨140947799,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8850_valid endpointValue8851_valid endpointPass8850_4
private theorem n8850_0_0j10 : SpanFeatureComponent (atomOwner ⟨8850,by decide⟩) 134 (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) (⟨140947799,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8850_valid endpointValue8851_valid endpointPass8850_10
theorem atomReplay8850 : Numerics.SpanFeatureBounds (atomOwner ⟨8850,by decide⟩) (atomSpan ⟨8850,by decide⟩) (atomLeft ⟨8850,by decide⟩) (atomRight ⟨8850,by decide⟩) := by
  have hs : atomSpan ⟨8850,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8850,by decide⟩ = (⟨6088857527,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8850,by decide⟩ = (⟨140947799,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8850_0_0j0
  · exact n8850_0_0j1
  · exact n8850_0_0j2
  · exact n8850_0_0j3
  · exact n8850_0_0j4
  · exact n8850_0_0j5
  · exact n8850_0_0j6
  · exact n8850_0_0j7
  · exact n8850_0_0j8
  · exact n8850_0_0j9
  · exact n8850_0_0j10
private theorem n8851_0_0j0 : SpanFeatureComponent (atomOwner ⟨8851,by decide⟩) 134 (⟨140947799,209715200,by decide,by decide⟩ : ℚ) (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8851_0_0v (by simp) n8851_0_0t0
private theorem n8851_0_0j1 : SpanFeatureComponent (atomOwner ⟨8851,by decide⟩) 134 (⟨140947799,209715200,by decide,by decide⟩ : ℚ) (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8851_0_0v (by simp) n8851_0_0t1
private theorem n8851_0_0j2 : SpanFeatureComponent (atomOwner ⟨8851,by decide⟩) 134 (⟨140947799,209715200,by decide,by decide⟩ : ℚ) (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8851_0_0v (by simp) n8851_0_0t2
private theorem n8851_0_0j3 : SpanFeatureComponent (atomOwner ⟨8851,by decide⟩) 134 (⟨140947799,209715200,by decide,by decide⟩ : ℚ) (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8851_0_0v (by simp) n8851_0_0t3
private theorem n8851_0_0j5 : SpanFeatureComponent (atomOwner ⟨8851,by decide⟩) 134 (⟨140947799,209715200,by decide,by decide⟩ : ℚ) (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8851_0_0v (by simp) n8851_0_0t5
private theorem n8851_0_0j6 : SpanFeatureComponent (atomOwner ⟨8851,by decide⟩) 134 (⟨140947799,209715200,by decide,by decide⟩ : ℚ) (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8851_0_0v (fun _ => activeSpan134) n8851_0_0t6
private theorem n8851_0_0j7 : SpanFeatureComponent (atomOwner ⟨8851,by decide⟩) 134 (⟨140947799,209715200,by decide,by decide⟩ : ℚ) (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8851_0_0v (by simp) n8851_0_0t7
private theorem n8851_0_0j8 : SpanFeatureComponent (atomOwner ⟨8851,by decide⟩) 134 (⟨140947799,209715200,by decide,by decide⟩ : ℚ) (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8851_0_0v (by simp) n8851_0_0t8
private theorem n8851_0_0j9 : SpanFeatureComponent (atomOwner ⟨8851,by decide⟩) 134 (⟨140947799,209715200,by decide,by decide⟩ : ℚ) (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8851_0_0v (by simp) n8851_0_0t9
private theorem n8851_0_0j4 : SpanFeatureComponent (atomOwner ⟨8851,by decide⟩) 134 (⟨140947799,209715200,by decide,by decide⟩ : ℚ) (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8851_valid endpointValue8852_valid endpointPass8851_4
private theorem n8851_0_0j10 : SpanFeatureComponent (atomOwner ⟨8851,by decide⟩) 134 (⟨140947799,209715200,by decide,by decide⟩ : ℚ) (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8851_valid endpointValue8852_valid endpointPass8851_10
theorem atomReplay8851 : Numerics.SpanFeatureBounds (atomOwner ⟨8851,by decide⟩) (atomSpan ⟨8851,by decide⟩) (atomLeft ⟨8851,by decide⟩) (atomRight ⟨8851,by decide⟩) := by
  have hs : atomSpan ⟨8851,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8851,by decide⟩ = (⟨140947799,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8851,by decide⟩ = (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8851_0_0j0
  · exact n8851_0_0j1
  · exact n8851_0_0j2
  · exact n8851_0_0j3
  · exact n8851_0_0j4
  · exact n8851_0_0j5
  · exact n8851_0_0j6
  · exact n8851_0_0j7
  · exact n8851_0_0j8
  · exact n8851_0_0j9
  · exact n8851_0_0j10
private theorem n8852_0_0j0 : SpanFeatureComponent (atomOwner ⟨8852,by decide⟩) 134 (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) (⟨59464061,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8852_0_0v (by simp) n8852_0_0t0
private theorem n8852_0_0j1 : SpanFeatureComponent (atomOwner ⟨8852,by decide⟩) 134 (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) (⟨59464061,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8852_0_0v (by simp) n8852_0_0t1
private theorem n8852_0_0j2 : SpanFeatureComponent (atomOwner ⟨8852,by decide⟩) 134 (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) (⟨59464061,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8852_0_0v (by simp) n8852_0_0t2
private theorem n8852_0_0j3 : SpanFeatureComponent (atomOwner ⟨8852,by decide⟩) 134 (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) (⟨59464061,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8852_0_0v (by simp) n8852_0_0t3
private theorem n8852_0_0j5 : SpanFeatureComponent (atomOwner ⟨8852,by decide⟩) 134 (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) (⟨59464061,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8852_0_0v (by simp) n8852_0_0t5
private theorem n8852_0_0j6 : SpanFeatureComponent (atomOwner ⟨8852,by decide⟩) 134 (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) (⟨59464061,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8852_0_0v (fun _ => activeSpan134) n8852_0_0t6
private theorem n8852_0_0j7 : SpanFeatureComponent (atomOwner ⟨8852,by decide⟩) 134 (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) (⟨59464061,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8852_0_0v (by simp) n8852_0_0t7
private theorem n8852_0_0j8 : SpanFeatureComponent (atomOwner ⟨8852,by decide⟩) 134 (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) (⟨59464061,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8852_0_0v (by simp) n8852_0_0t8
private theorem n8852_0_0j9 : SpanFeatureComponent (atomOwner ⟨8852,by decide⟩) 134 (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) (⟨59464061,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8852_0_0v (by simp) n8852_0_0t9
private theorem n8852_0_0j4 : SpanFeatureComponent (atomOwner ⟨8852,by decide⟩) 134 (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) (⟨59464061,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8852_valid endpointValue8853_valid endpointPass8852_4
private theorem n8852_0_0j10 : SpanFeatureComponent (atomOwner ⟨8852,by decide⟩) 134 (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) (⟨59464061,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8852_valid endpointValue8853_valid endpointPass8852_10
theorem atomReplay8852 : Numerics.SpanFeatureBounds (atomOwner ⟨8852,by decide⟩) (atomSpan ⟨8852,by decide⟩) (atomLeft ⟨8852,by decide⟩) (atomRight ⟨8852,by decide⟩) := by
  have hs : atomSpan ⟨8852,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8852,by decide⟩ = (⟨6089032357,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8852,by decide⟩ = (⟨59464061,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8852_0_0j0
  · exact n8852_0_0j1
  · exact n8852_0_0j2
  · exact n8852_0_0j3
  · exact n8852_0_0j4
  · exact n8852_0_0j5
  · exact n8852_0_0j6
  · exact n8852_0_0j7
  · exact n8852_0_0j8
  · exact n8852_0_0j9
  · exact n8852_0_0j10
private theorem n8853_0_0j0 : SpanFeatureComponent (atomOwner ⟨8853,by decide⟩) 134 (⟨59464061,88473600,by decide,by decide⟩ : ℚ) (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8853_0_0v (by simp) n8853_0_0t0
private theorem n8853_0_0j1 : SpanFeatureComponent (atomOwner ⟨8853,by decide⟩) 134 (⟨59464061,88473600,by decide,by decide⟩ : ℚ) (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8853_0_0v (by simp) n8853_0_0t1
private theorem n8853_0_0j2 : SpanFeatureComponent (atomOwner ⟨8853,by decide⟩) 134 (⟨59464061,88473600,by decide,by decide⟩ : ℚ) (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8853_0_0v (by simp) n8853_0_0t2
private theorem n8853_0_0j3 : SpanFeatureComponent (atomOwner ⟨8853,by decide⟩) 134 (⟨59464061,88473600,by decide,by decide⟩ : ℚ) (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8853_0_0v (by simp) n8853_0_0t3
private theorem n8853_0_0j5 : SpanFeatureComponent (atomOwner ⟨8853,by decide⟩) 134 (⟨59464061,88473600,by decide,by decide⟩ : ℚ) (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8853_0_0v (by simp) n8853_0_0t5
private theorem n8853_0_0j6 : SpanFeatureComponent (atomOwner ⟨8853,by decide⟩) 134 (⟨59464061,88473600,by decide,by decide⟩ : ℚ) (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8853_0_0v (fun _ => activeSpan134) n8853_0_0t6
private theorem n8853_0_0j7 : SpanFeatureComponent (atomOwner ⟨8853,by decide⟩) 134 (⟨59464061,88473600,by decide,by decide⟩ : ℚ) (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8853_0_0v (by simp) n8853_0_0t7
private theorem n8853_0_0j8 : SpanFeatureComponent (atomOwner ⟨8853,by decide⟩) 134 (⟨59464061,88473600,by decide,by decide⟩ : ℚ) (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8853_0_0v (by simp) n8853_0_0t8
private theorem n8853_0_0j9 : SpanFeatureComponent (atomOwner ⟨8853,by decide⟩) 134 (⟨59464061,88473600,by decide,by decide⟩ : ℚ) (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8853_0_0v (by simp) n8853_0_0t9
private theorem n8853_0_0j4 : SpanFeatureComponent (atomOwner ⟨8853,by decide⟩) 134 (⟨59464061,88473600,by decide,by decide⟩ : ℚ) (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8853_valid endpointValue8854_valid endpointPass8853_4
private theorem n8853_0_0j10 : SpanFeatureComponent (atomOwner ⟨8853,by decide⟩) 134 (⟨59464061,88473600,by decide,by decide⟩ : ℚ) (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8853_valid endpointValue8854_valid endpointPass8853_10
theorem atomReplay8853 : Numerics.SpanFeatureBounds (atomOwner ⟨8853,by decide⟩) (atomSpan ⟨8853,by decide⟩) (atomLeft ⟨8853,by decide⟩) (atomRight ⟨8853,by decide⟩) := by
  have hs : atomSpan ⟨8853,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8853,by decide⟩ = (⟨59464061,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8853,by decide⟩ = (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8853_0_0j0
  · exact n8853_0_0j1
  · exact n8853_0_0j2
  · exact n8853_0_0j3
  · exact n8853_0_0j4
  · exact n8853_0_0j5
  · exact n8853_0_0j6
  · exact n8853_0_0j7
  · exact n8853_0_0j8
  · exact n8853_0_0j9
  · exact n8853_0_0j10
private theorem n8854_0_0j0 : SpanFeatureComponent (atomOwner ⟨8854,by decide⟩) 134 (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8854_0_0v (by simp) n8854_0_0t0
private theorem n8854_0_0j1 : SpanFeatureComponent (atomOwner ⟨8854,by decide⟩) 134 (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8854_0_0v (by simp) n8854_0_0t1
private theorem n8854_0_0j2 : SpanFeatureComponent (atomOwner ⟨8854,by decide⟩) 134 (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8854_0_0v (by simp) n8854_0_0t2
private theorem n8854_0_0j3 : SpanFeatureComponent (atomOwner ⟨8854,by decide⟩) 134 (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8854_0_0v (by simp) n8854_0_0t3
private theorem n8854_0_0j5 : SpanFeatureComponent (atomOwner ⟨8854,by decide⟩) 134 (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8854_0_0v (by simp) n8854_0_0t5
private theorem n8854_0_0j6 : SpanFeatureComponent (atomOwner ⟨8854,by decide⟩) 134 (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8854_0_0v (fun _ => activeSpan134) n8854_0_0t6
private theorem n8854_0_0j7 : SpanFeatureComponent (atomOwner ⟨8854,by decide⟩) 134 (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8854_0_0v (by simp) n8854_0_0t7
private theorem n8854_0_0j8 : SpanFeatureComponent (atomOwner ⟨8854,by decide⟩) 134 (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8854_0_0v (by simp) n8854_0_0t8
private theorem n8854_0_0j9 : SpanFeatureComponent (atomOwner ⟨8854,by decide⟩) 134 (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8854_0_0v (by simp) n8854_0_0t9
private theorem n8854_0_0j4 : SpanFeatureComponent (atomOwner ⟨8854,by decide⟩) 134 (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8854_valid endpointValue8855_valid endpointPass8854_4
private theorem n8854_0_0j10 : SpanFeatureComponent (atomOwner ⟨8854,by decide⟩) 134 (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8854_valid endpointValue8855_valid endpointPass8854_10
theorem atomReplay8854 : Numerics.SpanFeatureBounds (atomOwner ⟨8854,by decide⟩) (atomSpan ⟨8854,by decide⟩) (atomLeft ⟨8854,by decide⟩) (atomRight ⟨8854,by decide⟩) := by
  have hs : atomSpan ⟨8854,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8854,by decide⟩ = (⟨1127630997,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8854,by decide⟩ = (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8854_0_0j0
  · exact n8854_0_0j1
  · exact n8854_0_0j2
  · exact n8854_0_0j3
  · exact n8854_0_0j4
  · exact n8854_0_0j5
  · exact n8854_0_0j6
  · exact n8854_0_0j7
  · exact n8854_0_0j8
  · exact n8854_0_0j9
  · exact n8854_0_0j10
private theorem n8855_0_0j0 : SpanFeatureComponent (atomOwner ⟨8855,by decide⟩) 134 (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8855_0_0v (by simp) n8855_0_0t0
private theorem n8855_0_0j1 : SpanFeatureComponent (atomOwner ⟨8855,by decide⟩) 134 (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8855_0_0v (by simp) n8855_0_0t1
private theorem n8855_0_0j2 : SpanFeatureComponent (atomOwner ⟨8855,by decide⟩) 134 (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8855_0_0v (by simp) n8855_0_0t2
private theorem n8855_0_0j3 : SpanFeatureComponent (atomOwner ⟨8855,by decide⟩) 134 (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8855_0_0v (by simp) n8855_0_0t3
private theorem n8855_0_0j5 : SpanFeatureComponent (atomOwner ⟨8855,by decide⟩) 134 (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8855_0_0v (by simp) n8855_0_0t5
private theorem n8855_0_0j6 : SpanFeatureComponent (atomOwner ⟨8855,by decide⟩) 134 (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8855_0_0v (fun _ => activeSpan134) n8855_0_0t6
private theorem n8855_0_0j7 : SpanFeatureComponent (atomOwner ⟨8855,by decide⟩) 134 (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8855_0_0v (by simp) n8855_0_0t7
private theorem n8855_0_0j8 : SpanFeatureComponent (atomOwner ⟨8855,by decide⟩) 134 (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8855_0_0v (by simp) n8855_0_0t8
private theorem n8855_0_0j9 : SpanFeatureComponent (atomOwner ⟨8855,by decide⟩) 134 (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8855_0_0v (by simp) n8855_0_0t9
private theorem n8855_0_0j4 : SpanFeatureComponent (atomOwner ⟨8855,by decide⟩) 134 (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8855_valid endpointValue8856_valid endpointPass8855_4
private theorem n8855_0_0j10 : SpanFeatureComponent (atomOwner ⟨8855,by decide⟩) 134 (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8855_valid endpointValue8856_valid endpointPass8855_10
theorem atomReplay8855 : Numerics.SpanFeatureBounds (atomOwner ⟨8855,by decide⟩) (atomSpan ⟨8855,by decide⟩) (atomLeft ⟨8855,by decide⟩) (atomRight ⟨8855,by decide⟩) := by
  have hs : atomSpan ⟨8855,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8855,by decide⟩ = (⟨761161871,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8855,by decide⟩ = (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8855_0_0j0
  · exact n8855_0_0j1
  · exact n8855_0_0j2
  · exact n8855_0_0j3
  · exact n8855_0_0j4
  · exact n8855_0_0j5
  · exact n8855_0_0j6
  · exact n8855_0_0j7
  · exact n8855_0_0j8
  · exact n8855_0_0j9
  · exact n8855_0_0j10
private theorem n8856_0_0j0 : SpanFeatureComponent (atomOwner ⟨8856,by decide⟩) 134 (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) (⟨3523999,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8856_0_0v (by simp) n8856_0_0t0
private theorem n8856_0_0j1 : SpanFeatureComponent (atomOwner ⟨8856,by decide⟩) 134 (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) (⟨3523999,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8856_0_0v (by simp) n8856_0_0t1
private theorem n8856_0_0j2 : SpanFeatureComponent (atomOwner ⟨8856,by decide⟩) 134 (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) (⟨3523999,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8856_0_0v (by simp) n8856_0_0t2
private theorem n8856_0_0j3 : SpanFeatureComponent (atomOwner ⟨8856,by decide⟩) 134 (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) (⟨3523999,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8856_0_0v (by simp) n8856_0_0t3
private theorem n8856_0_0j5 : SpanFeatureComponent (atomOwner ⟨8856,by decide⟩) 134 (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) (⟨3523999,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8856_0_0v (by simp) n8856_0_0t5
private theorem n8856_0_0j6 : SpanFeatureComponent (atomOwner ⟨8856,by decide⟩) 134 (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) (⟨3523999,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8856_0_0v (fun _ => activeSpan134) n8856_0_0t6
private theorem n8856_0_0j7 : SpanFeatureComponent (atomOwner ⟨8856,by decide⟩) 134 (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) (⟨3523999,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8856_0_0v (by simp) n8856_0_0t7
private theorem n8856_0_0j8 : SpanFeatureComponent (atomOwner ⟨8856,by decide⟩) 134 (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) (⟨3523999,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8856_0_0v (by simp) n8856_0_0t8
private theorem n8856_0_0j9 : SpanFeatureComponent (atomOwner ⟨8856,by decide⟩) 134 (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) (⟨3523999,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8856_0_0v (by simp) n8856_0_0t9
private theorem n8856_0_0j4 : SpanFeatureComponent (atomOwner ⟨8856,by decide⟩) 134 (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) (⟨3523999,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8856_valid endpointValue8857_valid endpointPass8856_4
private theorem n8856_0_0j10 : SpanFeatureComponent (atomOwner ⟨8856,by decide⟩) 134 (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) (⟨3523999,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8856_valid endpointValue8857_valid endpointPass8856_10
theorem atomReplay8856 : Numerics.SpanFeatureBounds (atomOwner ⟨8856,by decide⟩) (atomSpan ⟨8856,by decide⟩) (atomLeft ⟨8856,by decide⟩) (atomRight ⟨8856,by decide⟩) := by
  have hs : atomSpan ⟨8856,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8856,by decide⟩ = (⟨30446912989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8856,by decide⟩ = (⟨3523999,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8856_0_0j0
  · exact n8856_0_0j1
  · exact n8856_0_0j2
  · exact n8856_0_0j3
  · exact n8856_0_0j4
  · exact n8856_0_0j5
  · exact n8856_0_0j6
  · exact n8856_0_0j7
  · exact n8856_0_0j8
  · exact n8856_0_0j9
  · exact n8856_0_0j10
private theorem n8857_0_0j0 : SpanFeatureComponent (atomOwner ⟨8857,by decide⟩) 134 (⟨3523999,5242880,by decide,by decide⟩ : ℚ) (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8857_0_0v (by simp) n8857_0_0t0
private theorem n8857_0_0j1 : SpanFeatureComponent (atomOwner ⟨8857,by decide⟩) 134 (⟨3523999,5242880,by decide,by decide⟩ : ℚ) (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8857_0_0v (by simp) n8857_0_0t1
private theorem n8857_0_0j2 : SpanFeatureComponent (atomOwner ⟨8857,by decide⟩) 134 (⟨3523999,5242880,by decide,by decide⟩ : ℚ) (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8857_0_0v (by simp) n8857_0_0t2
private theorem n8857_0_0j3 : SpanFeatureComponent (atomOwner ⟨8857,by decide⟩) 134 (⟨3523999,5242880,by decide,by decide⟩ : ℚ) (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8857_0_0v (by simp) n8857_0_0t3
private theorem n8857_0_0j5 : SpanFeatureComponent (atomOwner ⟨8857,by decide⟩) 134 (⟨3523999,5242880,by decide,by decide⟩ : ℚ) (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8857_0_0v (by simp) n8857_0_0t5
private theorem n8857_0_0j6 : SpanFeatureComponent (atomOwner ⟨8857,by decide⟩) 134 (⟨3523999,5242880,by decide,by decide⟩ : ℚ) (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8857_0_0v (fun _ => activeSpan134) n8857_0_0t6
private theorem n8857_0_0j7 : SpanFeatureComponent (atomOwner ⟨8857,by decide⟩) 134 (⟨3523999,5242880,by decide,by decide⟩ : ℚ) (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8857_0_0v (by simp) n8857_0_0t7
private theorem n8857_0_0j8 : SpanFeatureComponent (atomOwner ⟨8857,by decide⟩) 134 (⟨3523999,5242880,by decide,by decide⟩ : ℚ) (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8857_0_0v (by simp) n8857_0_0t8
private theorem n8857_0_0j9 : SpanFeatureComponent (atomOwner ⟨8857,by decide⟩) 134 (⟨3523999,5242880,by decide,by decide⟩ : ℚ) (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8857_0_0v (by simp) n8857_0_0t9
private theorem n8857_0_0j4 : SpanFeatureComponent (atomOwner ⟨8857,by decide⟩) 134 (⟨3523999,5242880,by decide,by decide⟩ : ℚ) (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8857_valid endpointValue8858_valid endpointPass8857_4
private theorem n8857_0_0j10 : SpanFeatureComponent (atomOwner ⟨8857,by decide⟩) 134 (⟨3523999,5242880,by decide,by decide⟩ : ℚ) (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8857_valid endpointValue8858_valid endpointPass8857_10
theorem atomReplay8857 : Numerics.SpanFeatureBounds (atomOwner ⟨8857,by decide⟩) (atomSpan ⟨8857,by decide⟩) (atomLeft ⟨8857,by decide⟩) (atomRight ⟨8857,by decide⟩) := by
  have hs : atomSpan ⟨8857,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8857,by decide⟩ = (⟨3523999,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8857,by decide⟩ = (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8857_0_0j0
  · exact n8857_0_0j1
  · exact n8857_0_0j2
  · exact n8857_0_0j3
  · exact n8857_0_0j4
  · exact n8857_0_0j5
  · exact n8857_0_0j6
  · exact n8857_0_0j7
  · exact n8857_0_0j8
  · exact n8857_0_0j9
  · exact n8857_0_0j10
private theorem n8858_0_0j0 : SpanFeatureComponent (atomOwner ⟨8858,by decide⟩) 134 (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8858_0_0v (by simp) n8858_0_0t0
private theorem n8858_0_0j1 : SpanFeatureComponent (atomOwner ⟨8858,by decide⟩) 134 (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8858_0_0v (by simp) n8858_0_0t1
private theorem n8858_0_0j2 : SpanFeatureComponent (atomOwner ⟨8858,by decide⟩) 134 (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8858_0_0v (by simp) n8858_0_0t2
private theorem n8858_0_0j3 : SpanFeatureComponent (atomOwner ⟨8858,by decide⟩) 134 (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8858_0_0v (by simp) n8858_0_0t3
private theorem n8858_0_0j5 : SpanFeatureComponent (atomOwner ⟨8858,by decide⟩) 134 (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8858_0_0v (by simp) n8858_0_0t5
private theorem n8858_0_0j6 : SpanFeatureComponent (atomOwner ⟨8858,by decide⟩) 134 (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8858_0_0v (fun _ => activeSpan134) n8858_0_0t6
private theorem n8858_0_0j7 : SpanFeatureComponent (atomOwner ⟨8858,by decide⟩) 134 (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8858_0_0v (by simp) n8858_0_0t7
private theorem n8858_0_0j8 : SpanFeatureComponent (atomOwner ⟨8858,by decide⟩) 134 (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8858_0_0v (by simp) n8858_0_0t8
private theorem n8858_0_0j9 : SpanFeatureComponent (atomOwner ⟨8858,by decide⟩) 134 (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8858_0_0v (by simp) n8858_0_0t9
private theorem n8858_0_0j4 : SpanFeatureComponent (atomOwner ⟨8858,by decide⟩) 134 (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8858_valid endpointValue8859_valid endpointPass8858_4
private theorem n8858_0_0j10 : SpanFeatureComponent (atomOwner ⟨8858,by decide⟩) 134 (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8858_valid endpointValue8859_valid endpointPass8858_10
theorem atomReplay8858 : Numerics.SpanFeatureBounds (atomOwner ⟨8858,by decide⟩) (atomSpan ⟨8858,by decide⟩) (atomLeft ⟨8858,by decide⟩) (atomRight ⟨8858,by decide⟩) := by
  have hs : atomSpan ⟨8858,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8858,by decide⟩ = (⟨30447789947,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8858,by decide⟩ = (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8858_0_0j0
  · exact n8858_0_0j1
  · exact n8858_0_0j2
  · exact n8858_0_0j3
  · exact n8858_0_0j4
  · exact n8858_0_0j5
  · exact n8858_0_0j6
  · exact n8858_0_0j7
  · exact n8858_0_0j8
  · exact n8858_0_0j9
  · exact n8858_0_0j10
private theorem n8859_0_0j0 : SpanFeatureComponent (atomOwner ⟨8859,by decide⟩) 134 (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) (⟨225545687,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8859_0_0v (by simp) n8859_0_0t0
private theorem n8859_0_0j1 : SpanFeatureComponent (atomOwner ⟨8859,by decide⟩) 134 (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) (⟨225545687,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8859_0_0v (by simp) n8859_0_0t1
private theorem n8859_0_0j2 : SpanFeatureComponent (atomOwner ⟨8859,by decide⟩) 134 (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) (⟨225545687,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8859_0_0v (by simp) n8859_0_0t2
private theorem n8859_0_0j3 : SpanFeatureComponent (atomOwner ⟨8859,by decide⟩) 134 (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) (⟨225545687,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8859_0_0v (by simp) n8859_0_0t3
private theorem n8859_0_0j5 : SpanFeatureComponent (atomOwner ⟨8859,by decide⟩) 134 (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) (⟨225545687,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8859_0_0v (by simp) n8859_0_0t5
private theorem n8859_0_0j6 : SpanFeatureComponent (atomOwner ⟨8859,by decide⟩) 134 (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) (⟨225545687,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8859_0_0v (fun _ => activeSpan134) n8859_0_0t6
private theorem n8859_0_0j7 : SpanFeatureComponent (atomOwner ⟨8859,by decide⟩) 134 (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) (⟨225545687,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8859_0_0v (by simp) n8859_0_0t7
private theorem n8859_0_0j8 : SpanFeatureComponent (atomOwner ⟨8859,by decide⟩) 134 (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) (⟨225545687,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8859_0_0v (by simp) n8859_0_0t8
private theorem n8859_0_0j9 : SpanFeatureComponent (atomOwner ⟨8859,by decide⟩) 134 (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) (⟨225545687,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8859_0_0v (by simp) n8859_0_0t9
private theorem n8859_0_0j4 : SpanFeatureComponent (atomOwner ⟨8859,by decide⟩) 134 (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) (⟨225545687,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8859_valid endpointValue8860_valid endpointPass8859_4
private theorem n8859_0_0j10 : SpanFeatureComponent (atomOwner ⟨8859,by decide⟩) 134 (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) (⟨225545687,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8859_valid endpointValue8860_valid endpointPass8859_10
theorem atomReplay8859 : Numerics.SpanFeatureBounds (atomOwner ⟨8859,by decide⟩) (atomSpan ⟨8859,by decide⟩) (atomLeft ⟨8859,by decide⟩) (atomRight ⟨8859,by decide⟩) := by
  have hs : atomSpan ⟨8859,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8859,by decide⟩ = (⟨3806028593,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8859,by decide⟩ = (⟨225545687,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8859_0_0j0
  · exact n8859_0_0j1
  · exact n8859_0_0j2
  · exact n8859_0_0j3
  · exact n8859_0_0j4
  · exact n8859_0_0j5
  · exact n8859_0_0j6
  · exact n8859_0_0j7
  · exact n8859_0_0j8
  · exact n8859_0_0j9
  · exact n8859_0_0j10
private theorem n8860_0_0j0 : SpanFeatureComponent (atomOwner ⟨8860,by decide⟩) 134 (⟨225545687,335544320,by decide,by decide⟩ : ℚ) (⟨929233,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8860_0_0v (by simp) n8860_0_0t0
private theorem n8860_0_0j1 : SpanFeatureComponent (atomOwner ⟨8860,by decide⟩) 134 (⟨225545687,335544320,by decide,by decide⟩ : ℚ) (⟨929233,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8860_0_0v (by simp) n8860_0_0t1
private theorem n8860_0_0j2 : SpanFeatureComponent (atomOwner ⟨8860,by decide⟩) 134 (⟨225545687,335544320,by decide,by decide⟩ : ℚ) (⟨929233,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8860_0_0v (by simp) n8860_0_0t2
private theorem n8860_0_0j3 : SpanFeatureComponent (atomOwner ⟨8860,by decide⟩) 134 (⟨225545687,335544320,by decide,by decide⟩ : ℚ) (⟨929233,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8860_0_0v (by simp) n8860_0_0t3
private theorem n8860_0_0j5 : SpanFeatureComponent (atomOwner ⟨8860,by decide⟩) 134 (⟨225545687,335544320,by decide,by decide⟩ : ℚ) (⟨929233,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8860_0_0v (by simp) n8860_0_0t5
private theorem n8860_0_0j6 : SpanFeatureComponent (atomOwner ⟨8860,by decide⟩) 134 (⟨225545687,335544320,by decide,by decide⟩ : ℚ) (⟨929233,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8860_0_0v (fun _ => activeSpan134) n8860_0_0t6
private theorem n8860_0_0j7 : SpanFeatureComponent (atomOwner ⟨8860,by decide⟩) 134 (⟨225545687,335544320,by decide,by decide⟩ : ℚ) (⟨929233,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8860_0_0v (by simp) n8860_0_0t7
private theorem n8860_0_0j8 : SpanFeatureComponent (atomOwner ⟨8860,by decide⟩) 134 (⟨225545687,335544320,by decide,by decide⟩ : ℚ) (⟨929233,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8860_0_0v (by simp) n8860_0_0t8
private theorem n8860_0_0j9 : SpanFeatureComponent (atomOwner ⟨8860,by decide⟩) 134 (⟨225545687,335544320,by decide,by decide⟩ : ℚ) (⟨929233,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8860_0_0v (by simp) n8860_0_0t9
private theorem n8860_0_0j4 : SpanFeatureComponent (atomOwner ⟨8860,by decide⟩) 134 (⟨225545687,335544320,by decide,by decide⟩ : ℚ) (⟨929233,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8860_valid endpointValue8861_valid endpointPass8860_4
private theorem n8860_0_0j10 : SpanFeatureComponent (atomOwner ⟨8860,by decide⟩) 134 (⟨225545687,335544320,by decide,by decide⟩ : ℚ) (⟨929233,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8860_valid endpointValue8861_valid endpointPass8860_10
theorem atomReplay8860 : Numerics.SpanFeatureBounds (atomOwner ⟨8860,by decide⟩) (atomSpan ⟨8860,by decide⟩) (atomLeft ⟨8860,by decide⟩) (atomRight ⟨8860,by decide⟩) := by
  have hs : atomSpan ⟨8860,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8860,by decide⟩ = (⟨225545687,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8860,by decide⟩ = (⟨929233,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8860_0_0j0
  · exact n8860_0_0j1
  · exact n8860_0_0j2
  · exact n8860_0_0j3
  · exact n8860_0_0j4
  · exact n8860_0_0j5
  · exact n8860_0_0j6
  · exact n8860_0_0j7
  · exact n8860_0_0j8
  · exact n8860_0_0j9
  · exact n8860_0_0j10
private theorem n8861_0_0j0 : SpanFeatureComponent (atomOwner ⟨8861,by decide⟩) 134 (⟨929233,1382400,by decide,by decide⟩ : ℚ) (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8861_0_0v (by simp) n8861_0_0t0
private theorem n8861_0_0j1 : SpanFeatureComponent (atomOwner ⟨8861,by decide⟩) 134 (⟨929233,1382400,by decide,by decide⟩ : ℚ) (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8861_0_0v (by simp) n8861_0_0t1
private theorem n8861_0_0j2 : SpanFeatureComponent (atomOwner ⟨8861,by decide⟩) 134 (⟨929233,1382400,by decide,by decide⟩ : ℚ) (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8861_0_0v (by simp) n8861_0_0t2
private theorem n8861_0_0j3 : SpanFeatureComponent (atomOwner ⟨8861,by decide⟩) 134 (⟨929233,1382400,by decide,by decide⟩ : ℚ) (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8861_0_0v (by simp) n8861_0_0t3
private theorem n8861_0_0j5 : SpanFeatureComponent (atomOwner ⟨8861,by decide⟩) 134 (⟨929233,1382400,by decide,by decide⟩ : ℚ) (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8861_0_0v (by simp) n8861_0_0t5
private theorem n8861_0_0j6 : SpanFeatureComponent (atomOwner ⟨8861,by decide⟩) 134 (⟨929233,1382400,by decide,by decide⟩ : ℚ) (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8861_0_0v (fun _ => activeSpan134) n8861_0_0t6
private theorem n8861_0_0j7 : SpanFeatureComponent (atomOwner ⟨8861,by decide⟩) 134 (⟨929233,1382400,by decide,by decide⟩ : ℚ) (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8861_0_0v (by simp) n8861_0_0t7
private theorem n8861_0_0j8 : SpanFeatureComponent (atomOwner ⟨8861,by decide⟩) 134 (⟨929233,1382400,by decide,by decide⟩ : ℚ) (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8861_0_0v (by simp) n8861_0_0t8
private theorem n8861_0_0j9 : SpanFeatureComponent (atomOwner ⟨8861,by decide⟩) 134 (⟨929233,1382400,by decide,by decide⟩ : ℚ) (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8861_0_0v (by simp) n8861_0_0t9
private theorem n8861_0_0j4 : SpanFeatureComponent (atomOwner ⟨8861,by decide⟩) 134 (⟨929233,1382400,by decide,by decide⟩ : ℚ) (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8861_valid endpointValue8862_valid endpointPass8861_4
private theorem n8861_0_0j10 : SpanFeatureComponent (atomOwner ⟨8861,by decide⟩) 134 (⟨929233,1382400,by decide,by decide⟩ : ℚ) (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8861_valid endpointValue8862_valid endpointPass8861_10
theorem atomReplay8861 : Numerics.SpanFeatureBounds (atomOwner ⟨8861,by decide⟩) (atomSpan ⟨8861,by decide⟩) (atomLeft ⟨8861,by decide⟩) (atomRight ⟨8861,by decide⟩) := by
  have hs : atomSpan ⟨8861,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8861,by decide⟩ = (⟨929233,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8861,by decide⟩ = (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8861_0_0j0
  · exact n8861_0_0j1
  · exact n8861_0_0j2
  · exact n8861_0_0j3
  · exact n8861_0_0j4
  · exact n8861_0_0j5
  · exact n8861_0_0j6
  · exact n8861_0_0j7
  · exact n8861_0_0j8
  · exact n8861_0_0j9
  · exact n8861_0_0j10
private theorem n8862_0_0j0 : SpanFeatureComponent (atomOwner ⟨8862,by decide⟩) 134 (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) (⟨140972157,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8862_0_0v (by simp) n8862_0_0t0
private theorem n8862_0_0j1 : SpanFeatureComponent (atomOwner ⟨8862,by decide⟩) 134 (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) (⟨140972157,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8862_0_0v (by simp) n8862_0_0t1
private theorem n8862_0_0j2 : SpanFeatureComponent (atomOwner ⟨8862,by decide⟩) 134 (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) (⟨140972157,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8862_0_0v (by simp) n8862_0_0t2
private theorem n8862_0_0j3 : SpanFeatureComponent (atomOwner ⟨8862,by decide⟩) 134 (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) (⟨140972157,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8862_0_0v (by simp) n8862_0_0t3
private theorem n8862_0_0j5 : SpanFeatureComponent (atomOwner ⟨8862,by decide⟩) 134 (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) (⟨140972157,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8862_0_0v (by simp) n8862_0_0t5
private theorem n8862_0_0j6 : SpanFeatureComponent (atomOwner ⟨8862,by decide⟩) 134 (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) (⟨140972157,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8862_0_0v (fun _ => activeSpan134) n8862_0_0t6
private theorem n8862_0_0j7 : SpanFeatureComponent (atomOwner ⟨8862,by decide⟩) 134 (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) (⟨140972157,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8862_0_0v (by simp) n8862_0_0t7
private theorem n8862_0_0j8 : SpanFeatureComponent (atomOwner ⟨8862,by decide⟩) 134 (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) (⟨140972157,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8862_0_0v (by simp) n8862_0_0t8
private theorem n8862_0_0j9 : SpanFeatureComponent (atomOwner ⟨8862,by decide⟩) 134 (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) (⟨140972157,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8862_0_0v (by simp) n8862_0_0t9
private theorem n8862_0_0j4 : SpanFeatureComponent (atomOwner ⟨8862,by decide⟩) 134 (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) (⟨140972157,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8862_valid endpointValue8863_valid endpointPass8862_4
private theorem n8862_0_0j10 : SpanFeatureComponent (atomOwner ⟨8862,by decide⟩) 134 (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) (⟨140972157,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8862_valid endpointValue8863_valid endpointPass8862_10
theorem atomReplay8862 : Numerics.SpanFeatureBounds (atomOwner ⟨8862,by decide⟩) (atomSpan ⟨8862,by decide⟩) (atomLeft ⟨8862,by decide⟩) (atomRight ⟨8862,by decide⟩) := by
  have hs : atomSpan ⟨8862,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8862,by decide⟩ = (⟨6089909267,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8862,by decide⟩ = (⟨140972157,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8862_0_0j0
  · exact n8862_0_0j1
  · exact n8862_0_0j2
  · exact n8862_0_0j3
  · exact n8862_0_0j4
  · exact n8862_0_0j5
  · exact n8862_0_0j6
  · exact n8862_0_0j7
  · exact n8862_0_0j8
  · exact n8862_0_0j9
  · exact n8862_0_0j10
private theorem n8863_0_0j0 : SpanFeatureComponent (atomOwner ⟨8863,by decide⟩) 134 (⟨140972157,209715200,by decide,by decide⟩ : ℚ) (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8863_0_0v (by simp) n8863_0_0t0
private theorem n8863_0_0j1 : SpanFeatureComponent (atomOwner ⟨8863,by decide⟩) 134 (⟨140972157,209715200,by decide,by decide⟩ : ℚ) (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8863_0_0v (by simp) n8863_0_0t1
private theorem n8863_0_0j2 : SpanFeatureComponent (atomOwner ⟨8863,by decide⟩) 134 (⟨140972157,209715200,by decide,by decide⟩ : ℚ) (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8863_0_0v (by simp) n8863_0_0t2
private theorem n8863_0_0j3 : SpanFeatureComponent (atomOwner ⟨8863,by decide⟩) 134 (⟨140972157,209715200,by decide,by decide⟩ : ℚ) (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8863_0_0v (by simp) n8863_0_0t3
private theorem n8863_0_0j5 : SpanFeatureComponent (atomOwner ⟨8863,by decide⟩) 134 (⟨140972157,209715200,by decide,by decide⟩ : ℚ) (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8863_0_0v (by simp) n8863_0_0t5
private theorem n8863_0_0j6 : SpanFeatureComponent (atomOwner ⟨8863,by decide⟩) 134 (⟨140972157,209715200,by decide,by decide⟩ : ℚ) (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8863_0_0v (fun _ => activeSpan134) n8863_0_0t6
private theorem n8863_0_0j7 : SpanFeatureComponent (atomOwner ⟨8863,by decide⟩) 134 (⟨140972157,209715200,by decide,by decide⟩ : ℚ) (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8863_0_0v (by simp) n8863_0_0t7
private theorem n8863_0_0j8 : SpanFeatureComponent (atomOwner ⟨8863,by decide⟩) 134 (⟨140972157,209715200,by decide,by decide⟩ : ℚ) (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8863_0_0v (by simp) n8863_0_0t8
private theorem n8863_0_0j9 : SpanFeatureComponent (atomOwner ⟨8863,by decide⟩) 134 (⟨140972157,209715200,by decide,by decide⟩ : ℚ) (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8863_0_0v (by simp) n8863_0_0t9
private theorem n8863_0_0j4 : SpanFeatureComponent (atomOwner ⟨8863,by decide⟩) 134 (⟨140972157,209715200,by decide,by decide⟩ : ℚ) (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8863_valid endpointValue8864_valid endpointPass8863_4
private theorem n8863_0_0j10 : SpanFeatureComponent (atomOwner ⟨8863,by decide⟩) 134 (⟨140972157,209715200,by decide,by decide⟩ : ℚ) (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8863_valid endpointValue8864_valid endpointPass8863_10
theorem atomReplay8863 : Numerics.SpanFeatureBounds (atomOwner ⟨8863,by decide⟩) (atomSpan ⟨8863,by decide⟩) (atomLeft ⟨8863,by decide⟩) (atomRight ⟨8863,by decide⟩) := by
  have hs : atomSpan ⟨8863,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8863,by decide⟩ = (⟨140972157,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8863,by decide⟩ = (⟨30450425669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8863_0_0j0
  · exact n8863_0_0j1
  · exact n8863_0_0j2
  · exact n8863_0_0j3
  · exact n8863_0_0j4
  · exact n8863_0_0j5
  · exact n8863_0_0j6
  · exact n8863_0_0j7
  · exact n8863_0_0j8
  · exact n8863_0_0j9
  · exact n8863_0_0j10

theorem replayPart276 : CoversIndices AtomReplayed 8832 8864 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8832 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8832
  · intro h
    exact atomReplay8833
  · intro h
    exact atomReplay8834
  · intro h
    exact atomReplay8835
  · intro h
    exact atomReplay8836
  · intro h
    exact atomReplay8837
  · intro h
    exact atomReplay8838
  · intro h
    exact atomReplay8839
  · intro h
    exact atomReplay8840
  · intro h
    exact atomReplay8841
  · intro h
    exact atomReplay8842
  · intro h
    exact atomReplay8843
  · intro h
    exact atomReplay8844
  · intro h
    exact atomReplay8845
  · intro h
    exact atomReplay8846
  · intro h
    exact atomReplay8847
  · intro h
    exact atomReplay8848
  · intro h
    exact atomReplay8849
  · intro h
    exact atomReplay8850
  · intro h
    exact atomReplay8851
  · intro h
    exact atomReplay8852
  · intro h
    exact atomReplay8853
  · intro h
    exact atomReplay8854
  · intro h
    exact atomReplay8855
  · intro h
    exact atomReplay8856
  · intro h
    exact atomReplay8857
  · intro h
    exact atomReplay8858
  · intro h
    exact atomReplay8859
  · intro h
    exact atomReplay8860
  · intro h
    exact atomReplay8861
  · intro h
    exact atomReplay8862
  · intro h
    exact atomReplay8863
end Frankl.CertificateFeature
