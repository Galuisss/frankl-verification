import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part013
import Frankl.CertificateFeatureReplay.Part011
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n416_0_0j0 : SpanFeatureComponent (atomOwner ⟨416,by decide⟩) 0 (⟨634151,209715200,by decide,by decide⟩ : ℚ) (⟨10769,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n416_0_0v (by simp) n416_0_0t0
private theorem n416_0_0j1 : SpanFeatureComponent (atomOwner ⟨416,by decide⟩) 0 (⟨634151,209715200,by decide,by decide⟩ : ℚ) (⟨10769,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n416_0_0v (by simp) n416_0_0t1
private theorem n416_0_0j2 : SpanFeatureComponent (atomOwner ⟨416,by decide⟩) 0 (⟨634151,209715200,by decide,by decide⟩ : ℚ) (⟨10769,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n416_0_0v (by simp) n416_0_0t2
private theorem n416_0_0j3 : SpanFeatureComponent (atomOwner ⟨416,by decide⟩) 0 (⟨634151,209715200,by decide,by decide⟩ : ℚ) (⟨10769,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n416_0_0v (by simp) n416_0_0t3
private theorem n416_0_0j5 : SpanFeatureComponent (atomOwner ⟨416,by decide⟩) 0 (⟨634151,209715200,by decide,by decide⟩ : ℚ) (⟨10769,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n416_0_0v (by simp) n416_0_0t5
private theorem n416_0_0j6 : SpanFeatureComponent (atomOwner ⟨416,by decide⟩) 0 (⟨634151,209715200,by decide,by decide⟩ : ℚ) (⟨10769,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n416_0_0v (fun _ => activeSpan0) n416_0_0t6
private theorem n416_0_0j7 : SpanFeatureComponent (atomOwner ⟨416,by decide⟩) 0 (⟨634151,209715200,by decide,by decide⟩ : ℚ) (⟨10769,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n416_0_0v (by simp) n416_0_0t7
private theorem n416_0_0j8 : SpanFeatureComponent (atomOwner ⟨416,by decide⟩) 0 (⟨634151,209715200,by decide,by decide⟩ : ℚ) (⟨10769,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n416_0_0v (by simp) n416_0_0t8
private theorem n416_0_0j9 : SpanFeatureComponent (atomOwner ⟨416,by decide⟩) 0 (⟨634151,209715200,by decide,by decide⟩ : ℚ) (⟨10769,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n416_0_0v (by simp) n416_0_0t9
private theorem n416_0_0j4 : SpanFeatureComponent (atomOwner ⟨416,by decide⟩) 0 (⟨634151,209715200,by decide,by decide⟩ : ℚ) (⟨10769,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue416_valid endpointValue417_valid endpointPass416_4
private theorem n416_0_0j10 : SpanFeatureComponent (atomOwner ⟨416,by decide⟩) 0 (⟨634151,209715200,by decide,by decide⟩ : ℚ) (⟨10769,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue416_valid endpointValue417_valid endpointPass416_10
theorem atomReplay416 : Numerics.SpanFeatureBounds (atomOwner ⟨416,by decide⟩) (atomSpan ⟨416,by decide⟩) (atomLeft ⟨416,by decide⟩) (atomRight ⟨416,by decide⟩) := by
  have hs : atomSpan ⟨416,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨416,by decide⟩ = (⟨634151,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨416,by decide⟩ = (⟨10769,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n416_0_0j0
  · exact n416_0_0j1
  · exact n416_0_0j2
  · exact n416_0_0j3
  · exact n416_0_0j4
  · exact n416_0_0j5
  · exact n416_0_0j6
  · exact n416_0_0j7
  · exact n416_0_0j8
  · exact n416_0_0j9
  · exact n416_0_0j10
private theorem n417_0_0j0 : SpanFeatureComponent (atomOwner ⟨417,by decide⟩) 0 (⟨10769,3538944,by decide,by decide⟩ : ℚ) (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n417_0_0v (by simp) n417_0_0t0
private theorem n417_0_0j1 : SpanFeatureComponent (atomOwner ⟨417,by decide⟩) 0 (⟨10769,3538944,by decide,by decide⟩ : ℚ) (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n417_0_0v (by simp) n417_0_0t1
private theorem n417_0_0j2 : SpanFeatureComponent (atomOwner ⟨417,by decide⟩) 0 (⟨10769,3538944,by decide,by decide⟩ : ℚ) (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n417_0_0v (by simp) n417_0_0t2
private theorem n417_0_0j3 : SpanFeatureComponent (atomOwner ⟨417,by decide⟩) 0 (⟨10769,3538944,by decide,by decide⟩ : ℚ) (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n417_0_0v (by simp) n417_0_0t3
private theorem n417_0_0j5 : SpanFeatureComponent (atomOwner ⟨417,by decide⟩) 0 (⟨10769,3538944,by decide,by decide⟩ : ℚ) (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n417_0_0v (by simp) n417_0_0t5
private theorem n417_0_0j6 : SpanFeatureComponent (atomOwner ⟨417,by decide⟩) 0 (⟨10769,3538944,by decide,by decide⟩ : ℚ) (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n417_0_0v (fun _ => activeSpan0) n417_0_0t6
private theorem n417_0_0j7 : SpanFeatureComponent (atomOwner ⟨417,by decide⟩) 0 (⟨10769,3538944,by decide,by decide⟩ : ℚ) (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n417_0_0v (by simp) n417_0_0t7
private theorem n417_0_0j8 : SpanFeatureComponent (atomOwner ⟨417,by decide⟩) 0 (⟨10769,3538944,by decide,by decide⟩ : ℚ) (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n417_0_0v (by simp) n417_0_0t8
private theorem n417_0_0j9 : SpanFeatureComponent (atomOwner ⟨417,by decide⟩) 0 (⟨10769,3538944,by decide,by decide⟩ : ℚ) (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n417_0_0v (by simp) n417_0_0t9
private theorem n417_0_0j4 : SpanFeatureComponent (atomOwner ⟨417,by decide⟩) 0 (⟨10769,3538944,by decide,by decide⟩ : ℚ) (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue417_valid endpointValue418_valid endpointPass417_4
private theorem n417_0_0j10 : SpanFeatureComponent (atomOwner ⟨417,by decide⟩) 0 (⟨10769,3538944,by decide,by decide⟩ : ℚ) (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue417_valid endpointValue418_valid endpointPass417_10
theorem atomReplay417 : Numerics.SpanFeatureBounds (atomOwner ⟨417,by decide⟩) (atomSpan ⟨417,by decide⟩) (atomLeft ⟨417,by decide⟩) (atomRight ⟨417,by decide⟩) := by
  have hs : atomSpan ⟨417,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨417,by decide⟩ = (⟨10769,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨417,by decide⟩ = (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n417_0_0j0
  · exact n417_0_0j1
  · exact n417_0_0j2
  · exact n417_0_0j3
  · exact n417_0_0j4
  · exact n417_0_0j5
  · exact n417_0_0j6
  · exact n417_0_0j7
  · exact n417_0_0j8
  · exact n417_0_0j9
  · exact n417_0_0j10
private theorem n418_0_0j0 : SpanFeatureComponent (atomOwner ⟨418,by decide⟩) 0 (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) (⟨80771,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n418_0_0v (by simp) n418_0_0t0
private theorem n418_0_0j1 : SpanFeatureComponent (atomOwner ⟨418,by decide⟩) 0 (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) (⟨80771,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n418_0_0v (by simp) n418_0_0t1
private theorem n418_0_0j2 : SpanFeatureComponent (atomOwner ⟨418,by decide⟩) 0 (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) (⟨80771,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n418_0_0v (by simp) n418_0_0t2
private theorem n418_0_0j3 : SpanFeatureComponent (atomOwner ⟨418,by decide⟩) 0 (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) (⟨80771,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n418_0_0v (by simp) n418_0_0t3
private theorem n418_0_0j5 : SpanFeatureComponent (atomOwner ⟨418,by decide⟩) 0 (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) (⟨80771,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n418_0_0v (by simp) n418_0_0t5
private theorem n418_0_0j6 : SpanFeatureComponent (atomOwner ⟨418,by decide⟩) 0 (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) (⟨80771,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n418_0_0v (fun _ => activeSpan0) n418_0_0t6
private theorem n418_0_0j7 : SpanFeatureComponent (atomOwner ⟨418,by decide⟩) 0 (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) (⟨80771,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n418_0_0v (by simp) n418_0_0t7
private theorem n418_0_0j8 : SpanFeatureComponent (atomOwner ⟨418,by decide⟩) 0 (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) (⟨80771,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n418_0_0v (by simp) n418_0_0t8
private theorem n418_0_0j9 : SpanFeatureComponent (atomOwner ⟨418,by decide⟩) 0 (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) (⟨80771,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n418_0_0v (by simp) n418_0_0t9
private theorem n418_0_0j4 : SpanFeatureComponent (atomOwner ⟨418,by decide⟩) 0 (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) (⟨80771,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue418_valid endpointValue419_valid endpointPass418_4
private theorem n418_0_0j10 : SpanFeatureComponent (atomOwner ⟨418,by decide⟩) 0 (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) (⟨80771,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue418_valid endpointValue419_valid endpointPass418_10
theorem atomReplay418 : Numerics.SpanFeatureBounds (atomOwner ⟨418,by decide⟩) (atomSpan ⟨418,by decide⟩) (atomLeft ⟨418,by decide⟩) (atomRight ⟨418,by decide⟩) := by
  have hs : atomSpan ⟨418,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨418,by decide⟩ = (⟨3467711,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨418,by decide⟩ = (⟨80771,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n418_0_0j0
  · exact n418_0_0j1
  · exact n418_0_0j2
  · exact n418_0_0j3
  · exact n418_0_0j4
  · exact n418_0_0j5
  · exact n418_0_0j6
  · exact n418_0_0j7
  · exact n418_0_0j8
  · exact n418_0_0j9
  · exact n418_0_0j10
private theorem n419_0_0j0 : SpanFeatureComponent (atomOwner ⟨419,by decide⟩) 0 (⟨80771,26214400,by decide,by decide⟩ : ℚ) (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n419_0_0v (by simp) n419_0_0t0
private theorem n419_0_0j1 : SpanFeatureComponent (atomOwner ⟨419,by decide⟩) 0 (⟨80771,26214400,by decide,by decide⟩ : ℚ) (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n419_0_0v (by simp) n419_0_0t1
private theorem n419_0_0j2 : SpanFeatureComponent (atomOwner ⟨419,by decide⟩) 0 (⟨80771,26214400,by decide,by decide⟩ : ℚ) (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n419_0_0v (by simp) n419_0_0t2
private theorem n419_0_0j3 : SpanFeatureComponent (atomOwner ⟨419,by decide⟩) 0 (⟨80771,26214400,by decide,by decide⟩ : ℚ) (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n419_0_0v (by simp) n419_0_0t3
private theorem n419_0_0j5 : SpanFeatureComponent (atomOwner ⟨419,by decide⟩) 0 (⟨80771,26214400,by decide,by decide⟩ : ℚ) (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n419_0_0v (by simp) n419_0_0t5
private theorem n419_0_0j6 : SpanFeatureComponent (atomOwner ⟨419,by decide⟩) 0 (⟨80771,26214400,by decide,by decide⟩ : ℚ) (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n419_0_0v (fun _ => activeSpan0) n419_0_0t6
private theorem n419_0_0j7 : SpanFeatureComponent (atomOwner ⟨419,by decide⟩) 0 (⟨80771,26214400,by decide,by decide⟩ : ℚ) (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n419_0_0v (by simp) n419_0_0t7
private theorem n419_0_0j8 : SpanFeatureComponent (atomOwner ⟨419,by decide⟩) 0 (⟨80771,26214400,by decide,by decide⟩ : ℚ) (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n419_0_0v (by simp) n419_0_0t8
private theorem n419_0_0j9 : SpanFeatureComponent (atomOwner ⟨419,by decide⟩) 0 (⟨80771,26214400,by decide,by decide⟩ : ℚ) (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n419_0_0v (by simp) n419_0_0t9
private theorem n419_0_0j4 : SpanFeatureComponent (atomOwner ⟨419,by decide⟩) 0 (⟨80771,26214400,by decide,by decide⟩ : ℚ) (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue419_valid endpointValue420_valid endpointPass419_4
private theorem n419_0_0j10 : SpanFeatureComponent (atomOwner ⟨419,by decide⟩) 0 (⟨80771,26214400,by decide,by decide⟩ : ℚ) (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue419_valid endpointValue420_valid endpointPass419_10
theorem atomReplay419 : Numerics.SpanFeatureBounds (atomOwner ⟨419,by decide⟩) (atomSpan ⟨419,by decide⟩) (atomLeft ⟨419,by decide⟩) (atomRight ⟨419,by decide⟩) := by
  have hs : atomSpan ⟨419,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨419,by decide⟩ = (⟨80771,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨419,by decide⟩ = (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n419_0_0j0
  · exact n419_0_0j1
  · exact n419_0_0j2
  · exact n419_0_0j3
  · exact n419_0_0j4
  · exact n419_0_0j5
  · exact n419_0_0j6
  · exact n419_0_0j7
  · exact n419_0_0j8
  · exact n419_0_0j9
  · exact n419_0_0j10
private theorem n420_0_0j0 : SpanFeatureComponent (atomOwner ⟨420,by decide⟩) 0 (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) (⟨539,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n420_0_0v (by simp) n420_0_0t0
private theorem n420_0_0j1 : SpanFeatureComponent (atomOwner ⟨420,by decide⟩) 0 (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) (⟨539,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n420_0_0v (by simp) n420_0_0t1
private theorem n420_0_0j2 : SpanFeatureComponent (atomOwner ⟨420,by decide⟩) 0 (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) (⟨539,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n420_0_0v (by simp) n420_0_0t2
private theorem n420_0_0j3 : SpanFeatureComponent (atomOwner ⟨420,by decide⟩) 0 (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) (⟨539,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n420_0_0v (by simp) n420_0_0t3
private theorem n420_0_0j5 : SpanFeatureComponent (atomOwner ⟨420,by decide⟩) 0 (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) (⟨539,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n420_0_0v (by simp) n420_0_0t5
private theorem n420_0_0j6 : SpanFeatureComponent (atomOwner ⟨420,by decide⟩) 0 (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) (⟨539,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n420_0_0v (fun _ => activeSpan0) n420_0_0t6
private theorem n420_0_0j7 : SpanFeatureComponent (atomOwner ⟨420,by decide⟩) 0 (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) (⟨539,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n420_0_0v (by simp) n420_0_0t7
private theorem n420_0_0j8 : SpanFeatureComponent (atomOwner ⟨420,by decide⟩) 0 (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) (⟨539,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n420_0_0v (by simp) n420_0_0t8
private theorem n420_0_0j9 : SpanFeatureComponent (atomOwner ⟨420,by decide⟩) 0 (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) (⟨539,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n420_0_0v (by simp) n420_0_0t9
private theorem n420_0_0j4 : SpanFeatureComponent (atomOwner ⟨420,by decide⟩) 0 (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) (⟨539,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue420_valid endpointValue421_valid endpointPass420_4
private theorem n420_0_0j10 : SpanFeatureComponent (atomOwner ⟨420,by decide⟩) 0 (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) (⟨539,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue420_valid endpointValue421_valid endpointPass420_10
theorem atomReplay420 : Numerics.SpanFeatureBounds (atomOwner ⟨420,by decide⟩) (atomSpan ⟨420,by decide⟩) (atomLeft ⟨420,by decide⟩) (atomRight ⟨420,by decide⟩) := by
  have hs : atomSpan ⟨420,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨420,by decide⟩ = (⟨17554337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨420,by decide⟩ = (⟨539,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n420_0_0j0
  · exact n420_0_0j1
  · exact n420_0_0j2
  · exact n420_0_0j3
  · exact n420_0_0j4
  · exact n420_0_0j5
  · exact n420_0_0j6
  · exact n420_0_0j7
  · exact n420_0_0j8
  · exact n420_0_0j9
  · exact n420_0_0j10
private theorem n421_0_0j0 : SpanFeatureComponent (atomOwner ⟨421,by decide⟩) 0 (⟨539,172800,by decide,by decide⟩ : ℚ) (⟨26325,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n421_0_0v (by simp) n421_0_0t0
private theorem n421_0_0j1 : SpanFeatureComponent (atomOwner ⟨421,by decide⟩) 0 (⟨539,172800,by decide,by decide⟩ : ℚ) (⟨26325,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n421_0_0v (by simp) n421_0_0t1
private theorem n421_0_0j2 : SpanFeatureComponent (atomOwner ⟨421,by decide⟩) 0 (⟨539,172800,by decide,by decide⟩ : ℚ) (⟨26325,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n421_0_0v (by simp) n421_0_0t2
private theorem n421_0_0j3 : SpanFeatureComponent (atomOwner ⟨421,by decide⟩) 0 (⟨539,172800,by decide,by decide⟩ : ℚ) (⟨26325,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n421_0_0v (by simp) n421_0_0t3
private theorem n421_0_0j5 : SpanFeatureComponent (atomOwner ⟨421,by decide⟩) 0 (⟨539,172800,by decide,by decide⟩ : ℚ) (⟨26325,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n421_0_0v (by simp) n421_0_0t5
private theorem n421_0_0j6 : SpanFeatureComponent (atomOwner ⟨421,by decide⟩) 0 (⟨539,172800,by decide,by decide⟩ : ℚ) (⟨26325,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n421_0_0v (fun _ => activeSpan0) n421_0_0t6
private theorem n421_0_0j7 : SpanFeatureComponent (atomOwner ⟨421,by decide⟩) 0 (⟨539,172800,by decide,by decide⟩ : ℚ) (⟨26325,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n421_0_0v (by simp) n421_0_0t7
private theorem n421_0_0j8 : SpanFeatureComponent (atomOwner ⟨421,by decide⟩) 0 (⟨539,172800,by decide,by decide⟩ : ℚ) (⟨26325,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n421_0_0v (by simp) n421_0_0t8
private theorem n421_0_0j9 : SpanFeatureComponent (atomOwner ⟨421,by decide⟩) 0 (⟨539,172800,by decide,by decide⟩ : ℚ) (⟨26325,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n421_0_0v (by simp) n421_0_0t9
private theorem n421_0_0j4 : SpanFeatureComponent (atomOwner ⟨421,by decide⟩) 0 (⟨539,172800,by decide,by decide⟩ : ℚ) (⟨26325,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue421_valid endpointValue422_valid endpointPass421_4
private theorem n421_0_0j10 : SpanFeatureComponent (atomOwner ⟨421,by decide⟩) 0 (⟨539,172800,by decide,by decide⟩ : ℚ) (⟨26325,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue421_valid endpointValue422_valid endpointPass421_10
theorem atomReplay421 : Numerics.SpanFeatureBounds (atomOwner ⟨421,by decide⟩) (atomSpan ⟨421,by decide⟩) (atomLeft ⟨421,by decide⟩) (atomRight ⟨421,by decide⟩) := by
  have hs : atomSpan ⟨421,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨421,by decide⟩ = (⟨539,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨421,by decide⟩ = (⟨26325,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n421_0_0j0
  · exact n421_0_0j1
  · exact n421_0_0j2
  · exact n421_0_0j3
  · exact n421_0_0j4
  · exact n421_0_0j5
  · exact n421_0_0j6
  · exact n421_0_0j7
  · exact n421_0_0j8
  · exact n421_0_0j9
  · exact n421_0_0j10
private theorem n422_0_0j0 : SpanFeatureComponent (atomOwner ⟨422,by decide⟩) 0 (⟨26325,8388608,by decide,by decide⟩ : ℚ) (⟨89383,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n422_0_0v (by simp) n422_0_0t0
private theorem n422_0_0j1 : SpanFeatureComponent (atomOwner ⟨422,by decide⟩) 0 (⟨26325,8388608,by decide,by decide⟩ : ℚ) (⟨89383,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n422_0_0v (by simp) n422_0_0t1
private theorem n422_0_0j2 : SpanFeatureComponent (atomOwner ⟨422,by decide⟩) 0 (⟨26325,8388608,by decide,by decide⟩ : ℚ) (⟨89383,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n422_0_0v (by simp) n422_0_0t2
private theorem n422_0_0j3 : SpanFeatureComponent (atomOwner ⟨422,by decide⟩) 0 (⟨26325,8388608,by decide,by decide⟩ : ℚ) (⟨89383,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n422_0_0v (by simp) n422_0_0t3
private theorem n422_0_0j5 : SpanFeatureComponent (atomOwner ⟨422,by decide⟩) 0 (⟨26325,8388608,by decide,by decide⟩ : ℚ) (⟨89383,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n422_0_0v (by simp) n422_0_0t5
private theorem n422_0_0j6 : SpanFeatureComponent (atomOwner ⟨422,by decide⟩) 0 (⟨26325,8388608,by decide,by decide⟩ : ℚ) (⟨89383,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n422_0_0v (fun _ => activeSpan0) n422_0_0t6
private theorem n422_0_0j7 : SpanFeatureComponent (atomOwner ⟨422,by decide⟩) 0 (⟨26325,8388608,by decide,by decide⟩ : ℚ) (⟨89383,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n422_0_0v (by simp) n422_0_0t7
private theorem n422_0_0j8 : SpanFeatureComponent (atomOwner ⟨422,by decide⟩) 0 (⟨26325,8388608,by decide,by decide⟩ : ℚ) (⟨89383,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n422_0_0v (by simp) n422_0_0t8
private theorem n422_0_0j9 : SpanFeatureComponent (atomOwner ⟨422,by decide⟩) 0 (⟨26325,8388608,by decide,by decide⟩ : ℚ) (⟨89383,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n422_0_0v (by simp) n422_0_0t9
private theorem n422_0_0j4 : SpanFeatureComponent (atomOwner ⟨422,by decide⟩) 0 (⟨26325,8388608,by decide,by decide⟩ : ℚ) (⟨89383,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue422_valid endpointValue423_valid endpointPass422_4
private theorem n422_0_0j10 : SpanFeatureComponent (atomOwner ⟨422,by decide⟩) 0 (⟨26325,8388608,by decide,by decide⟩ : ℚ) (⟨89383,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue422_valid endpointValue423_valid endpointPass422_10
theorem atomReplay422 : Numerics.SpanFeatureBounds (atomOwner ⟨422,by decide⟩) (atomSpan ⟨422,by decide⟩) (atomLeft ⟨422,by decide⟩) (atomRight ⟨422,by decide⟩) := by
  have hs : atomSpan ⟨422,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨422,by decide⟩ = (⟨26325,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨422,by decide⟩ = (⟨89383,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n422_0_0j0
  · exact n422_0_0j1
  · exact n422_0_0j2
  · exact n422_0_0j3
  · exact n422_0_0j4
  · exact n422_0_0j5
  · exact n422_0_0j6
  · exact n422_0_0j7
  · exact n422_0_0j8
  · exact n422_0_0j9
  · exact n422_0_0j10
private theorem n423_0_0j0 : SpanFeatureComponent (atomOwner ⟨423,by decide⟩) 0 (⟨89383,28311552,by decide,by decide⟩ : ℚ) (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n423_0_0v (by simp) n423_0_0t0
private theorem n423_0_0j1 : SpanFeatureComponent (atomOwner ⟨423,by decide⟩) 0 (⟨89383,28311552,by decide,by decide⟩ : ℚ) (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n423_0_0v (by simp) n423_0_0t1
private theorem n423_0_0j2 : SpanFeatureComponent (atomOwner ⟨423,by decide⟩) 0 (⟨89383,28311552,by decide,by decide⟩ : ℚ) (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n423_0_0v (by simp) n423_0_0t2
private theorem n423_0_0j3 : SpanFeatureComponent (atomOwner ⟨423,by decide⟩) 0 (⟨89383,28311552,by decide,by decide⟩ : ℚ) (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n423_0_0v (by simp) n423_0_0t3
private theorem n423_0_0j5 : SpanFeatureComponent (atomOwner ⟨423,by decide⟩) 0 (⟨89383,28311552,by decide,by decide⟩ : ℚ) (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n423_0_0v (by simp) n423_0_0t5
private theorem n423_0_0j6 : SpanFeatureComponent (atomOwner ⟨423,by decide⟩) 0 (⟨89383,28311552,by decide,by decide⟩ : ℚ) (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n423_0_0v (fun _ => activeSpan0) n423_0_0t6
private theorem n423_0_0j7 : SpanFeatureComponent (atomOwner ⟨423,by decide⟩) 0 (⟨89383,28311552,by decide,by decide⟩ : ℚ) (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n423_0_0v (by simp) n423_0_0t7
private theorem n423_0_0j8 : SpanFeatureComponent (atomOwner ⟨423,by decide⟩) 0 (⟨89383,28311552,by decide,by decide⟩ : ℚ) (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n423_0_0v (by simp) n423_0_0t8
private theorem n423_0_0j9 : SpanFeatureComponent (atomOwner ⟨423,by decide⟩) 0 (⟨89383,28311552,by decide,by decide⟩ : ℚ) (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n423_0_0v (by simp) n423_0_0t9
private theorem n423_0_0j4 : SpanFeatureComponent (atomOwner ⟨423,by decide⟩) 0 (⟨89383,28311552,by decide,by decide⟩ : ℚ) (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue423_valid endpointValue424_valid endpointPass423_4
private theorem n423_0_0j10 : SpanFeatureComponent (atomOwner ⟨423,by decide⟩) 0 (⟨89383,28311552,by decide,by decide⟩ : ℚ) (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue423_valid endpointValue424_valid endpointPass423_10
theorem atomReplay423 : Numerics.SpanFeatureBounds (atomOwner ⟨423,by decide⟩) (atomSpan ⟨423,by decide⟩) (atomLeft ⟨423,by decide⟩) (atomRight ⟨423,by decide⟩) := by
  have hs : atomSpan ⟨423,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨423,by decide⟩ = (⟨89383,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨423,by decide⟩ = (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n423_0_0j0
  · exact n423_0_0j1
  · exact n423_0_0j2
  · exact n423_0_0j3
  · exact n423_0_0j4
  · exact n423_0_0j5
  · exact n423_0_0j6
  · exact n423_0_0j7
  · exact n423_0_0j8
  · exact n423_0_0j9
  · exact n423_0_0j10
private theorem n424_0_0j0 : SpanFeatureComponent (atomOwner ⟨424,by decide⟩) 0 (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) (⟨10469,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n424_0_0v (by simp) n424_0_0t0
private theorem n424_0_0j1 : SpanFeatureComponent (atomOwner ⟨424,by decide⟩) 0 (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) (⟨10469,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n424_0_0v (by simp) n424_0_0t1
private theorem n424_0_0j2 : SpanFeatureComponent (atomOwner ⟨424,by decide⟩) 0 (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) (⟨10469,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n424_0_0v (by simp) n424_0_0t2
private theorem n424_0_0j3 : SpanFeatureComponent (atomOwner ⟨424,by decide⟩) 0 (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) (⟨10469,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n424_0_0v (by simp) n424_0_0t3
private theorem n424_0_0j5 : SpanFeatureComponent (atomOwner ⟨424,by decide⟩) 0 (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) (⟨10469,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n424_0_0v (by simp) n424_0_0t5
private theorem n424_0_0j6 : SpanFeatureComponent (atomOwner ⟨424,by decide⟩) 0 (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) (⟨10469,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n424_0_0v (fun _ => activeSpan0) n424_0_0t6
private theorem n424_0_0j7 : SpanFeatureComponent (atomOwner ⟨424,by decide⟩) 0 (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) (⟨10469,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n424_0_0v (by simp) n424_0_0t7
private theorem n424_0_0j8 : SpanFeatureComponent (atomOwner ⟨424,by decide⟩) 0 (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) (⟨10469,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n424_0_0v (by simp) n424_0_0t8
private theorem n424_0_0j9 : SpanFeatureComponent (atomOwner ⟨424,by decide⟩) 0 (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) (⟨10469,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n424_0_0v (by simp) n424_0_0t9
private theorem n424_0_0j4 : SpanFeatureComponent (atomOwner ⟨424,by decide⟩) 0 (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) (⟨10469,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue424_valid endpointValue425_valid endpointPass424_4
private theorem n424_0_0j10 : SpanFeatureComponent (atomOwner ⟨424,by decide⟩) 0 (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) (⟨10469,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue424_valid endpointValue425_valid endpointPass424_10
theorem atomReplay424 : Numerics.SpanFeatureBounds (atomOwner ⟨424,by decide⟩) (atomSpan ⟨424,by decide⟩) (atomLeft ⟨424,by decide⟩) (atomRight ⟨424,by decide⟩) := by
  have hs : atomSpan ⟨424,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨424,by decide⟩ = (⟨17983621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨424,by decide⟩ = (⟨10469,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n424_0_0j0
  · exact n424_0_0j1
  · exact n424_0_0j2
  · exact n424_0_0j3
  · exact n424_0_0j4
  · exact n424_0_0j5
  · exact n424_0_0j6
  · exact n424_0_0j7
  · exact n424_0_0j8
  · exact n424_0_0j9
  · exact n424_0_0j10
private theorem n425_0_0j0 : SpanFeatureComponent (atomOwner ⟨425,by decide⟩) 0 (⟨10469,3276800,by decide,by decide⟩ : ℚ) (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n425_0_0v (by simp) n425_0_0t0
private theorem n425_0_0j1 : SpanFeatureComponent (atomOwner ⟨425,by decide⟩) 0 (⟨10469,3276800,by decide,by decide⟩ : ℚ) (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n425_0_0v (by simp) n425_0_0t1
private theorem n425_0_0j2 : SpanFeatureComponent (atomOwner ⟨425,by decide⟩) 0 (⟨10469,3276800,by decide,by decide⟩ : ℚ) (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n425_0_0v (by simp) n425_0_0t2
private theorem n425_0_0j3 : SpanFeatureComponent (atomOwner ⟨425,by decide⟩) 0 (⟨10469,3276800,by decide,by decide⟩ : ℚ) (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n425_0_0v (by simp) n425_0_0t3
private theorem n425_0_0j5 : SpanFeatureComponent (atomOwner ⟨425,by decide⟩) 0 (⟨10469,3276800,by decide,by decide⟩ : ℚ) (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n425_0_0v (by simp) n425_0_0t5
private theorem n425_0_0j6 : SpanFeatureComponent (atomOwner ⟨425,by decide⟩) 0 (⟨10469,3276800,by decide,by decide⟩ : ℚ) (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n425_0_0v (fun _ => activeSpan0) n425_0_0t6
private theorem n425_0_0j7 : SpanFeatureComponent (atomOwner ⟨425,by decide⟩) 0 (⟨10469,3276800,by decide,by decide⟩ : ℚ) (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n425_0_0v (by simp) n425_0_0t7
private theorem n425_0_0j8 : SpanFeatureComponent (atomOwner ⟨425,by decide⟩) 0 (⟨10469,3276800,by decide,by decide⟩ : ℚ) (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n425_0_0v (by simp) n425_0_0t8
private theorem n425_0_0j9 : SpanFeatureComponent (atomOwner ⟨425,by decide⟩) 0 (⟨10469,3276800,by decide,by decide⟩ : ℚ) (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n425_0_0v (by simp) n425_0_0t9
private theorem n425_0_0j4 : SpanFeatureComponent (atomOwner ⟨425,by decide⟩) 0 (⟨10469,3276800,by decide,by decide⟩ : ℚ) (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue425_valid endpointValue426_valid endpointPass425_4
private theorem n425_0_0j10 : SpanFeatureComponent (atomOwner ⟨425,by decide⟩) 0 (⟨10469,3276800,by decide,by decide⟩ : ℚ) (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue425_valid endpointValue426_valid endpointPass425_10
theorem atomReplay425 : Numerics.SpanFeatureBounds (atomOwner ⟨425,by decide⟩) (atomSpan ⟨425,by decide⟩) (atomLeft ⟨425,by decide⟩) (atomRight ⟨425,by decide⟩) := by
  have hs : atomSpan ⟨425,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨425,by decide⟩ = (⟨10469,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨425,by decide⟩ = (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n425_0_0j0
  · exact n425_0_0j1
  · exact n425_0_0j2
  · exact n425_0_0j3
  · exact n425_0_0j4
  · exact n425_0_0j5
  · exact n425_0_0j6
  · exact n425_0_0j7
  · exact n425_0_0j8
  · exact n425_0_0j9
  · exact n425_0_0j10
private theorem n426_0_0j0 : SpanFeatureComponent (atomOwner ⟨426,by decide⟩) 0 (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) (⟨91517,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n426_0_0v (by simp) n426_0_0t0
private theorem n426_0_0j1 : SpanFeatureComponent (atomOwner ⟨426,by decide⟩) 0 (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) (⟨91517,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n426_0_0v (by simp) n426_0_0t1
private theorem n426_0_0j2 : SpanFeatureComponent (atomOwner ⟨426,by decide⟩) 0 (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) (⟨91517,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n426_0_0v (by simp) n426_0_0t2
private theorem n426_0_0j3 : SpanFeatureComponent (atomOwner ⟨426,by decide⟩) 0 (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) (⟨91517,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n426_0_0v (by simp) n426_0_0t3
private theorem n426_0_0j5 : SpanFeatureComponent (atomOwner ⟨426,by decide⟩) 0 (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) (⟨91517,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n426_0_0v (by simp) n426_0_0t5
private theorem n426_0_0j6 : SpanFeatureComponent (atomOwner ⟨426,by decide⟩) 0 (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) (⟨91517,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n426_0_0v (fun _ => activeSpan0) n426_0_0t6
private theorem n426_0_0j7 : SpanFeatureComponent (atomOwner ⟨426,by decide⟩) 0 (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) (⟨91517,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n426_0_0v (by simp) n426_0_0t7
private theorem n426_0_0j8 : SpanFeatureComponent (atomOwner ⟨426,by decide⟩) 0 (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) (⟨91517,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n426_0_0v (by simp) n426_0_0t8
private theorem n426_0_0j9 : SpanFeatureComponent (atomOwner ⟨426,by decide⟩) 0 (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) (⟨91517,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n426_0_0v (by simp) n426_0_0t9
private theorem n426_0_0j4 : SpanFeatureComponent (atomOwner ⟨426,by decide⟩) 0 (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) (⟨91517,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue426_valid endpointValue427_valid endpointPass426_4
private theorem n426_0_0j10 : SpanFeatureComponent (atomOwner ⟨426,by decide⟩) 0 (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) (⟨91517,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue426_valid endpointValue427_valid endpointPass426_10
theorem atomReplay426 : Numerics.SpanFeatureBounds (atomOwner ⟨426,by decide⟩) (atomSpan ⟨426,by decide⟩) (atomLeft ⟨426,by decide⟩) (atomRight ⟨426,by decide⟩) := by
  have hs : atomSpan ⟨426,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨426,by decide⟩ = (⟨18197027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨426,by decide⟩ = (⟨91517,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n426_0_0j0
  · exact n426_0_0j1
  · exact n426_0_0j2
  · exact n426_0_0j3
  · exact n426_0_0j4
  · exact n426_0_0j5
  · exact n426_0_0j6
  · exact n426_0_0j7
  · exact n426_0_0j8
  · exact n426_0_0j9
  · exact n426_0_0j10
private theorem n427_0_0j0 : SpanFeatureComponent (atomOwner ⟨427,by decide⟩) 0 (⟨91517,28311552,by decide,by decide⟩ : ℚ) (⟨136367,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n427_0_0v (by simp) n427_0_0t0
private theorem n427_0_0j1 : SpanFeatureComponent (atomOwner ⟨427,by decide⟩) 0 (⟨91517,28311552,by decide,by decide⟩ : ℚ) (⟨136367,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n427_0_0v (by simp) n427_0_0t1
private theorem n427_0_0j2 : SpanFeatureComponent (atomOwner ⟨427,by decide⟩) 0 (⟨91517,28311552,by decide,by decide⟩ : ℚ) (⟨136367,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n427_0_0v (by simp) n427_0_0t2
private theorem n427_0_0j3 : SpanFeatureComponent (atomOwner ⟨427,by decide⟩) 0 (⟨91517,28311552,by decide,by decide⟩ : ℚ) (⟨136367,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n427_0_0v (by simp) n427_0_0t3
private theorem n427_0_0j5 : SpanFeatureComponent (atomOwner ⟨427,by decide⟩) 0 (⟨91517,28311552,by decide,by decide⟩ : ℚ) (⟨136367,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n427_0_0v (by simp) n427_0_0t5
private theorem n427_0_0j6 : SpanFeatureComponent (atomOwner ⟨427,by decide⟩) 0 (⟨91517,28311552,by decide,by decide⟩ : ℚ) (⟨136367,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n427_0_0v (fun _ => activeSpan0) n427_0_0t6
private theorem n427_0_0j7 : SpanFeatureComponent (atomOwner ⟨427,by decide⟩) 0 (⟨91517,28311552,by decide,by decide⟩ : ℚ) (⟨136367,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n427_0_0v (by simp) n427_0_0t7
private theorem n427_0_0j8 : SpanFeatureComponent (atomOwner ⟨427,by decide⟩) 0 (⟨91517,28311552,by decide,by decide⟩ : ℚ) (⟨136367,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n427_0_0v (by simp) n427_0_0t8
private theorem n427_0_0j9 : SpanFeatureComponent (atomOwner ⟨427,by decide⟩) 0 (⟨91517,28311552,by decide,by decide⟩ : ℚ) (⟨136367,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n427_0_0v (by simp) n427_0_0t9
private theorem n427_0_0j4 : SpanFeatureComponent (atomOwner ⟨427,by decide⟩) 0 (⟨91517,28311552,by decide,by decide⟩ : ℚ) (⟨136367,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue427_valid endpointValue428_valid endpointPass427_4
private theorem n427_0_0j10 : SpanFeatureComponent (atomOwner ⟨427,by decide⟩) 0 (⟨91517,28311552,by decide,by decide⟩ : ℚ) (⟨136367,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue427_valid endpointValue428_valid endpointPass427_10
theorem atomReplay427 : Numerics.SpanFeatureBounds (atomOwner ⟨427,by decide⟩) (atomSpan ⟨427,by decide⟩) (atomLeft ⟨427,by decide⟩) (atomRight ⟨427,by decide⟩) := by
  have hs : atomSpan ⟨427,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨427,by decide⟩ = (⟨91517,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨427,by decide⟩ = (⟨136367,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n427_0_0j0
  · exact n427_0_0j1
  · exact n427_0_0j2
  · exact n427_0_0j3
  · exact n427_0_0j4
  · exact n427_0_0j5
  · exact n427_0_0j6
  · exact n427_0_0j7
  · exact n427_0_0j8
  · exact n427_0_0j9
  · exact n427_0_0j10
private theorem n428_0_0j0 : SpanFeatureComponent (atomOwner ⟨428,by decide⟩) 0 (⟨136367,41943040,by decide,by decide⟩ : ℚ) (⟨36163,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n428_0_0v (by simp) n428_0_0t0
private theorem n428_0_0j1 : SpanFeatureComponent (atomOwner ⟨428,by decide⟩) 0 (⟨136367,41943040,by decide,by decide⟩ : ℚ) (⟨36163,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n428_0_0v (by simp) n428_0_0t1
private theorem n428_0_0j2 : SpanFeatureComponent (atomOwner ⟨428,by decide⟩) 0 (⟨136367,41943040,by decide,by decide⟩ : ℚ) (⟨36163,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n428_0_0v (by simp) n428_0_0t2
private theorem n428_0_0j3 : SpanFeatureComponent (atomOwner ⟨428,by decide⟩) 0 (⟨136367,41943040,by decide,by decide⟩ : ℚ) (⟨36163,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n428_0_0v (by simp) n428_0_0t3
private theorem n428_0_0j5 : SpanFeatureComponent (atomOwner ⟨428,by decide⟩) 0 (⟨136367,41943040,by decide,by decide⟩ : ℚ) (⟨36163,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n428_0_0v (by simp) n428_0_0t5
private theorem n428_0_0j6 : SpanFeatureComponent (atomOwner ⟨428,by decide⟩) 0 (⟨136367,41943040,by decide,by decide⟩ : ℚ) (⟨36163,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n428_0_0v (fun _ => activeSpan0) n428_0_0t6
private theorem n428_0_0j7 : SpanFeatureComponent (atomOwner ⟨428,by decide⟩) 0 (⟨136367,41943040,by decide,by decide⟩ : ℚ) (⟨36163,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n428_0_0v (by simp) n428_0_0t7
private theorem n428_0_0j8 : SpanFeatureComponent (atomOwner ⟨428,by decide⟩) 0 (⟨136367,41943040,by decide,by decide⟩ : ℚ) (⟨36163,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n428_0_0v (by simp) n428_0_0t8
private theorem n428_0_0j9 : SpanFeatureComponent (atomOwner ⟨428,by decide⟩) 0 (⟨136367,41943040,by decide,by decide⟩ : ℚ) (⟨36163,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n428_0_0v (by simp) n428_0_0t9
private theorem n428_0_0j4 : SpanFeatureComponent (atomOwner ⟨428,by decide⟩) 0 (⟨136367,41943040,by decide,by decide⟩ : ℚ) (⟨36163,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue428_valid endpointValue429_valid endpointPass428_4
private theorem n428_0_0j10 : SpanFeatureComponent (atomOwner ⟨428,by decide⟩) 0 (⟨136367,41943040,by decide,by decide⟩ : ℚ) (⟨36163,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue428_valid endpointValue429_valid endpointPass428_10
theorem atomReplay428 : Numerics.SpanFeatureBounds (atomOwner ⟨428,by decide⟩) (atomSpan ⟨428,by decide⟩) (atomLeft ⟨428,by decide⟩) (atomRight ⟨428,by decide⟩) := by
  have hs : atomSpan ⟨428,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨428,by decide⟩ = (⟨136367,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨428,by decide⟩ = (⟨36163,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n428_0_0j0
  · exact n428_0_0j1
  · exact n428_0_0j2
  · exact n428_0_0j3
  · exact n428_0_0j4
  · exact n428_0_0j5
  · exact n428_0_0j6
  · exact n428_0_0j7
  · exact n428_0_0j8
  · exact n428_0_0j9
  · exact n428_0_0j10
private theorem n429_0_0j0 : SpanFeatureComponent (atomOwner ⟨429,by decide⟩) 0 (⟨36163,11059200,by decide,by decide⟩ : ℚ) (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n429_0_0v (by simp) n429_0_0t0
private theorem n429_0_0j1 : SpanFeatureComponent (atomOwner ⟨429,by decide⟩) 0 (⟨36163,11059200,by decide,by decide⟩ : ℚ) (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n429_0_0v (by simp) n429_0_0t1
private theorem n429_0_0j2 : SpanFeatureComponent (atomOwner ⟨429,by decide⟩) 0 (⟨36163,11059200,by decide,by decide⟩ : ℚ) (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n429_0_0v (by simp) n429_0_0t2
private theorem n429_0_0j3 : SpanFeatureComponent (atomOwner ⟨429,by decide⟩) 0 (⟨36163,11059200,by decide,by decide⟩ : ℚ) (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n429_0_0v (by simp) n429_0_0t3
private theorem n429_0_0j5 : SpanFeatureComponent (atomOwner ⟨429,by decide⟩) 0 (⟨36163,11059200,by decide,by decide⟩ : ℚ) (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n429_0_0v (by simp) n429_0_0t5
private theorem n429_0_0j6 : SpanFeatureComponent (atomOwner ⟨429,by decide⟩) 0 (⟨36163,11059200,by decide,by decide⟩ : ℚ) (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n429_0_0v (fun _ => activeSpan0) n429_0_0t6
private theorem n429_0_0j7 : SpanFeatureComponent (atomOwner ⟨429,by decide⟩) 0 (⟨36163,11059200,by decide,by decide⟩ : ℚ) (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n429_0_0v (by simp) n429_0_0t7
private theorem n429_0_0j8 : SpanFeatureComponent (atomOwner ⟨429,by decide⟩) 0 (⟨36163,11059200,by decide,by decide⟩ : ℚ) (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n429_0_0v (by simp) n429_0_0t8
private theorem n429_0_0j9 : SpanFeatureComponent (atomOwner ⟨429,by decide⟩) 0 (⟨36163,11059200,by decide,by decide⟩ : ℚ) (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n429_0_0v (by simp) n429_0_0t9
private theorem n429_0_0j4 : SpanFeatureComponent (atomOwner ⟨429,by decide⟩) 0 (⟨36163,11059200,by decide,by decide⟩ : ℚ) (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue429_valid endpointValue430_valid endpointPass429_4
private theorem n429_0_0j10 : SpanFeatureComponent (atomOwner ⟨429,by decide⟩) 0 (⟨36163,11059200,by decide,by decide⟩ : ℚ) (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue429_valid endpointValue430_valid endpointPass429_10
theorem atomReplay429 : Numerics.SpanFeatureBounds (atomOwner ⟨429,by decide⟩) (atomSpan ⟨429,by decide⟩) (atomLeft ⟨429,by decide⟩) (atomRight ⟨429,by decide⟩) := by
  have hs : atomSpan ⟨429,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨429,by decide⟩ = (⟨36163,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨429,by decide⟩ = (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n429_0_0j0
  · exact n429_0_0j1
  · exact n429_0_0j2
  · exact n429_0_0j3
  · exact n429_0_0j4
  · exact n429_0_0j5
  · exact n429_0_0j6
  · exact n429_0_0j7
  · exact n429_0_0j8
  · exact n429_0_0j9
  · exact n429_0_0j10
private theorem n430_0_0j0 : SpanFeatureComponent (atomOwner ⟨430,by decide⟩) 0 (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) (⟨86697,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n430_0_0v (by simp) n430_0_0t0
private theorem n430_0_0j1 : SpanFeatureComponent (atomOwner ⟨430,by decide⟩) 0 (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) (⟨86697,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n430_0_0v (by simp) n430_0_0t1
private theorem n430_0_0j2 : SpanFeatureComponent (atomOwner ⟨430,by decide⟩) 0 (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) (⟨86697,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n430_0_0v (by simp) n430_0_0t2
private theorem n430_0_0j3 : SpanFeatureComponent (atomOwner ⟨430,by decide⟩) 0 (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) (⟨86697,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n430_0_0v (by simp) n430_0_0t3
private theorem n430_0_0j5 : SpanFeatureComponent (atomOwner ⟨430,by decide⟩) 0 (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) (⟨86697,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n430_0_0v (by simp) n430_0_0t5
private theorem n430_0_0j6 : SpanFeatureComponent (atomOwner ⟨430,by decide⟩) 0 (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) (⟨86697,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n430_0_0v (fun _ => activeSpan0) n430_0_0t6
private theorem n430_0_0j7 : SpanFeatureComponent (atomOwner ⟨430,by decide⟩) 0 (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) (⟨86697,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n430_0_0v (by simp) n430_0_0t7
private theorem n430_0_0j8 : SpanFeatureComponent (atomOwner ⟨430,by decide⟩) 0 (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) (⟨86697,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n430_0_0v (by simp) n430_0_0t8
private theorem n430_0_0j9 : SpanFeatureComponent (atomOwner ⟨430,by decide⟩) 0 (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) (⟨86697,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n430_0_0v (by simp) n430_0_0t9
private theorem n430_0_0j4 : SpanFeatureComponent (atomOwner ⟨430,by decide⟩) 0 (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) (⟨86697,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue430_valid endpointValue431_valid endpointPass430_4
private theorem n430_0_0j10 : SpanFeatureComponent (atomOwner ⟨430,by decide⟩) 0 (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) (⟨86697,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue430_valid endpointValue431_valid endpointPass430_10
theorem atomReplay430 : Numerics.SpanFeatureBounds (atomOwner ⟨430,by decide⟩) (atomSpan ⟨430,by decide⟩) (atomLeft ⟨430,by decide⟩) (atomRight ⟨430,by decide⟩) := by
  have hs : atomSpan ⟨430,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨430,by decide⟩ = (⟨18621127,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨430,by decide⟩ = (⟨86697,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n430_0_0j0
  · exact n430_0_0j1
  · exact n430_0_0j2
  · exact n430_0_0j3
  · exact n430_0_0j4
  · exact n430_0_0j5
  · exact n430_0_0j6
  · exact n430_0_0j7
  · exact n430_0_0j8
  · exact n430_0_0j9
  · exact n430_0_0j10
private theorem n431_0_0j0 : SpanFeatureComponent (atomOwner ⟨431,by decide⟩) 0 (⟨86697,26214400,by decide,by decide⟩ : ℚ) (⟨753269,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n431_0_0v (by simp) n431_0_0t0
private theorem n431_0_0j1 : SpanFeatureComponent (atomOwner ⟨431,by decide⟩) 0 (⟨86697,26214400,by decide,by decide⟩ : ℚ) (⟨753269,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n431_0_0v (by simp) n431_0_0t1
private theorem n431_0_0j2 : SpanFeatureComponent (atomOwner ⟨431,by decide⟩) 0 (⟨86697,26214400,by decide,by decide⟩ : ℚ) (⟨753269,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n431_0_0v (by simp) n431_0_0t2
private theorem n431_0_0j3 : SpanFeatureComponent (atomOwner ⟨431,by decide⟩) 0 (⟨86697,26214400,by decide,by decide⟩ : ℚ) (⟨753269,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n431_0_0v (by simp) n431_0_0t3
private theorem n431_0_0j5 : SpanFeatureComponent (atomOwner ⟨431,by decide⟩) 0 (⟨86697,26214400,by decide,by decide⟩ : ℚ) (⟨753269,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n431_0_0v (by simp) n431_0_0t5
private theorem n431_0_0j6 : SpanFeatureComponent (atomOwner ⟨431,by decide⟩) 0 (⟨86697,26214400,by decide,by decide⟩ : ℚ) (⟨753269,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n431_0_0v (fun _ => activeSpan0) n431_0_0t6
private theorem n431_0_0j7 : SpanFeatureComponent (atomOwner ⟨431,by decide⟩) 0 (⟨86697,26214400,by decide,by decide⟩ : ℚ) (⟨753269,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n431_0_0v (by simp) n431_0_0t7
private theorem n431_0_0j8 : SpanFeatureComponent (atomOwner ⟨431,by decide⟩) 0 (⟨86697,26214400,by decide,by decide⟩ : ℚ) (⟨753269,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n431_0_0v (by simp) n431_0_0t8
private theorem n431_0_0j9 : SpanFeatureComponent (atomOwner ⟨431,by decide⟩) 0 (⟨86697,26214400,by decide,by decide⟩ : ℚ) (⟨753269,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n431_0_0v (by simp) n431_0_0t9
private theorem n431_0_0j4 : SpanFeatureComponent (atomOwner ⟨431,by decide⟩) 0 (⟨86697,26214400,by decide,by decide⟩ : ℚ) (⟨753269,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue431_valid endpointValue432_valid endpointPass431_4
private theorem n431_0_0j10 : SpanFeatureComponent (atomOwner ⟨431,by decide⟩) 0 (⟨86697,26214400,by decide,by decide⟩ : ℚ) (⟨753269,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue431_valid endpointValue432_valid endpointPass431_10
theorem atomReplay431 : Numerics.SpanFeatureBounds (atomOwner ⟨431,by decide⟩) (atomSpan ⟨431,by decide⟩) (atomLeft ⟨431,by decide⟩) (atomRight ⟨431,by decide⟩) := by
  have hs : atomSpan ⟨431,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨431,by decide⟩ = (⟨86697,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨431,by decide⟩ = (⟨753269,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n431_0_0j0
  · exact n431_0_0j1
  · exact n431_0_0j2
  · exact n431_0_0j3
  · exact n431_0_0j4
  · exact n431_0_0j5
  · exact n431_0_0j6
  · exact n431_0_0j7
  · exact n431_0_0j8
  · exact n431_0_0j9
  · exact n431_0_0j10
private theorem n432_0_0j0 : SpanFeatureComponent (atomOwner ⟨432,by decide⟩) 0 (⟨753269,226492416,by decide,by decide⟩ : ℚ) (⟨59177,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n432_0_0v (by simp) n432_0_0t0
private theorem n432_0_0j1 : SpanFeatureComponent (atomOwner ⟨432,by decide⟩) 0 (⟨753269,226492416,by decide,by decide⟩ : ℚ) (⟨59177,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n432_0_0v (by simp) n432_0_0t1
private theorem n432_0_0j2 : SpanFeatureComponent (atomOwner ⟨432,by decide⟩) 0 (⟨753269,226492416,by decide,by decide⟩ : ℚ) (⟨59177,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n432_0_0v (by simp) n432_0_0t2
private theorem n432_0_0j3 : SpanFeatureComponent (atomOwner ⟨432,by decide⟩) 0 (⟨753269,226492416,by decide,by decide⟩ : ℚ) (⟨59177,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n432_0_0v (by simp) n432_0_0t3
private theorem n432_0_0j5 : SpanFeatureComponent (atomOwner ⟨432,by decide⟩) 0 (⟨753269,226492416,by decide,by decide⟩ : ℚ) (⟨59177,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n432_0_0v (by simp) n432_0_0t5
private theorem n432_0_0j6 : SpanFeatureComponent (atomOwner ⟨432,by decide⟩) 0 (⟨753269,226492416,by decide,by decide⟩ : ℚ) (⟨59177,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n432_0_0v (fun _ => activeSpan0) n432_0_0t6
private theorem n432_0_0j7 : SpanFeatureComponent (atomOwner ⟨432,by decide⟩) 0 (⟨753269,226492416,by decide,by decide⟩ : ℚ) (⟨59177,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n432_0_0v (by simp) n432_0_0t7
private theorem n432_0_0j8 : SpanFeatureComponent (atomOwner ⟨432,by decide⟩) 0 (⟨753269,226492416,by decide,by decide⟩ : ℚ) (⟨59177,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n432_0_0v (by simp) n432_0_0t8
private theorem n432_0_0j9 : SpanFeatureComponent (atomOwner ⟨432,by decide⟩) 0 (⟨753269,226492416,by decide,by decide⟩ : ℚ) (⟨59177,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n432_0_0v (by simp) n432_0_0t9
private theorem n432_0_0j4 : SpanFeatureComponent (atomOwner ⟨432,by decide⟩) 0 (⟨753269,226492416,by decide,by decide⟩ : ℚ) (⟨59177,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue432_valid endpointValue433_valid endpointPass432_4
private theorem n432_0_0j10 : SpanFeatureComponent (atomOwner ⟨432,by decide⟩) 0 (⟨753269,226492416,by decide,by decide⟩ : ℚ) (⟨59177,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue432_valid endpointValue433_valid endpointPass432_10
theorem atomReplay432 : Numerics.SpanFeatureBounds (atomOwner ⟨432,by decide⟩) (atomSpan ⟨432,by decide⟩) (atomLeft ⟨432,by decide⟩) (atomRight ⟨432,by decide⟩) := by
  have hs : atomSpan ⟨432,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨432,by decide⟩ = (⟨753269,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨432,by decide⟩ = (⟨59177,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n432_0_0j0
  · exact n432_0_0j1
  · exact n432_0_0j2
  · exact n432_0_0j3
  · exact n432_0_0j4
  · exact n432_0_0j5
  · exact n432_0_0j6
  · exact n432_0_0j7
  · exact n432_0_0j8
  · exact n432_0_0j9
  · exact n432_0_0j10
private theorem n433_0_0j0 : SpanFeatureComponent (atomOwner ⟨433,by decide⟩) 0 (⟨59177,17694720,by decide,by decide⟩ : ℚ) (⟨705233,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n433_0_0v (by simp) n433_0_0t0
private theorem n433_0_0j1 : SpanFeatureComponent (atomOwner ⟨433,by decide⟩) 0 (⟨59177,17694720,by decide,by decide⟩ : ℚ) (⟨705233,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n433_0_0v (by simp) n433_0_0t1
private theorem n433_0_0j2 : SpanFeatureComponent (atomOwner ⟨433,by decide⟩) 0 (⟨59177,17694720,by decide,by decide⟩ : ℚ) (⟨705233,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n433_0_0v (by simp) n433_0_0t2
private theorem n433_0_0j3 : SpanFeatureComponent (atomOwner ⟨433,by decide⟩) 0 (⟨59177,17694720,by decide,by decide⟩ : ℚ) (⟨705233,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n433_0_0v (by simp) n433_0_0t3
private theorem n433_0_0j5 : SpanFeatureComponent (atomOwner ⟨433,by decide⟩) 0 (⟨59177,17694720,by decide,by decide⟩ : ℚ) (⟨705233,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n433_0_0v (by simp) n433_0_0t5
private theorem n433_0_0j6 : SpanFeatureComponent (atomOwner ⟨433,by decide⟩) 0 (⟨59177,17694720,by decide,by decide⟩ : ℚ) (⟨705233,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n433_0_0v (fun _ => activeSpan0) n433_0_0t6
private theorem n433_0_0j7 : SpanFeatureComponent (atomOwner ⟨433,by decide⟩) 0 (⟨59177,17694720,by decide,by decide⟩ : ℚ) (⟨705233,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n433_0_0v (by simp) n433_0_0t7
private theorem n433_0_0j8 : SpanFeatureComponent (atomOwner ⟨433,by decide⟩) 0 (⟨59177,17694720,by decide,by decide⟩ : ℚ) (⟨705233,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n433_0_0v (by simp) n433_0_0t8
private theorem n433_0_0j9 : SpanFeatureComponent (atomOwner ⟨433,by decide⟩) 0 (⟨59177,17694720,by decide,by decide⟩ : ℚ) (⟨705233,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n433_0_0v (by simp) n433_0_0t9
private theorem n433_0_0j4 : SpanFeatureComponent (atomOwner ⟨433,by decide⟩) 0 (⟨59177,17694720,by decide,by decide⟩ : ℚ) (⟨705233,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue433_valid endpointValue434_valid endpointPass433_4
private theorem n433_0_0j10 : SpanFeatureComponent (atomOwner ⟨433,by decide⟩) 0 (⟨59177,17694720,by decide,by decide⟩ : ℚ) (⟨705233,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue433_valid endpointValue434_valid endpointPass433_10
theorem atomReplay433 : Numerics.SpanFeatureBounds (atomOwner ⟨433,by decide⟩) (atomSpan ⟨433,by decide⟩) (atomLeft ⟨433,by decide⟩) (atomRight ⟨433,by decide⟩) := by
  have hs : atomSpan ⟨433,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨433,by decide⟩ = (⟨59177,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨433,by decide⟩ = (⟨705233,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n433_0_0j0
  · exact n433_0_0j1
  · exact n433_0_0j2
  · exact n433_0_0j3
  · exact n433_0_0j4
  · exact n433_0_0j5
  · exact n433_0_0j6
  · exact n433_0_0j7
  · exact n433_0_0j8
  · exact n433_0_0j9
  · exact n433_0_0j10
private theorem n434_0_0j0 : SpanFeatureComponent (atomOwner ⟨434,by decide⟩) 0 (⟨705233,209715200,by decide,by decide⟩ : ℚ) (⟨2393209,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n434_0_0v (by simp) n434_0_0t0
private theorem n434_0_0j1 : SpanFeatureComponent (atomOwner ⟨434,by decide⟩) 0 (⟨705233,209715200,by decide,by decide⟩ : ℚ) (⟨2393209,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n434_0_0v (by simp) n434_0_0t1
private theorem n434_0_0j2 : SpanFeatureComponent (atomOwner ⟨434,by decide⟩) 0 (⟨705233,209715200,by decide,by decide⟩ : ℚ) (⟨2393209,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n434_0_0v (by simp) n434_0_0t2
private theorem n434_0_0j3 : SpanFeatureComponent (atomOwner ⟨434,by decide⟩) 0 (⟨705233,209715200,by decide,by decide⟩ : ℚ) (⟨2393209,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n434_0_0v (by simp) n434_0_0t3
private theorem n434_0_0j5 : SpanFeatureComponent (atomOwner ⟨434,by decide⟩) 0 (⟨705233,209715200,by decide,by decide⟩ : ℚ) (⟨2393209,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n434_0_0v (by simp) n434_0_0t5
private theorem n434_0_0j6 : SpanFeatureComponent (atomOwner ⟨434,by decide⟩) 0 (⟨705233,209715200,by decide,by decide⟩ : ℚ) (⟨2393209,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n434_0_0v (fun _ => activeSpan0) n434_0_0t6
private theorem n434_0_0j7 : SpanFeatureComponent (atomOwner ⟨434,by decide⟩) 0 (⟨705233,209715200,by decide,by decide⟩ : ℚ) (⟨2393209,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n434_0_0v (by simp) n434_0_0t7
private theorem n434_0_0j8 : SpanFeatureComponent (atomOwner ⟨434,by decide⟩) 0 (⟨705233,209715200,by decide,by decide⟩ : ℚ) (⟨2393209,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n434_0_0v (by simp) n434_0_0t8
private theorem n434_0_0j9 : SpanFeatureComponent (atomOwner ⟨434,by decide⟩) 0 (⟨705233,209715200,by decide,by decide⟩ : ℚ) (⟨2393209,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n434_0_0v (by simp) n434_0_0t9
private theorem n434_0_0j4 : SpanFeatureComponent (atomOwner ⟨434,by decide⟩) 0 (⟨705233,209715200,by decide,by decide⟩ : ℚ) (⟨2393209,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue434_valid endpointValue435_valid endpointPass434_4
private theorem n434_0_0j10 : SpanFeatureComponent (atomOwner ⟨434,by decide⟩) 0 (⟨705233,209715200,by decide,by decide⟩ : ℚ) (⟨2393209,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue434_valid endpointValue435_valid endpointPass434_10
theorem atomReplay434 : Numerics.SpanFeatureBounds (atomOwner ⟨434,by decide⟩) (atomSpan ⟨434,by decide⟩) (atomLeft ⟨434,by decide⟩) (atomRight ⟨434,by decide⟩) := by
  have hs : atomSpan ⟨434,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨434,by decide⟩ = (⟨705233,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨434,by decide⟩ = (⟨2393209,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n434_0_0j0
  · exact n434_0_0j1
  · exact n434_0_0j2
  · exact n434_0_0j3
  · exact n434_0_0j4
  · exact n434_0_0j5
  · exact n434_0_0j6
  · exact n434_0_0j7
  · exact n434_0_0j8
  · exact n434_0_0j9
  · exact n434_0_0j10
private theorem n435_0_0j0 : SpanFeatureComponent (atomOwner ⟨435,by decide⟩) 0 (⟨2393209,707788800,by decide,by decide⟩ : ℚ) (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n435_0_0v (by simp) n435_0_0t0
private theorem n435_0_0j1 : SpanFeatureComponent (atomOwner ⟨435,by decide⟩) 0 (⟨2393209,707788800,by decide,by decide⟩ : ℚ) (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n435_0_0v (by simp) n435_0_0t1
private theorem n435_0_0j2 : SpanFeatureComponent (atomOwner ⟨435,by decide⟩) 0 (⟨2393209,707788800,by decide,by decide⟩ : ℚ) (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n435_0_0v (by simp) n435_0_0t2
private theorem n435_0_0j3 : SpanFeatureComponent (atomOwner ⟨435,by decide⟩) 0 (⟨2393209,707788800,by decide,by decide⟩ : ℚ) (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n435_0_0v (by simp) n435_0_0t3
private theorem n435_0_0j5 : SpanFeatureComponent (atomOwner ⟨435,by decide⟩) 0 (⟨2393209,707788800,by decide,by decide⟩ : ℚ) (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n435_0_0v (by simp) n435_0_0t5
private theorem n435_0_0j6 : SpanFeatureComponent (atomOwner ⟨435,by decide⟩) 0 (⟨2393209,707788800,by decide,by decide⟩ : ℚ) (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n435_0_0v (fun _ => activeSpan0) n435_0_0t6
private theorem n435_0_0j7 : SpanFeatureComponent (atomOwner ⟨435,by decide⟩) 0 (⟨2393209,707788800,by decide,by decide⟩ : ℚ) (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n435_0_0v (by simp) n435_0_0t7
private theorem n435_0_0j8 : SpanFeatureComponent (atomOwner ⟨435,by decide⟩) 0 (⟨2393209,707788800,by decide,by decide⟩ : ℚ) (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n435_0_0v (by simp) n435_0_0t8
private theorem n435_0_0j9 : SpanFeatureComponent (atomOwner ⟨435,by decide⟩) 0 (⟨2393209,707788800,by decide,by decide⟩ : ℚ) (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n435_0_0v (by simp) n435_0_0t9
private theorem n435_0_0j4 : SpanFeatureComponent (atomOwner ⟨435,by decide⟩) 0 (⟨2393209,707788800,by decide,by decide⟩ : ℚ) (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue435_valid endpointValue436_valid endpointPass435_4
private theorem n435_0_0j10 : SpanFeatureComponent (atomOwner ⟨435,by decide⟩) 0 (⟨2393209,707788800,by decide,by decide⟩ : ℚ) (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue435_valid endpointValue436_valid endpointPass435_10
theorem atomReplay435 : Numerics.SpanFeatureBounds (atomOwner ⟨435,by decide⟩) (atomSpan ⟨435,by decide⟩) (atomLeft ⟨435,by decide⟩) (atomRight ⟨435,by decide⟩) := by
  have hs : atomSpan ⟨435,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨435,by decide⟩ = (⟨2393209,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨435,by decide⟩ = (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n435_0_0j0
  · exact n435_0_0j1
  · exact n435_0_0j2
  · exact n435_0_0j3
  · exact n435_0_0j4
  · exact n435_0_0j5
  · exact n435_0_0j6
  · exact n435_0_0j7
  · exact n435_0_0j8
  · exact n435_0_0j9
  · exact n435_0_0j10
private theorem n436_0_0j0 : SpanFeatureComponent (atomOwner ⟨436,by decide⟩) 0 (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) (⟨7,2048,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n436_0_0v (by simp) n436_0_0t0
private theorem n436_0_0j1 : SpanFeatureComponent (atomOwner ⟨436,by decide⟩) 0 (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) (⟨7,2048,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n436_0_0v (by simp) n436_0_0t1
private theorem n436_0_0j2 : SpanFeatureComponent (atomOwner ⟨436,by decide⟩) 0 (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) (⟨7,2048,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n436_0_0v (by simp) n436_0_0t2
private theorem n436_0_0j3 : SpanFeatureComponent (atomOwner ⟨436,by decide⟩) 0 (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) (⟨7,2048,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n436_0_0v (by simp) n436_0_0t3
private theorem n436_0_0j5 : SpanFeatureComponent (atomOwner ⟨436,by decide⟩) 0 (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) (⟨7,2048,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n436_0_0v (by simp) n436_0_0t5
private theorem n436_0_0j6 : SpanFeatureComponent (atomOwner ⟨436,by decide⟩) 0 (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) (⟨7,2048,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n436_0_0v (fun _ => activeSpan0) n436_0_0t6
private theorem n436_0_0j7 : SpanFeatureComponent (atomOwner ⟨436,by decide⟩) 0 (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) (⟨7,2048,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n436_0_0v (by simp) n436_0_0t7
private theorem n436_0_0j8 : SpanFeatureComponent (atomOwner ⟨436,by decide⟩) 0 (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) (⟨7,2048,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n436_0_0v (by simp) n436_0_0t8
private theorem n436_0_0j9 : SpanFeatureComponent (atomOwner ⟨436,by decide⟩) 0 (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) (⟨7,2048,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n436_0_0v (by simp) n436_0_0t9
private theorem n436_0_0j4 : SpanFeatureComponent (atomOwner ⟨436,by decide⟩) 0 (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) (⟨7,2048,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue436_valid endpointValue437_valid endpointPass436_4
private theorem n436_0_0j10 : SpanFeatureComponent (atomOwner ⟨436,by decide⟩) 0 (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) (⟨7,2048,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue436_valid endpointValue437_valid endpointPass436_10
theorem atomReplay436 : Numerics.SpanFeatureBounds (atomOwner ⟨436,by decide⟩) (atomSpan ⟨436,by decide⟩) (atomLeft ⟨436,by decide⟩) (atomRight ⟨436,by decide⟩) := by
  have hs : atomSpan ⟨436,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨436,by decide⟩ = (⟨19249777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨436,by decide⟩ = (⟨7,2048,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n436_0_0j0
  · exact n436_0_0j1
  · exact n436_0_0j2
  · exact n436_0_0j3
  · exact n436_0_0j4
  · exact n436_0_0j5
  · exact n436_0_0j6
  · exact n436_0_0j7
  · exact n436_0_0j8
  · exact n436_0_0j9
  · exact n436_0_0j10
private theorem n437_0_0j0 : SpanFeatureComponent (atomOwner ⟨437,by decide⟩) 0 (⟨7,2048,by decide,by decide⟩ : ℚ) (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n437_0_0v (by simp) n437_0_0t0
private theorem n437_0_0j1 : SpanFeatureComponent (atomOwner ⟨437,by decide⟩) 0 (⟨7,2048,by decide,by decide⟩ : ℚ) (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n437_0_0v (by simp) n437_0_0t1
private theorem n437_0_0j2 : SpanFeatureComponent (atomOwner ⟨437,by decide⟩) 0 (⟨7,2048,by decide,by decide⟩ : ℚ) (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n437_0_0v (by simp) n437_0_0t2
private theorem n437_0_0j3 : SpanFeatureComponent (atomOwner ⟨437,by decide⟩) 0 (⟨7,2048,by decide,by decide⟩ : ℚ) (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n437_0_0v (by simp) n437_0_0t3
private theorem n437_0_0j5 : SpanFeatureComponent (atomOwner ⟨437,by decide⟩) 0 (⟨7,2048,by decide,by decide⟩ : ℚ) (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n437_0_0v (by simp) n437_0_0t5
private theorem n437_0_0j6 : SpanFeatureComponent (atomOwner ⟨437,by decide⟩) 0 (⟨7,2048,by decide,by decide⟩ : ℚ) (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n437_0_0v (fun _ => activeSpan0) n437_0_0t6
private theorem n437_0_0j7 : SpanFeatureComponent (atomOwner ⟨437,by decide⟩) 0 (⟨7,2048,by decide,by decide⟩ : ℚ) (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n437_0_0v (by simp) n437_0_0t7
private theorem n437_0_0j8 : SpanFeatureComponent (atomOwner ⟨437,by decide⟩) 0 (⟨7,2048,by decide,by decide⟩ : ℚ) (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n437_0_0v (by simp) n437_0_0t8
private theorem n437_0_0j9 : SpanFeatureComponent (atomOwner ⟨437,by decide⟩) 0 (⟨7,2048,by decide,by decide⟩ : ℚ) (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n437_0_0v (by simp) n437_0_0t9
private theorem n437_0_0j4 : SpanFeatureComponent (atomOwner ⟨437,by decide⟩) 0 (⟨7,2048,by decide,by decide⟩ : ℚ) (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue437_valid endpointValue438_valid endpointPass437_4
private theorem n437_0_0j10 : SpanFeatureComponent (atomOwner ⟨437,by decide⟩) 0 (⟨7,2048,by decide,by decide⟩ : ℚ) (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue437_valid endpointValue438_valid endpointPass437_10
theorem atomReplay437 : Numerics.SpanFeatureBounds (atomOwner ⟨437,by decide⟩) (atomSpan ⟨437,by decide⟩) (atomLeft ⟨437,by decide⟩) (atomRight ⟨437,by decide⟩) := by
  have hs : atomSpan ⟨437,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨437,by decide⟩ = (⟨7,2048,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨437,by decide⟩ = (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n437_0_0j0
  · exact n437_0_0j1
  · exact n437_0_0j2
  · exact n437_0_0j3
  · exact n437_0_0j4
  · exact n437_0_0j5
  · exact n437_0_0j6
  · exact n437_0_0j7
  · exact n437_0_0j8
  · exact n437_0_0j9
  · exact n437_0_0j10
private theorem n438_0_0j0 : SpanFeatureComponent (atomOwner ⟨438,by decide⟩) 0 (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) (⟨2445047,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n438_0_0v (by simp) n438_0_0t0
private theorem n438_0_0j1 : SpanFeatureComponent (atomOwner ⟨438,by decide⟩) 0 (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) (⟨2445047,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n438_0_0v (by simp) n438_0_0t1
private theorem n438_0_0j2 : SpanFeatureComponent (atomOwner ⟨438,by decide⟩) 0 (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) (⟨2445047,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n438_0_0v (by simp) n438_0_0t2
private theorem n438_0_0j3 : SpanFeatureComponent (atomOwner ⟨438,by decide⟩) 0 (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) (⟨2445047,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n438_0_0v (by simp) n438_0_0t3
private theorem n438_0_0j5 : SpanFeatureComponent (atomOwner ⟨438,by decide⟩) 0 (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) (⟨2445047,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n438_0_0v (by simp) n438_0_0t5
private theorem n438_0_0j6 : SpanFeatureComponent (atomOwner ⟨438,by decide⟩) 0 (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) (⟨2445047,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n438_0_0v (fun _ => activeSpan0) n438_0_0t6
private theorem n438_0_0j7 : SpanFeatureComponent (atomOwner ⟨438,by decide⟩) 0 (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) (⟨2445047,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n438_0_0v (by simp) n438_0_0t7
private theorem n438_0_0j8 : SpanFeatureComponent (atomOwner ⟨438,by decide⟩) 0 (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) (⟨2445047,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n438_0_0v (by simp) n438_0_0t8
private theorem n438_0_0j9 : SpanFeatureComponent (atomOwner ⟨438,by decide⟩) 0 (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) (⟨2445047,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n438_0_0v (by simp) n438_0_0t9
private theorem n438_0_0j4 : SpanFeatureComponent (atomOwner ⟨438,by decide⟩) 0 (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) (⟨2445047,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue438_valid endpointValue439_valid endpointPass438_4
private theorem n438_0_0j10 : SpanFeatureComponent (atomOwner ⟨438,by decide⟩) 0 (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) (⟨2445047,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue438_valid endpointValue439_valid endpointPass438_10
theorem atomReplay438 : Numerics.SpanFeatureBounds (atomOwner ⟨438,by decide⟩) (atomSpan ⟨438,by decide⟩) (atomLeft ⟨438,by decide⟩) (atomRight ⟨438,by decide⟩) := by
  have hs : atomSpan ⟨438,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨438,by decide⟩ = (⟨3891427,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨438,by decide⟩ = (⟨2445047,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n438_0_0j0
  · exact n438_0_0j1
  · exact n438_0_0j2
  · exact n438_0_0j3
  · exact n438_0_0j4
  · exact n438_0_0j5
  · exact n438_0_0j6
  · exact n438_0_0j7
  · exact n438_0_0j8
  · exact n438_0_0j9
  · exact n438_0_0j10
private theorem n439_0_0j0 : SpanFeatureComponent (atomOwner ⟨439,by decide⟩) 0 (⟨2445047,707788800,by decide,by decide⟩ : ℚ) (⟨728271,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n439_0_0v (by simp) n439_0_0t0
private theorem n439_0_0j1 : SpanFeatureComponent (atomOwner ⟨439,by decide⟩) 0 (⟨2445047,707788800,by decide,by decide⟩ : ℚ) (⟨728271,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n439_0_0v (by simp) n439_0_0t1
private theorem n439_0_0j2 : SpanFeatureComponent (atomOwner ⟨439,by decide⟩) 0 (⟨2445047,707788800,by decide,by decide⟩ : ℚ) (⟨728271,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n439_0_0v (by simp) n439_0_0t2
private theorem n439_0_0j3 : SpanFeatureComponent (atomOwner ⟨439,by decide⟩) 0 (⟨2445047,707788800,by decide,by decide⟩ : ℚ) (⟨728271,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n439_0_0v (by simp) n439_0_0t3
private theorem n439_0_0j5 : SpanFeatureComponent (atomOwner ⟨439,by decide⟩) 0 (⟨2445047,707788800,by decide,by decide⟩ : ℚ) (⟨728271,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n439_0_0v (by simp) n439_0_0t5
private theorem n439_0_0j6 : SpanFeatureComponent (atomOwner ⟨439,by decide⟩) 0 (⟨2445047,707788800,by decide,by decide⟩ : ℚ) (⟨728271,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n439_0_0v (fun _ => activeSpan0) n439_0_0t6
private theorem n439_0_0j7 : SpanFeatureComponent (atomOwner ⟨439,by decide⟩) 0 (⟨2445047,707788800,by decide,by decide⟩ : ℚ) (⟨728271,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n439_0_0v (by simp) n439_0_0t7
private theorem n439_0_0j8 : SpanFeatureComponent (atomOwner ⟨439,by decide⟩) 0 (⟨2445047,707788800,by decide,by decide⟩ : ℚ) (⟨728271,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n439_0_0v (by simp) n439_0_0t8
private theorem n439_0_0j9 : SpanFeatureComponent (atomOwner ⟨439,by decide⟩) 0 (⟨2445047,707788800,by decide,by decide⟩ : ℚ) (⟨728271,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n439_0_0v (by simp) n439_0_0t9
private theorem n439_0_0j4 : SpanFeatureComponent (atomOwner ⟨439,by decide⟩) 0 (⟨2445047,707788800,by decide,by decide⟩ : ℚ) (⟨728271,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue439_valid endpointValue440_valid endpointPass439_4
private theorem n439_0_0j10 : SpanFeatureComponent (atomOwner ⟨439,by decide⟩) 0 (⟨2445047,707788800,by decide,by decide⟩ : ℚ) (⟨728271,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue439_valid endpointValue440_valid endpointPass439_10
theorem atomReplay439 : Numerics.SpanFeatureBounds (atomOwner ⟨439,by decide⟩) (atomSpan ⟨439,by decide⟩) (atomLeft ⟨439,by decide⟩) (atomRight ⟨439,by decide⟩) := by
  have hs : atomSpan ⟨439,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨439,by decide⟩ = (⟨2445047,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨439,by decide⟩ = (⟨728271,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n439_0_0j0
  · exact n439_0_0j1
  · exact n439_0_0j2
  · exact n439_0_0j3
  · exact n439_0_0j4
  · exact n439_0_0j5
  · exact n439_0_0j6
  · exact n439_0_0j7
  · exact n439_0_0j8
  · exact n439_0_0j9
  · exact n439_0_0j10
private theorem n440_0_0j0 : SpanFeatureComponent (atomOwner ⟨440,by decide⟩) 0 (⟨728271,209715200,by decide,by decide⟩ : ℚ) (⟨308843,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n440_0_0v (by simp) n440_0_0t0
private theorem n440_0_0j1 : SpanFeatureComponent (atomOwner ⟨440,by decide⟩) 0 (⟨728271,209715200,by decide,by decide⟩ : ℚ) (⟨308843,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n440_0_0v (by simp) n440_0_0t1
private theorem n440_0_0j2 : SpanFeatureComponent (atomOwner ⟨440,by decide⟩) 0 (⟨728271,209715200,by decide,by decide⟩ : ℚ) (⟨308843,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n440_0_0v (by simp) n440_0_0t2
private theorem n440_0_0j3 : SpanFeatureComponent (atomOwner ⟨440,by decide⟩) 0 (⟨728271,209715200,by decide,by decide⟩ : ℚ) (⟨308843,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n440_0_0v (by simp) n440_0_0t3
private theorem n440_0_0j5 : SpanFeatureComponent (atomOwner ⟨440,by decide⟩) 0 (⟨728271,209715200,by decide,by decide⟩ : ℚ) (⟨308843,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n440_0_0v (by simp) n440_0_0t5
private theorem n440_0_0j6 : SpanFeatureComponent (atomOwner ⟨440,by decide⟩) 0 (⟨728271,209715200,by decide,by decide⟩ : ℚ) (⟨308843,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n440_0_0v (fun _ => activeSpan0) n440_0_0t6
private theorem n440_0_0j7 : SpanFeatureComponent (atomOwner ⟨440,by decide⟩) 0 (⟨728271,209715200,by decide,by decide⟩ : ℚ) (⟨308843,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n440_0_0v (by simp) n440_0_0t7
private theorem n440_0_0j8 : SpanFeatureComponent (atomOwner ⟨440,by decide⟩) 0 (⟨728271,209715200,by decide,by decide⟩ : ℚ) (⟨308843,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n440_0_0v (by simp) n440_0_0t8
private theorem n440_0_0j9 : SpanFeatureComponent (atomOwner ⟨440,by decide⟩) 0 (⟨728271,209715200,by decide,by decide⟩ : ℚ) (⟨308843,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n440_0_0v (by simp) n440_0_0t9
private theorem n440_0_0j4 : SpanFeatureComponent (atomOwner ⟨440,by decide⟩) 0 (⟨728271,209715200,by decide,by decide⟩ : ℚ) (⟨308843,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue440_valid endpointValue441_valid endpointPass440_4
private theorem n440_0_0j10 : SpanFeatureComponent (atomOwner ⟨440,by decide⟩) 0 (⟨728271,209715200,by decide,by decide⟩ : ℚ) (⟨308843,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue440_valid endpointValue441_valid endpointPass440_10
theorem atomReplay440 : Numerics.SpanFeatureBounds (atomOwner ⟨440,by decide⟩) (atomSpan ⟨440,by decide⟩) (atomLeft ⟨440,by decide⟩) (atomRight ⟨440,by decide⟩) := by
  have hs : atomSpan ⟨440,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨440,by decide⟩ = (⟨728271,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨440,by decide⟩ = (⟨308843,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n440_0_0j0
  · exact n440_0_0j1
  · exact n440_0_0j2
  · exact n440_0_0j3
  · exact n440_0_0j4
  · exact n440_0_0j5
  · exact n440_0_0j6
  · exact n440_0_0j7
  · exact n440_0_0j8
  · exact n440_0_0j9
  · exact n440_0_0j10
private theorem n441_0_0j0 : SpanFeatureComponent (atomOwner ⟨441,by decide⟩) 0 (⟨308843,88473600,by decide,by decide⟩ : ℚ) (⟨794731,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n441_0_0v (by simp) n441_0_0t0
private theorem n441_0_0j1 : SpanFeatureComponent (atomOwner ⟨441,by decide⟩) 0 (⟨308843,88473600,by decide,by decide⟩ : ℚ) (⟨794731,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n441_0_0v (by simp) n441_0_0t1
private theorem n441_0_0j2 : SpanFeatureComponent (atomOwner ⟨441,by decide⟩) 0 (⟨308843,88473600,by decide,by decide⟩ : ℚ) (⟨794731,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n441_0_0v (by simp) n441_0_0t2
private theorem n441_0_0j3 : SpanFeatureComponent (atomOwner ⟨441,by decide⟩) 0 (⟨308843,88473600,by decide,by decide⟩ : ℚ) (⟨794731,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n441_0_0v (by simp) n441_0_0t3
private theorem n441_0_0j5 : SpanFeatureComponent (atomOwner ⟨441,by decide⟩) 0 (⟨308843,88473600,by decide,by decide⟩ : ℚ) (⟨794731,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n441_0_0v (by simp) n441_0_0t5
private theorem n441_0_0j6 : SpanFeatureComponent (atomOwner ⟨441,by decide⟩) 0 (⟨308843,88473600,by decide,by decide⟩ : ℚ) (⟨794731,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n441_0_0v (fun _ => activeSpan0) n441_0_0t6
private theorem n441_0_0j7 : SpanFeatureComponent (atomOwner ⟨441,by decide⟩) 0 (⟨308843,88473600,by decide,by decide⟩ : ℚ) (⟨794731,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n441_0_0v (by simp) n441_0_0t7
private theorem n441_0_0j8 : SpanFeatureComponent (atomOwner ⟨441,by decide⟩) 0 (⟨308843,88473600,by decide,by decide⟩ : ℚ) (⟨794731,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n441_0_0v (by simp) n441_0_0t8
private theorem n441_0_0j9 : SpanFeatureComponent (atomOwner ⟨441,by decide⟩) 0 (⟨308843,88473600,by decide,by decide⟩ : ℚ) (⟨794731,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n441_0_0v (by simp) n441_0_0t9
private theorem n441_0_0j4 : SpanFeatureComponent (atomOwner ⟨441,by decide⟩) 0 (⟨308843,88473600,by decide,by decide⟩ : ℚ) (⟨794731,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue441_valid endpointValue442_valid endpointPass441_4
private theorem n441_0_0j10 : SpanFeatureComponent (atomOwner ⟨441,by decide⟩) 0 (⟨308843,88473600,by decide,by decide⟩ : ℚ) (⟨794731,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue441_valid endpointValue442_valid endpointPass441_10
theorem atomReplay441 : Numerics.SpanFeatureBounds (atomOwner ⟨441,by decide⟩) (atomSpan ⟨441,by decide⟩) (atomLeft ⟨441,by decide⟩) (atomRight ⟨441,by decide⟩) := by
  have hs : atomSpan ⟨441,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨441,by decide⟩ = (⟨308843,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨441,by decide⟩ = (⟨794731,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n441_0_0j0
  · exact n441_0_0j1
  · exact n441_0_0j2
  · exact n441_0_0j3
  · exact n441_0_0j4
  · exact n441_0_0j5
  · exact n441_0_0j6
  · exact n441_0_0j7
  · exact n441_0_0j8
  · exact n441_0_0j9
  · exact n441_0_0j10
private theorem n442_0_0j0 : SpanFeatureComponent (atomOwner ⟨442,by decide⟩) 0 (⟨794731,226492416,by decide,by decide⟩ : ℚ) (⟨18491,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n442_0_0v (by simp) n442_0_0t0
private theorem n442_0_0j1 : SpanFeatureComponent (atomOwner ⟨442,by decide⟩) 0 (⟨794731,226492416,by decide,by decide⟩ : ℚ) (⟨18491,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n442_0_0v (by simp) n442_0_0t1
private theorem n442_0_0j2 : SpanFeatureComponent (atomOwner ⟨442,by decide⟩) 0 (⟨794731,226492416,by decide,by decide⟩ : ℚ) (⟨18491,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n442_0_0v (by simp) n442_0_0t2
private theorem n442_0_0j3 : SpanFeatureComponent (atomOwner ⟨442,by decide⟩) 0 (⟨794731,226492416,by decide,by decide⟩ : ℚ) (⟨18491,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n442_0_0v (by simp) n442_0_0t3
private theorem n442_0_0j5 : SpanFeatureComponent (atomOwner ⟨442,by decide⟩) 0 (⟨794731,226492416,by decide,by decide⟩ : ℚ) (⟨18491,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n442_0_0v (by simp) n442_0_0t5
private theorem n442_0_0j6 : SpanFeatureComponent (atomOwner ⟨442,by decide⟩) 0 (⟨794731,226492416,by decide,by decide⟩ : ℚ) (⟨18491,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n442_0_0v (fun _ => activeSpan0) n442_0_0t6
private theorem n442_0_0j7 : SpanFeatureComponent (atomOwner ⟨442,by decide⟩) 0 (⟨794731,226492416,by decide,by decide⟩ : ℚ) (⟨18491,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n442_0_0v (by simp) n442_0_0t7
private theorem n442_0_0j8 : SpanFeatureComponent (atomOwner ⟨442,by decide⟩) 0 (⟨794731,226492416,by decide,by decide⟩ : ℚ) (⟨18491,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n442_0_0v (by simp) n442_0_0t8
private theorem n442_0_0j9 : SpanFeatureComponent (atomOwner ⟨442,by decide⟩) 0 (⟨794731,226492416,by decide,by decide⟩ : ℚ) (⟨18491,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n442_0_0v (by simp) n442_0_0t9
private theorem n442_0_0j4 : SpanFeatureComponent (atomOwner ⟨442,by decide⟩) 0 (⟨794731,226492416,by decide,by decide⟩ : ℚ) (⟨18491,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue442_valid endpointValue443_valid endpointPass442_4
private theorem n442_0_0j10 : SpanFeatureComponent (atomOwner ⟨442,by decide⟩) 0 (⟨794731,226492416,by decide,by decide⟩ : ℚ) (⟨18491,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue442_valid endpointValue443_valid endpointPass442_10
theorem atomReplay442 : Numerics.SpanFeatureBounds (atomOwner ⟨442,by decide⟩) (atomSpan ⟨442,by decide⟩) (atomLeft ⟨442,by decide⟩) (atomRight ⟨442,by decide⟩) := by
  have hs : atomSpan ⟨442,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨442,by decide⟩ = (⟨794731,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨442,by decide⟩ = (⟨18491,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n442_0_0j0
  · exact n442_0_0j1
  · exact n442_0_0j2
  · exact n442_0_0j3
  · exact n442_0_0j4
  · exact n442_0_0j5
  · exact n442_0_0j6
  · exact n442_0_0j7
  · exact n442_0_0j8
  · exact n442_0_0j9
  · exact n442_0_0j10
private theorem n443_0_0j0 : SpanFeatureComponent (atomOwner ⟨443,by decide⟩) 0 (⟨18491,5242880,by decide,by decide⟩ : ℚ) (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n443_0_0v (by simp) n443_0_0t0
private theorem n443_0_0j1 : SpanFeatureComponent (atomOwner ⟨443,by decide⟩) 0 (⟨18491,5242880,by decide,by decide⟩ : ℚ) (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n443_0_0v (by simp) n443_0_0t1
private theorem n443_0_0j2 : SpanFeatureComponent (atomOwner ⟨443,by decide⟩) 0 (⟨18491,5242880,by decide,by decide⟩ : ℚ) (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n443_0_0v (by simp) n443_0_0t2
private theorem n443_0_0j3 : SpanFeatureComponent (atomOwner ⟨443,by decide⟩) 0 (⟨18491,5242880,by decide,by decide⟩ : ℚ) (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n443_0_0v (by simp) n443_0_0t3
private theorem n443_0_0j5 : SpanFeatureComponent (atomOwner ⟨443,by decide⟩) 0 (⟨18491,5242880,by decide,by decide⟩ : ℚ) (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n443_0_0v (by simp) n443_0_0t5
private theorem n443_0_0j6 : SpanFeatureComponent (atomOwner ⟨443,by decide⟩) 0 (⟨18491,5242880,by decide,by decide⟩ : ℚ) (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n443_0_0v (fun _ => activeSpan0) n443_0_0t6
private theorem n443_0_0j7 : SpanFeatureComponent (atomOwner ⟨443,by decide⟩) 0 (⟨18491,5242880,by decide,by decide⟩ : ℚ) (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n443_0_0v (by simp) n443_0_0t7
private theorem n443_0_0j8 : SpanFeatureComponent (atomOwner ⟨443,by decide⟩) 0 (⟨18491,5242880,by decide,by decide⟩ : ℚ) (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n443_0_0v (by simp) n443_0_0t8
private theorem n443_0_0j9 : SpanFeatureComponent (atomOwner ⟨443,by decide⟩) 0 (⟨18491,5242880,by decide,by decide⟩ : ℚ) (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n443_0_0v (by simp) n443_0_0t9
private theorem n443_0_0j4 : SpanFeatureComponent (atomOwner ⟨443,by decide⟩) 0 (⟨18491,5242880,by decide,by decide⟩ : ℚ) (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue443_valid endpointValue444_valid endpointPass443_4
private theorem n443_0_0j10 : SpanFeatureComponent (atomOwner ⟨443,by decide⟩) 0 (⟨18491,5242880,by decide,by decide⟩ : ℚ) (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue443_valid endpointValue444_valid endpointPass443_10
theorem atomReplay443 : Numerics.SpanFeatureBounds (atomOwner ⟨443,by decide⟩) (atomSpan ⟨443,by decide⟩) (atomLeft ⟨443,by decide⟩) (atomRight ⟨443,by decide⟩) := by
  have hs : atomSpan ⟨443,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨443,by decide⟩ = (⟨18491,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨443,by decide⟩ = (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n443_0_0j0
  · exact n443_0_0j1
  · exact n443_0_0j2
  · exact n443_0_0j3
  · exact n443_0_0j4
  · exact n443_0_0j5
  · exact n443_0_0j6
  · exact n443_0_0j7
  · exact n443_0_0j8
  · exact n443_0_0j9
  · exact n443_0_0j10
private theorem n444_0_0j0 : SpanFeatureComponent (atomOwner ⟨444,by decide⟩) 0 (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) (⟨39401,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n444_0_0v (by simp) n444_0_0t0
private theorem n444_0_0j1 : SpanFeatureComponent (atomOwner ⟨444,by decide⟩) 0 (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) (⟨39401,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n444_0_0v (by simp) n444_0_0t1
private theorem n444_0_0j2 : SpanFeatureComponent (atomOwner ⟨444,by decide⟩) 0 (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) (⟨39401,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n444_0_0v (by simp) n444_0_0t2
private theorem n444_0_0j3 : SpanFeatureComponent (atomOwner ⟨444,by decide⟩) 0 (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) (⟨39401,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n444_0_0v (by simp) n444_0_0t3
private theorem n444_0_0j5 : SpanFeatureComponent (atomOwner ⟨444,by decide⟩) 0 (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) (⟨39401,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n444_0_0v (by simp) n444_0_0t5
private theorem n444_0_0j6 : SpanFeatureComponent (atomOwner ⟨444,by decide⟩) 0 (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) (⟨39401,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n444_0_0v (fun _ => activeSpan0) n444_0_0t6
private theorem n444_0_0j7 : SpanFeatureComponent (atomOwner ⟨444,by decide⟩) 0 (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) (⟨39401,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n444_0_0v (by simp) n444_0_0t7
private theorem n444_0_0j8 : SpanFeatureComponent (atomOwner ⟨444,by decide⟩) 0 (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) (⟨39401,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n444_0_0v (by simp) n444_0_0t8
private theorem n444_0_0j9 : SpanFeatureComponent (atomOwner ⟨444,by decide⟩) 0 (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) (⟨39401,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n444_0_0v (by simp) n444_0_0t9
private theorem n444_0_0j4 : SpanFeatureComponent (atomOwner ⟨444,by decide⟩) 0 (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) (⟨39401,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue444_valid endpointValue445_valid endpointPass444_4
private theorem n444_0_0j10 : SpanFeatureComponent (atomOwner ⟨444,by decide⟩) 0 (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) (⟨39401,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue444_valid endpointValue445_valid endpointPass444_10
theorem atomReplay444 : Numerics.SpanFeatureBounds (atomOwner ⟨444,by decide⟩) (atomSpan ⟨444,by decide⟩) (atomLeft ⟨444,by decide⟩) (atomRight ⟨444,by decide⟩) := by
  have hs : atomSpan ⟨444,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨444,by decide⟩ = (⟨20071961,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨444,by decide⟩ = (⟨39401,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n444_0_0j0
  · exact n444_0_0j1
  · exact n444_0_0j2
  · exact n444_0_0j3
  · exact n444_0_0j4
  · exact n444_0_0j5
  · exact n444_0_0j6
  · exact n444_0_0j7
  · exact n444_0_0j8
  · exact n444_0_0j9
  · exact n444_0_0j10
private theorem n445_0_0j0 : SpanFeatureComponent (atomOwner ⟨445,by decide⟩) 0 (⟨39401,11059200,by decide,by decide⟩ : ℚ) (⟨750901,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n445_0_0v (by simp) n445_0_0t0
private theorem n445_0_0j1 : SpanFeatureComponent (atomOwner ⟨445,by decide⟩) 0 (⟨39401,11059200,by decide,by decide⟩ : ℚ) (⟨750901,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n445_0_0v (by simp) n445_0_0t1
private theorem n445_0_0j2 : SpanFeatureComponent (atomOwner ⟨445,by decide⟩) 0 (⟨39401,11059200,by decide,by decide⟩ : ℚ) (⟨750901,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n445_0_0v (by simp) n445_0_0t2
private theorem n445_0_0j3 : SpanFeatureComponent (atomOwner ⟨445,by decide⟩) 0 (⟨39401,11059200,by decide,by decide⟩ : ℚ) (⟨750901,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n445_0_0v (by simp) n445_0_0t3
private theorem n445_0_0j5 : SpanFeatureComponent (atomOwner ⟨445,by decide⟩) 0 (⟨39401,11059200,by decide,by decide⟩ : ℚ) (⟨750901,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n445_0_0v (by simp) n445_0_0t5
private theorem n445_0_0j6 : SpanFeatureComponent (atomOwner ⟨445,by decide⟩) 0 (⟨39401,11059200,by decide,by decide⟩ : ℚ) (⟨750901,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n445_0_0v (fun _ => activeSpan0) n445_0_0t6
private theorem n445_0_0j7 : SpanFeatureComponent (atomOwner ⟨445,by decide⟩) 0 (⟨39401,11059200,by decide,by decide⟩ : ℚ) (⟨750901,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n445_0_0v (by simp) n445_0_0t7
private theorem n445_0_0j8 : SpanFeatureComponent (atomOwner ⟨445,by decide⟩) 0 (⟨39401,11059200,by decide,by decide⟩ : ℚ) (⟨750901,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n445_0_0v (by simp) n445_0_0t8
private theorem n445_0_0j9 : SpanFeatureComponent (atomOwner ⟨445,by decide⟩) 0 (⟨39401,11059200,by decide,by decide⟩ : ℚ) (⟨750901,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n445_0_0v (by simp) n445_0_0t9
private theorem n445_0_0j4 : SpanFeatureComponent (atomOwner ⟨445,by decide⟩) 0 (⟨39401,11059200,by decide,by decide⟩ : ℚ) (⟨750901,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue445_valid endpointValue446_valid endpointPass445_4
private theorem n445_0_0j10 : SpanFeatureComponent (atomOwner ⟨445,by decide⟩) 0 (⟨39401,11059200,by decide,by decide⟩ : ℚ) (⟨750901,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue445_valid endpointValue446_valid endpointPass445_10
theorem atomReplay445 : Numerics.SpanFeatureBounds (atomOwner ⟨445,by decide⟩) (atomSpan ⟨445,by decide⟩) (atomLeft ⟨445,by decide⟩) (atomRight ⟨445,by decide⟩) := by
  have hs : atomSpan ⟨445,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨445,by decide⟩ = (⟨39401,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨445,by decide⟩ = (⟨750901,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n445_0_0j0
  · exact n445_0_0j1
  · exact n445_0_0j2
  · exact n445_0_0j3
  · exact n445_0_0j4
  · exact n445_0_0j5
  · exact n445_0_0j6
  · exact n445_0_0j7
  · exact n445_0_0j8
  · exact n445_0_0j9
  · exact n445_0_0j10
private theorem n446_0_0j0 : SpanFeatureComponent (atomOwner ⟨446,by decide⟩) 0 (⟨750901,209715200,by decide,by decide⟩ : ℚ) (⟨101875,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n446_0_0v (by simp) n446_0_0t0
private theorem n446_0_0j1 : SpanFeatureComponent (atomOwner ⟨446,by decide⟩) 0 (⟨750901,209715200,by decide,by decide⟩ : ℚ) (⟨101875,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n446_0_0v (by simp) n446_0_0t1
private theorem n446_0_0j2 : SpanFeatureComponent (atomOwner ⟨446,by decide⟩) 0 (⟨750901,209715200,by decide,by decide⟩ : ℚ) (⟨101875,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n446_0_0v (by simp) n446_0_0t2
private theorem n446_0_0j3 : SpanFeatureComponent (atomOwner ⟨446,by decide⟩) 0 (⟨750901,209715200,by decide,by decide⟩ : ℚ) (⟨101875,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n446_0_0v (by simp) n446_0_0t3
private theorem n446_0_0j5 : SpanFeatureComponent (atomOwner ⟨446,by decide⟩) 0 (⟨750901,209715200,by decide,by decide⟩ : ℚ) (⟨101875,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n446_0_0v (by simp) n446_0_0t5
private theorem n446_0_0j6 : SpanFeatureComponent (atomOwner ⟨446,by decide⟩) 0 (⟨750901,209715200,by decide,by decide⟩ : ℚ) (⟨101875,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n446_0_0v (fun _ => activeSpan0) n446_0_0t6
private theorem n446_0_0j7 : SpanFeatureComponent (atomOwner ⟨446,by decide⟩) 0 (⟨750901,209715200,by decide,by decide⟩ : ℚ) (⟨101875,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n446_0_0v (by simp) n446_0_0t7
private theorem n446_0_0j8 : SpanFeatureComponent (atomOwner ⟨446,by decide⟩) 0 (⟨750901,209715200,by decide,by decide⟩ : ℚ) (⟨101875,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n446_0_0v (by simp) n446_0_0t8
private theorem n446_0_0j9 : SpanFeatureComponent (atomOwner ⟨446,by decide⟩) 0 (⟨750901,209715200,by decide,by decide⟩ : ℚ) (⟨101875,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n446_0_0v (by simp) n446_0_0t9
private theorem n446_0_0j4 : SpanFeatureComponent (atomOwner ⟨446,by decide⟩) 0 (⟨750901,209715200,by decide,by decide⟩ : ℚ) (⟨101875,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue446_valid endpointValue447_valid endpointPass446_4
private theorem n446_0_0j10 : SpanFeatureComponent (atomOwner ⟨446,by decide⟩) 0 (⟨750901,209715200,by decide,by decide⟩ : ℚ) (⟨101875,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue446_valid endpointValue447_valid endpointPass446_10
theorem atomReplay446 : Numerics.SpanFeatureBounds (atomOwner ⟨446,by decide⟩) (atomSpan ⟨446,by decide⟩) (atomLeft ⟨446,by decide⟩) (atomRight ⟨446,by decide⟩) := by
  have hs : atomSpan ⟨446,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨446,by decide⟩ = (⟨750901,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨446,by decide⟩ = (⟨101875,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n446_0_0j0
  · exact n446_0_0j1
  · exact n446_0_0j2
  · exact n446_0_0j3
  · exact n446_0_0j4
  · exact n446_0_0j5
  · exact n446_0_0j6
  · exact n446_0_0j7
  · exact n446_0_0j8
  · exact n446_0_0j9
  · exact n446_0_0j10
private theorem n447_0_0j0 : SpanFeatureComponent (atomOwner ⟨447,by decide⟩) 0 (⟨101875,28311552,by decide,by decide⟩ : ℚ) (⟨819013,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n447_0_0v (by simp) n447_0_0t0
private theorem n447_0_0j1 : SpanFeatureComponent (atomOwner ⟨447,by decide⟩) 0 (⟨101875,28311552,by decide,by decide⟩ : ℚ) (⟨819013,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n447_0_0v (by simp) n447_0_0t1
private theorem n447_0_0j2 : SpanFeatureComponent (atomOwner ⟨447,by decide⟩) 0 (⟨101875,28311552,by decide,by decide⟩ : ℚ) (⟨819013,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n447_0_0v (by simp) n447_0_0t2
private theorem n447_0_0j3 : SpanFeatureComponent (atomOwner ⟨447,by decide⟩) 0 (⟨101875,28311552,by decide,by decide⟩ : ℚ) (⟨819013,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n447_0_0v (by simp) n447_0_0t3
private theorem n447_0_0j5 : SpanFeatureComponent (atomOwner ⟨447,by decide⟩) 0 (⟨101875,28311552,by decide,by decide⟩ : ℚ) (⟨819013,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n447_0_0v (by simp) n447_0_0t5
private theorem n447_0_0j6 : SpanFeatureComponent (atomOwner ⟨447,by decide⟩) 0 (⟨101875,28311552,by decide,by decide⟩ : ℚ) (⟨819013,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n447_0_0v (fun _ => activeSpan0) n447_0_0t6
private theorem n447_0_0j7 : SpanFeatureComponent (atomOwner ⟨447,by decide⟩) 0 (⟨101875,28311552,by decide,by decide⟩ : ℚ) (⟨819013,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n447_0_0v (by simp) n447_0_0t7
private theorem n447_0_0j8 : SpanFeatureComponent (atomOwner ⟨447,by decide⟩) 0 (⟨101875,28311552,by decide,by decide⟩ : ℚ) (⟨819013,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n447_0_0v (by simp) n447_0_0t8
private theorem n447_0_0j9 : SpanFeatureComponent (atomOwner ⟨447,by decide⟩) 0 (⟨101875,28311552,by decide,by decide⟩ : ℚ) (⟨819013,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n447_0_0v (by simp) n447_0_0t9
private theorem n447_0_0j4 : SpanFeatureComponent (atomOwner ⟨447,by decide⟩) 0 (⟨101875,28311552,by decide,by decide⟩ : ℚ) (⟨819013,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue447_valid endpointValue448_valid endpointPass447_4
private theorem n447_0_0j10 : SpanFeatureComponent (atomOwner ⟨447,by decide⟩) 0 (⟨101875,28311552,by decide,by decide⟩ : ℚ) (⟨819013,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue447_valid endpointValue448_valid endpointPass447_10
theorem atomReplay447 : Numerics.SpanFeatureBounds (atomOwner ⟨447,by decide⟩) (atomSpan ⟨447,by decide⟩) (atomLeft ⟨447,by decide⟩) (atomRight ⟨447,by decide⟩) := by
  have hs : atomSpan ⟨447,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨447,by decide⟩ = (⟨101875,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨447,by decide⟩ = (⟨819013,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n447_0_0j0
  · exact n447_0_0j1
  · exact n447_0_0j2
  · exact n447_0_0j3
  · exact n447_0_0j4
  · exact n447_0_0j5
  · exact n447_0_0j6
  · exact n447_0_0j7
  · exact n447_0_0j8
  · exact n447_0_0j9
  · exact n447_0_0j10

theorem replayPart13 : CoversIndices AtomReplayed 416 448 := by
  refine coversIndices_of_fin (P := AtomReplayed) 416 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay416
  · intro h
    exact atomReplay417
  · intro h
    exact atomReplay418
  · intro h
    exact atomReplay419
  · intro h
    exact atomReplay420
  · intro h
    exact atomReplay421
  · intro h
    exact atomReplay422
  · intro h
    exact atomReplay423
  · intro h
    exact atomReplay424
  · intro h
    exact atomReplay425
  · intro h
    exact atomReplay426
  · intro h
    exact atomReplay427
  · intro h
    exact atomReplay428
  · intro h
    exact atomReplay429
  · intro h
    exact atomReplay430
  · intro h
    exact atomReplay431
  · intro h
    exact atomReplay432
  · intro h
    exact atomReplay433
  · intro h
    exact atomReplay434
  · intro h
    exact atomReplay435
  · intro h
    exact atomReplay436
  · intro h
    exact atomReplay437
  · intro h
    exact atomReplay438
  · intro h
    exact atomReplay439
  · intro h
    exact atomReplay440
  · intro h
    exact atomReplay441
  · intro h
    exact atomReplay442
  · intro h
    exact atomReplay443
  · intro h
    exact atomReplay444
  · intro h
    exact atomReplay445
  · intro h
    exact atomReplay446
  · intro h
    exact atomReplay447
end Frankl.CertificateFeature
