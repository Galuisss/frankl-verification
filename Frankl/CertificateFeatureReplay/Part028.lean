import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part028
import Frankl.CertificateFeatureReplay.Part026
import Frankl.CertificateActiveSets.Part019
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part010
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n896_0_0j0 : SpanFeatureComponent (atomOwner ⟨896,by decide⟩) 79 (⟨547469,1382400,by decide,by decide⟩ : ℚ) (⟨162267,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n896_0_0v (by simp) n896_0_0t0
private theorem n896_0_0j1 : SpanFeatureComponent (atomOwner ⟨896,by decide⟩) 79 (⟨547469,1382400,by decide,by decide⟩ : ℚ) (⟨162267,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n896_0_0v (by simp) n896_0_0t1
private theorem n896_0_0j2 : SpanFeatureComponent (atomOwner ⟨896,by decide⟩) 79 (⟨547469,1382400,by decide,by decide⟩ : ℚ) (⟨162267,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n896_0_0v (by simp) n896_0_0t2
private theorem n896_0_0j3 : SpanFeatureComponent (atomOwner ⟨896,by decide⟩) 79 (⟨547469,1382400,by decide,by decide⟩ : ℚ) (⟨162267,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n896_0_0v (by simp) n896_0_0t3
private theorem n896_0_0j5 : SpanFeatureComponent (atomOwner ⟨896,by decide⟩) 79 (⟨547469,1382400,by decide,by decide⟩ : ℚ) (⟨162267,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n896_0_0v (by simp) n896_0_0t5
private theorem n896_0_0j6 : SpanFeatureComponent (atomOwner ⟨896,by decide⟩) 79 (⟨547469,1382400,by decide,by decide⟩ : ℚ) (⟨162267,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n896_0_0v (fun _ => activeSpan79) n896_0_0t6
private theorem n896_0_0j7 : SpanFeatureComponent (atomOwner ⟨896,by decide⟩) 79 (⟨547469,1382400,by decide,by decide⟩ : ℚ) (⟨162267,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n896_0_0v (by simp) n896_0_0t7
private theorem n896_0_0j8 : SpanFeatureComponent (atomOwner ⟨896,by decide⟩) 79 (⟨547469,1382400,by decide,by decide⟩ : ℚ) (⟨162267,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n896_0_0v (by simp) n896_0_0t8
private theorem n896_0_0j9 : SpanFeatureComponent (atomOwner ⟨896,by decide⟩) 79 (⟨547469,1382400,by decide,by decide⟩ : ℚ) (⟨162267,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n896_0_0v (by simp) n896_0_0t9
private theorem n896_0_0j4 : SpanFeatureComponent (atomOwner ⟨896,by decide⟩) 79 (⟨547469,1382400,by decide,by decide⟩ : ℚ) (⟨162267,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue896_valid endpointValue897_valid endpointPass896_4
private theorem n896_0_0j10 : SpanFeatureComponent (atomOwner ⟨896,by decide⟩) 79 (⟨547469,1382400,by decide,by decide⟩ : ℚ) (⟨162267,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue896_valid endpointValue897_valid endpointPass896_10
theorem atomReplay896 : Numerics.SpanFeatureBounds (atomOwner ⟨896,by decide⟩) (atomSpan ⟨896,by decide⟩) (atomLeft ⟨896,by decide⟩) (atomRight ⟨896,by decide⟩) := by
  have hs : atomSpan ⟨896,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨896,by decide⟩ = (⟨547469,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨896,by decide⟩ = (⟨162267,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n896_0_0j0
  · exact n896_0_0j1
  · exact n896_0_0j2
  · exact n896_0_0j3
  · exact n896_0_0j4
  · exact n896_0_0j5
  · exact n896_0_0j6
  · exact n896_0_0j7
  · exact n896_0_0j8
  · exact n896_0_0j9
  · exact n896_0_0j10
private theorem n897_0_0j0 : SpanFeatureComponent (atomOwner ⟨897,by decide⟩) 79 (⟨162267,409600,by decide,by decide⟩ : ℚ) (⟨107,270,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n897_0_0v (by simp) n897_0_0t0
private theorem n897_0_0j1 : SpanFeatureComponent (atomOwner ⟨897,by decide⟩) 79 (⟨162267,409600,by decide,by decide⟩ : ℚ) (⟨107,270,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n897_0_0v (by simp) n897_0_0t1
private theorem n897_0_0j2 : SpanFeatureComponent (atomOwner ⟨897,by decide⟩) 79 (⟨162267,409600,by decide,by decide⟩ : ℚ) (⟨107,270,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n897_0_0v (by simp) n897_0_0t2
private theorem n897_0_0j3 : SpanFeatureComponent (atomOwner ⟨897,by decide⟩) 79 (⟨162267,409600,by decide,by decide⟩ : ℚ) (⟨107,270,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n897_0_0v (by simp) n897_0_0t3
private theorem n897_0_0j5 : SpanFeatureComponent (atomOwner ⟨897,by decide⟩) 79 (⟨162267,409600,by decide,by decide⟩ : ℚ) (⟨107,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n897_0_0v (by simp) n897_0_0t5
private theorem n897_0_0j6 : SpanFeatureComponent (atomOwner ⟨897,by decide⟩) 79 (⟨162267,409600,by decide,by decide⟩ : ℚ) (⟨107,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n897_0_0v (fun _ => activeSpan79) n897_0_0t6
private theorem n897_0_0j7 : SpanFeatureComponent (atomOwner ⟨897,by decide⟩) 79 (⟨162267,409600,by decide,by decide⟩ : ℚ) (⟨107,270,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n897_0_0v (by simp) n897_0_0t7
private theorem n897_0_0j8 : SpanFeatureComponent (atomOwner ⟨897,by decide⟩) 79 (⟨162267,409600,by decide,by decide⟩ : ℚ) (⟨107,270,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n897_0_0v (by simp) n897_0_0t8
private theorem n897_0_0j9 : SpanFeatureComponent (atomOwner ⟨897,by decide⟩) 79 (⟨162267,409600,by decide,by decide⟩ : ℚ) (⟨107,270,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n897_0_0v (by simp) n897_0_0t9
private theorem n897_0_0j4 : SpanFeatureComponent (atomOwner ⟨897,by decide⟩) 79 (⟨162267,409600,by decide,by decide⟩ : ℚ) (⟨107,270,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue897_valid endpointValue898_valid endpointPass897_4
private theorem n897_0_0j10 : SpanFeatureComponent (atomOwner ⟨897,by decide⟩) 79 (⟨162267,409600,by decide,by decide⟩ : ℚ) (⟨107,270,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue897_valid endpointValue898_valid endpointPass897_10
theorem atomReplay897 : Numerics.SpanFeatureBounds (atomOwner ⟨897,by decide⟩) (atomSpan ⟨897,by decide⟩) (atomLeft ⟨897,by decide⟩) (atomRight ⟨897,by decide⟩) := by
  have hs : atomSpan ⟨897,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨897,by decide⟩ = (⟨162267,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨897,by decide⟩ = (⟨107,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n897_0_0j0
  · exact n897_0_0j1
  · exact n897_0_0j2
  · exact n897_0_0j3
  · exact n897_0_0j4
  · exact n897_0_0j5
  · exact n897_0_0j6
  · exact n897_0_0j7
  · exact n897_0_0j8
  · exact n897_0_0j9
  · exact n897_0_0j10
private theorem n898_0_0j0 : SpanFeatureComponent (atomOwner ⟨898,by decide⟩) 79 (⟨107,270,by decide,by decide⟩ : ℚ) (⟨4384279,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n898_0_0v (by simp) n898_0_0t0
private theorem n898_0_0j1 : SpanFeatureComponent (atomOwner ⟨898,by decide⟩) 79 (⟨107,270,by decide,by decide⟩ : ℚ) (⟨4384279,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n898_0_0v (by simp) n898_0_0t1
private theorem n898_0_0j2 : SpanFeatureComponent (atomOwner ⟨898,by decide⟩) 79 (⟨107,270,by decide,by decide⟩ : ℚ) (⟨4384279,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n898_0_0v (by simp) n898_0_0t2
private theorem n898_0_0j3 : SpanFeatureComponent (atomOwner ⟨898,by decide⟩) 79 (⟨107,270,by decide,by decide⟩ : ℚ) (⟨4384279,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n898_0_0v (by simp) n898_0_0t3
private theorem n898_0_0j5 : SpanFeatureComponent (atomOwner ⟨898,by decide⟩) 79 (⟨107,270,by decide,by decide⟩ : ℚ) (⟨4384279,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n898_0_0v (by simp) n898_0_0t5
private theorem n898_0_0j6 : SpanFeatureComponent (atomOwner ⟨898,by decide⟩) 79 (⟨107,270,by decide,by decide⟩ : ℚ) (⟨4384279,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n898_0_0v (fun _ => activeSpan79) n898_0_0t6
private theorem n898_0_0j7 : SpanFeatureComponent (atomOwner ⟨898,by decide⟩) 79 (⟨107,270,by decide,by decide⟩ : ℚ) (⟨4384279,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n898_0_0v (by simp) n898_0_0t7
private theorem n898_0_0j8 : SpanFeatureComponent (atomOwner ⟨898,by decide⟩) 79 (⟨107,270,by decide,by decide⟩ : ℚ) (⟨4384279,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n898_0_0v (by simp) n898_0_0t8
private theorem n898_0_0j9 : SpanFeatureComponent (atomOwner ⟨898,by decide⟩) 79 (⟨107,270,by decide,by decide⟩ : ℚ) (⟨4384279,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n898_0_0v (by simp) n898_0_0t9
private theorem n898_0_0j4 : SpanFeatureComponent (atomOwner ⟨898,by decide⟩) 79 (⟨107,270,by decide,by decide⟩ : ℚ) (⟨4384279,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue898_valid endpointValue899_valid endpointPass898_4
private theorem n898_0_0j10 : SpanFeatureComponent (atomOwner ⟨898,by decide⟩) 79 (⟨107,270,by decide,by decide⟩ : ℚ) (⟨4384279,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue898_valid endpointValue899_valid endpointPass898_10
theorem atomReplay898 : Numerics.SpanFeatureBounds (atomOwner ⟨898,by decide⟩) (atomSpan ⟨898,by decide⟩) (atomLeft ⟨898,by decide⟩) (atomRight ⟨898,by decide⟩) := by
  have hs : atomSpan ⟨898,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨898,by decide⟩ = (⟨107,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨898,by decide⟩ = (⟨4384279,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n898_0_0j0
  · exact n898_0_0j1
  · exact n898_0_0j2
  · exact n898_0_0j3
  · exact n898_0_0j4
  · exact n898_0_0j5
  · exact n898_0_0j6
  · exact n898_0_0j7
  · exact n898_0_0j8
  · exact n898_0_0j9
  · exact n898_0_0j10
private theorem n899_0_0j0 : SpanFeatureComponent (atomOwner ⟨899,by decide⟩) 79 (⟨4384279,11059200,by decide,by decide⟩ : ℚ) (⟨4061,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n899_0_0v (by simp) n899_0_0t0
private theorem n899_0_0j1 : SpanFeatureComponent (atomOwner ⟨899,by decide⟩) 79 (⟨4384279,11059200,by decide,by decide⟩ : ℚ) (⟨4061,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n899_0_0v (by simp) n899_0_0t1
private theorem n899_0_0j2 : SpanFeatureComponent (atomOwner ⟨899,by decide⟩) 79 (⟨4384279,11059200,by decide,by decide⟩ : ℚ) (⟨4061,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n899_0_0v (by simp) n899_0_0t2
private theorem n899_0_0j3 : SpanFeatureComponent (atomOwner ⟨899,by decide⟩) 79 (⟨4384279,11059200,by decide,by decide⟩ : ℚ) (⟨4061,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n899_0_0v (by simp) n899_0_0t3
private theorem n899_0_0j5 : SpanFeatureComponent (atomOwner ⟨899,by decide⟩) 79 (⟨4384279,11059200,by decide,by decide⟩ : ℚ) (⟨4061,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n899_0_0v (by simp) n899_0_0t5
private theorem n899_0_0j6 : SpanFeatureComponent (atomOwner ⟨899,by decide⟩) 79 (⟨4384279,11059200,by decide,by decide⟩ : ℚ) (⟨4061,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n899_0_0v (fun _ => activeSpan79) n899_0_0t6
private theorem n899_0_0j7 : SpanFeatureComponent (atomOwner ⟨899,by decide⟩) 79 (⟨4384279,11059200,by decide,by decide⟩ : ℚ) (⟨4061,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n899_0_0v (by simp) n899_0_0t7
private theorem n899_0_0j8 : SpanFeatureComponent (atomOwner ⟨899,by decide⟩) 79 (⟨4384279,11059200,by decide,by decide⟩ : ℚ) (⟨4061,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n899_0_0v (by simp) n899_0_0t8
private theorem n899_0_0j9 : SpanFeatureComponent (atomOwner ⟨899,by decide⟩) 79 (⟨4384279,11059200,by decide,by decide⟩ : ℚ) (⟨4061,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n899_0_0v (by simp) n899_0_0t9
private theorem n899_0_0j4 : SpanFeatureComponent (atomOwner ⟨899,by decide⟩) 79 (⟨4384279,11059200,by decide,by decide⟩ : ℚ) (⟨4061,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue899_valid endpointValue900_valid endpointPass899_4
private theorem n899_0_0j10 : SpanFeatureComponent (atomOwner ⟨899,by decide⟩) 79 (⟨4384279,11059200,by decide,by decide⟩ : ℚ) (⟨4061,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue899_valid endpointValue900_valid endpointPass899_10
theorem atomReplay899 : Numerics.SpanFeatureBounds (atomOwner ⟨899,by decide⟩) (atomSpan ⟨899,by decide⟩) (atomLeft ⟨899,by decide⟩) (atomRight ⟨899,by decide⟩) := by
  have hs : atomSpan ⟨899,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨899,by decide⟩ = (⟨4384279,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨899,by decide⟩ = (⟨4061,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n899_0_0j0
  · exact n899_0_0j1
  · exact n899_0_0j2
  · exact n899_0_0j3
  · exact n899_0_0j4
  · exact n899_0_0j5
  · exact n899_0_0j6
  · exact n899_0_0j7
  · exact n899_0_0j8
  · exact n899_0_0j9
  · exact n899_0_0j10
private theorem n900_0_0j0 : SpanFeatureComponent (atomOwner ⟨900,by decide⟩) 79 (⟨4061,10240,by decide,by decide⟩ : ℚ) (⟨4387517,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n900_0_0v (by simp) n900_0_0t0
private theorem n900_0_0j1 : SpanFeatureComponent (atomOwner ⟨900,by decide⟩) 79 (⟨4061,10240,by decide,by decide⟩ : ℚ) (⟨4387517,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n900_0_0v (by simp) n900_0_0t1
private theorem n900_0_0j2 : SpanFeatureComponent (atomOwner ⟨900,by decide⟩) 79 (⟨4061,10240,by decide,by decide⟩ : ℚ) (⟨4387517,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n900_0_0v (by simp) n900_0_0t2
private theorem n900_0_0j3 : SpanFeatureComponent (atomOwner ⟨900,by decide⟩) 79 (⟨4061,10240,by decide,by decide⟩ : ℚ) (⟨4387517,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n900_0_0v (by simp) n900_0_0t3
private theorem n900_0_0j5 : SpanFeatureComponent (atomOwner ⟨900,by decide⟩) 79 (⟨4061,10240,by decide,by decide⟩ : ℚ) (⟨4387517,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n900_0_0v (by simp) n900_0_0t5
private theorem n900_0_0j6 : SpanFeatureComponent (atomOwner ⟨900,by decide⟩) 79 (⟨4061,10240,by decide,by decide⟩ : ℚ) (⟨4387517,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n900_0_0v (fun _ => activeSpan79) n900_0_0t6
private theorem n900_0_0j7 : SpanFeatureComponent (atomOwner ⟨900,by decide⟩) 79 (⟨4061,10240,by decide,by decide⟩ : ℚ) (⟨4387517,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n900_0_0v (by simp) n900_0_0t7
private theorem n900_0_0j8 : SpanFeatureComponent (atomOwner ⟨900,by decide⟩) 79 (⟨4061,10240,by decide,by decide⟩ : ℚ) (⟨4387517,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n900_0_0v (by simp) n900_0_0t8
private theorem n900_0_0j9 : SpanFeatureComponent (atomOwner ⟨900,by decide⟩) 79 (⟨4061,10240,by decide,by decide⟩ : ℚ) (⟨4387517,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n900_0_0v (by simp) n900_0_0t9
private theorem n900_0_0j4 : SpanFeatureComponent (atomOwner ⟨900,by decide⟩) 79 (⟨4061,10240,by decide,by decide⟩ : ℚ) (⟨4387517,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue900_valid endpointValue901_valid endpointPass900_4
private theorem n900_0_0j10 : SpanFeatureComponent (atomOwner ⟨900,by decide⟩) 79 (⟨4061,10240,by decide,by decide⟩ : ℚ) (⟨4387517,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue900_valid endpointValue901_valid endpointPass900_10
theorem atomReplay900 : Numerics.SpanFeatureBounds (atomOwner ⟨900,by decide⟩) (atomSpan ⟨900,by decide⟩) (atomLeft ⟨900,by decide⟩) (atomRight ⟨900,by decide⟩) := by
  have hs : atomSpan ⟨900,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨900,by decide⟩ = (⟨4061,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨900,by decide⟩ = (⟨4387517,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n900_0_0j0
  · exact n900_0_0j1
  · exact n900_0_0j2
  · exact n900_0_0j3
  · exact n900_0_0j4
  · exact n900_0_0j5
  · exact n900_0_0j6
  · exact n900_0_0j7
  · exact n900_0_0j8
  · exact n900_0_0j9
  · exact n900_0_0j10
private theorem n901_0_0j0 : SpanFeatureComponent (atomOwner ⟨901,by decide⟩) 79 (⟨4387517,11059200,by decide,by decide⟩ : ℚ) (⟨68581,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n901_0_0v (by simp) n901_0_0t0
private theorem n901_0_0j1 : SpanFeatureComponent (atomOwner ⟨901,by decide⟩) 79 (⟨4387517,11059200,by decide,by decide⟩ : ℚ) (⟨68581,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n901_0_0v (by simp) n901_0_0t1
private theorem n901_0_0j2 : SpanFeatureComponent (atomOwner ⟨901,by decide⟩) 79 (⟨4387517,11059200,by decide,by decide⟩ : ℚ) (⟨68581,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n901_0_0v (by simp) n901_0_0t2
private theorem n901_0_0j3 : SpanFeatureComponent (atomOwner ⟨901,by decide⟩) 79 (⟨4387517,11059200,by decide,by decide⟩ : ℚ) (⟨68581,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n901_0_0v (by simp) n901_0_0t3
private theorem n901_0_0j5 : SpanFeatureComponent (atomOwner ⟨901,by decide⟩) 79 (⟨4387517,11059200,by decide,by decide⟩ : ℚ) (⟨68581,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n901_0_0v (by simp) n901_0_0t5
private theorem n901_0_0j6 : SpanFeatureComponent (atomOwner ⟨901,by decide⟩) 79 (⟨4387517,11059200,by decide,by decide⟩ : ℚ) (⟨68581,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n901_0_0v (fun _ => activeSpan79) n901_0_0t6
private theorem n901_0_0j7 : SpanFeatureComponent (atomOwner ⟨901,by decide⟩) 79 (⟨4387517,11059200,by decide,by decide⟩ : ℚ) (⟨68581,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n901_0_0v (by simp) n901_0_0t7
private theorem n901_0_0j8 : SpanFeatureComponent (atomOwner ⟨901,by decide⟩) 79 (⟨4387517,11059200,by decide,by decide⟩ : ℚ) (⟨68581,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n901_0_0v (by simp) n901_0_0t8
private theorem n901_0_0j9 : SpanFeatureComponent (atomOwner ⟨901,by decide⟩) 79 (⟨4387517,11059200,by decide,by decide⟩ : ℚ) (⟨68581,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n901_0_0v (by simp) n901_0_0t9
private theorem n901_0_0j4 : SpanFeatureComponent (atomOwner ⟨901,by decide⟩) 79 (⟨4387517,11059200,by decide,by decide⟩ : ℚ) (⟨68581,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue901_valid endpointValue902_valid endpointPass901_4
private theorem n901_0_0j10 : SpanFeatureComponent (atomOwner ⟨901,by decide⟩) 79 (⟨4387517,11059200,by decide,by decide⟩ : ℚ) (⟨68581,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue901_valid endpointValue902_valid endpointPass901_10
theorem atomReplay901 : Numerics.SpanFeatureBounds (atomOwner ⟨901,by decide⟩) (atomSpan ⟨901,by decide⟩) (atomLeft ⟨901,by decide⟩) (atomRight ⟨901,by decide⟩) := by
  have hs : atomSpan ⟨901,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨901,by decide⟩ = (⟨4387517,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨901,by decide⟩ = (⟨68581,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n901_0_0j0
  · exact n901_0_0j1
  · exact n901_0_0j2
  · exact n901_0_0j3
  · exact n901_0_0j4
  · exact n901_0_0j5
  · exact n901_0_0j6
  · exact n901_0_0j7
  · exact n901_0_0j8
  · exact n901_0_0j9
  · exact n901_0_0j10
private theorem n902_0_0j0 : SpanFeatureComponent (atomOwner ⟨902,by decide⟩) 79 (⟨68581,172800,by decide,by decide⟩ : ℚ) (⟨6505,16384,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n902_0_0v (by simp) n902_0_0t0
private theorem n902_0_0j1 : SpanFeatureComponent (atomOwner ⟨902,by decide⟩) 79 (⟨68581,172800,by decide,by decide⟩ : ℚ) (⟨6505,16384,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n902_0_0v (by simp) n902_0_0t1
private theorem n902_0_0j2 : SpanFeatureComponent (atomOwner ⟨902,by decide⟩) 79 (⟨68581,172800,by decide,by decide⟩ : ℚ) (⟨6505,16384,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n902_0_0v (by simp) n902_0_0t2
private theorem n902_0_0j3 : SpanFeatureComponent (atomOwner ⟨902,by decide⟩) 79 (⟨68581,172800,by decide,by decide⟩ : ℚ) (⟨6505,16384,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n902_0_0v (by simp) n902_0_0t3
private theorem n902_0_0j5 : SpanFeatureComponent (atomOwner ⟨902,by decide⟩) 79 (⟨68581,172800,by decide,by decide⟩ : ℚ) (⟨6505,16384,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n902_0_0v (by simp) n902_0_0t5
private theorem n902_0_0j6 : SpanFeatureComponent (atomOwner ⟨902,by decide⟩) 79 (⟨68581,172800,by decide,by decide⟩ : ℚ) (⟨6505,16384,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n902_0_0v (fun _ => activeSpan79) n902_0_0t6
private theorem n902_0_0j7 : SpanFeatureComponent (atomOwner ⟨902,by decide⟩) 79 (⟨68581,172800,by decide,by decide⟩ : ℚ) (⟨6505,16384,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n902_0_0v (by simp) n902_0_0t7
private theorem n902_0_0j8 : SpanFeatureComponent (atomOwner ⟨902,by decide⟩) 79 (⟨68581,172800,by decide,by decide⟩ : ℚ) (⟨6505,16384,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n902_0_0v (by simp) n902_0_0t8
private theorem n902_0_0j9 : SpanFeatureComponent (atomOwner ⟨902,by decide⟩) 79 (⟨68581,172800,by decide,by decide⟩ : ℚ) (⟨6505,16384,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n902_0_0v (by simp) n902_0_0t9
private theorem n902_0_0j4 : SpanFeatureComponent (atomOwner ⟨902,by decide⟩) 79 (⟨68581,172800,by decide,by decide⟩ : ℚ) (⟨6505,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue902_valid endpointValue903_valid endpointPass902_4
private theorem n902_0_0j10 : SpanFeatureComponent (atomOwner ⟨902,by decide⟩) 79 (⟨68581,172800,by decide,by decide⟩ : ℚ) (⟨6505,16384,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue902_valid endpointValue903_valid endpointPass902_10
theorem atomReplay902 : Numerics.SpanFeatureBounds (atomOwner ⟨902,by decide⟩) (atomSpan ⟨902,by decide⟩) (atomLeft ⟨902,by decide⟩) (atomRight ⟨902,by decide⟩) := by
  have hs : atomSpan ⟨902,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨902,by decide⟩ = (⟨68581,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨902,by decide⟩ = (⟨6505,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n902_0_0j0
  · exact n902_0_0j1
  · exact n902_0_0j2
  · exact n902_0_0j3
  · exact n902_0_0j4
  · exact n902_0_0j5
  · exact n902_0_0j6
  · exact n902_0_0j7
  · exact n902_0_0j8
  · exact n902_0_0j9
  · exact n902_0_0j10
private theorem n903_0_0j0 : SpanFeatureComponent (atomOwner ⟨903,by decide⟩) 79 (⟨6505,16384,by decide,by decide⟩ : ℚ) (⟨549073,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n903_0_0v (by simp) n903_0_0t0
private theorem n903_0_0j1 : SpanFeatureComponent (atomOwner ⟨903,by decide⟩) 79 (⟨6505,16384,by decide,by decide⟩ : ℚ) (⟨549073,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n903_0_0v (by simp) n903_0_0t1
private theorem n903_0_0j2 : SpanFeatureComponent (atomOwner ⟨903,by decide⟩) 79 (⟨6505,16384,by decide,by decide⟩ : ℚ) (⟨549073,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n903_0_0v (by simp) n903_0_0t2
private theorem n903_0_0j3 : SpanFeatureComponent (atomOwner ⟨903,by decide⟩) 79 (⟨6505,16384,by decide,by decide⟩ : ℚ) (⟨549073,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n903_0_0v (by simp) n903_0_0t3
private theorem n903_0_0j5 : SpanFeatureComponent (atomOwner ⟨903,by decide⟩) 79 (⟨6505,16384,by decide,by decide⟩ : ℚ) (⟨549073,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n903_0_0v (by simp) n903_0_0t5
private theorem n903_0_0j6 : SpanFeatureComponent (atomOwner ⟨903,by decide⟩) 79 (⟨6505,16384,by decide,by decide⟩ : ℚ) (⟨549073,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n903_0_0v (fun _ => activeSpan79) n903_0_0t6
private theorem n903_0_0j7 : SpanFeatureComponent (atomOwner ⟨903,by decide⟩) 79 (⟨6505,16384,by decide,by decide⟩ : ℚ) (⟨549073,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n903_0_0v (by simp) n903_0_0t7
private theorem n903_0_0j8 : SpanFeatureComponent (atomOwner ⟨903,by decide⟩) 79 (⟨6505,16384,by decide,by decide⟩ : ℚ) (⟨549073,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n903_0_0v (by simp) n903_0_0t8
private theorem n903_0_0j9 : SpanFeatureComponent (atomOwner ⟨903,by decide⟩) 79 (⟨6505,16384,by decide,by decide⟩ : ℚ) (⟨549073,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n903_0_0v (by simp) n903_0_0t9
private theorem n903_0_0j4 : SpanFeatureComponent (atomOwner ⟨903,by decide⟩) 79 (⟨6505,16384,by decide,by decide⟩ : ℚ) (⟨549073,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue903_valid endpointValue904_valid endpointPass903_4
private theorem n903_0_0j10 : SpanFeatureComponent (atomOwner ⟨903,by decide⟩) 79 (⟨6505,16384,by decide,by decide⟩ : ℚ) (⟨549073,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue903_valid endpointValue904_valid endpointPass903_10
theorem atomReplay903 : Numerics.SpanFeatureBounds (atomOwner ⟨903,by decide⟩) (atomSpan ⟨903,by decide⟩) (atomLeft ⟨903,by decide⟩) (atomRight ⟨903,by decide⟩) := by
  have hs : atomSpan ⟨903,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨903,by decide⟩ = (⟨6505,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨903,by decide⟩ = (⟨549073,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n903_0_0j0
  · exact n903_0_0j1
  · exact n903_0_0j2
  · exact n903_0_0j3
  · exact n903_0_0j4
  · exact n903_0_0j5
  · exact n903_0_0j6
  · exact n903_0_0j7
  · exact n903_0_0j8
  · exact n903_0_0j9
  · exact n903_0_0j10
private theorem n904_0_0j0 : SpanFeatureComponent (atomOwner ⟨904,by decide⟩) 79 (⟨549073,1382400,by decide,by decide⟩ : ℚ) (⟨878861,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n904_0_0v (by simp) n904_0_0t0
private theorem n904_0_0j1 : SpanFeatureComponent (atomOwner ⟨904,by decide⟩) 79 (⟨549073,1382400,by decide,by decide⟩ : ℚ) (⟨878861,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n904_0_0v (by simp) n904_0_0t1
private theorem n904_0_0j2 : SpanFeatureComponent (atomOwner ⟨904,by decide⟩) 79 (⟨549073,1382400,by decide,by decide⟩ : ℚ) (⟨878861,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n904_0_0v (by simp) n904_0_0t2
private theorem n904_0_0j3 : SpanFeatureComponent (atomOwner ⟨904,by decide⟩) 79 (⟨549073,1382400,by decide,by decide⟩ : ℚ) (⟨878861,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n904_0_0v (by simp) n904_0_0t3
private theorem n904_0_0j5 : SpanFeatureComponent (atomOwner ⟨904,by decide⟩) 79 (⟨549073,1382400,by decide,by decide⟩ : ℚ) (⟨878861,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n904_0_0v (by simp) n904_0_0t5
private theorem n904_0_0j6 : SpanFeatureComponent (atomOwner ⟨904,by decide⟩) 79 (⟨549073,1382400,by decide,by decide⟩ : ℚ) (⟨878861,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n904_0_0v (fun _ => activeSpan79) n904_0_0t6
private theorem n904_0_0j7 : SpanFeatureComponent (atomOwner ⟨904,by decide⟩) 79 (⟨549073,1382400,by decide,by decide⟩ : ℚ) (⟨878861,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n904_0_0v (by simp) n904_0_0t7
private theorem n904_0_0j8 : SpanFeatureComponent (atomOwner ⟨904,by decide⟩) 79 (⟨549073,1382400,by decide,by decide⟩ : ℚ) (⟨878861,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n904_0_0v (by simp) n904_0_0t8
private theorem n904_0_0j9 : SpanFeatureComponent (atomOwner ⟨904,by decide⟩) 79 (⟨549073,1382400,by decide,by decide⟩ : ℚ) (⟨878861,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n904_0_0v (by simp) n904_0_0t9
private theorem n904_0_0j4 : SpanFeatureComponent (atomOwner ⟨904,by decide⟩) 79 (⟨549073,1382400,by decide,by decide⟩ : ℚ) (⟨878861,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue904_valid endpointValue905_valid endpointPass904_4
private theorem n904_0_0j10 : SpanFeatureComponent (atomOwner ⟨904,by decide⟩) 79 (⟨549073,1382400,by decide,by decide⟩ : ℚ) (⟨878861,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue904_valid endpointValue905_valid endpointPass904_10
theorem atomReplay904 : Numerics.SpanFeatureBounds (atomOwner ⟨904,by decide⟩) (atomSpan ⟨904,by decide⟩) (atomLeft ⟨904,by decide⟩) (atomRight ⟨904,by decide⟩) := by
  have hs : atomSpan ⟨904,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨904,by decide⟩ = (⟨549073,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨904,by decide⟩ = (⟨878861,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n904_0_0j0
  · exact n904_0_0j1
  · exact n904_0_0j2
  · exact n904_0_0j3
  · exact n904_0_0j4
  · exact n904_0_0j5
  · exact n904_0_0j6
  · exact n904_0_0j7
  · exact n904_0_0j8
  · exact n904_0_0j9
  · exact n904_0_0j10
private theorem n905_0_0j0 : SpanFeatureComponent (atomOwner ⟨905,by decide⟩) 79 (⟨878861,2211840,by decide,by decide⟩ : ℚ) (⟨7032269,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n905_0_0v (by simp) n905_0_0t0
private theorem n905_0_0j1 : SpanFeatureComponent (atomOwner ⟨905,by decide⟩) 79 (⟨878861,2211840,by decide,by decide⟩ : ℚ) (⟨7032269,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n905_0_0v (by simp) n905_0_0t1
private theorem n905_0_0j2 : SpanFeatureComponent (atomOwner ⟨905,by decide⟩) 79 (⟨878861,2211840,by decide,by decide⟩ : ℚ) (⟨7032269,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n905_0_0v (by simp) n905_0_0t2
private theorem n905_0_0j3 : SpanFeatureComponent (atomOwner ⟨905,by decide⟩) 79 (⟨878861,2211840,by decide,by decide⟩ : ℚ) (⟨7032269,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n905_0_0v (by simp) n905_0_0t3
private theorem n905_0_0j5 : SpanFeatureComponent (atomOwner ⟨905,by decide⟩) 79 (⟨878861,2211840,by decide,by decide⟩ : ℚ) (⟨7032269,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n905_0_0v (by simp) n905_0_0t5
private theorem n905_0_0j6 : SpanFeatureComponent (atomOwner ⟨905,by decide⟩) 79 (⟨878861,2211840,by decide,by decide⟩ : ℚ) (⟨7032269,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n905_0_0v (fun _ => activeSpan79) n905_0_0t6
private theorem n905_0_0j7 : SpanFeatureComponent (atomOwner ⟨905,by decide⟩) 79 (⟨878861,2211840,by decide,by decide⟩ : ℚ) (⟨7032269,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n905_0_0v (by simp) n905_0_0t7
private theorem n905_0_0j8 : SpanFeatureComponent (atomOwner ⟨905,by decide⟩) 79 (⟨878861,2211840,by decide,by decide⟩ : ℚ) (⟨7032269,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n905_0_0v (by simp) n905_0_0t8
private theorem n905_0_0j9 : SpanFeatureComponent (atomOwner ⟨905,by decide⟩) 79 (⟨878861,2211840,by decide,by decide⟩ : ℚ) (⟨7032269,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n905_0_0v (by simp) n905_0_0t9
private theorem n905_0_0j4 : SpanFeatureComponent (atomOwner ⟨905,by decide⟩) 79 (⟨878861,2211840,by decide,by decide⟩ : ℚ) (⟨7032269,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue905_valid endpointValue906_valid endpointPass905_4
private theorem n905_0_0j10 : SpanFeatureComponent (atomOwner ⟨905,by decide⟩) 79 (⟨878861,2211840,by decide,by decide⟩ : ℚ) (⟨7032269,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue905_valid endpointValue906_valid endpointPass905_10
theorem atomReplay905 : Numerics.SpanFeatureBounds (atomOwner ⟨905,by decide⟩) (atomSpan ⟨905,by decide⟩) (atomLeft ⟨905,by decide⟩) (atomRight ⟨905,by decide⟩) := by
  have hs : atomSpan ⟨905,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨905,by decide⟩ = (⟨878861,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨905,by decide⟩ = (⟨7032269,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n905_0_0j0
  · exact n905_0_0j1
  · exact n905_0_0j2
  · exact n905_0_0j3
  · exact n905_0_0j4
  · exact n905_0_0j5
  · exact n905_0_0j6
  · exact n905_0_0j7
  · exact n905_0_0j8
  · exact n905_0_0j9
  · exact n905_0_0j10
private theorem n906_0_0j0 : SpanFeatureComponent (atomOwner ⟨906,by decide⟩) 79 (⟨7032269,17694720,by decide,by decide⟩ : ℚ) (⟨159,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n906_0_0v (by simp) n906_0_0t0
private theorem n906_0_0j1 : SpanFeatureComponent (atomOwner ⟨906,by decide⟩) 79 (⟨7032269,17694720,by decide,by decide⟩ : ℚ) (⟨159,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n906_0_0v (by simp) n906_0_0t1
private theorem n906_0_0j2 : SpanFeatureComponent (atomOwner ⟨906,by decide⟩) 79 (⟨7032269,17694720,by decide,by decide⟩ : ℚ) (⟨159,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n906_0_0v (by simp) n906_0_0t2
private theorem n906_0_0j3 : SpanFeatureComponent (atomOwner ⟨906,by decide⟩) 79 (⟨7032269,17694720,by decide,by decide⟩ : ℚ) (⟨159,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n906_0_0v (by simp) n906_0_0t3
private theorem n906_0_0j5 : SpanFeatureComponent (atomOwner ⟨906,by decide⟩) 79 (⟨7032269,17694720,by decide,by decide⟩ : ℚ) (⟨159,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n906_0_0v (by simp) n906_0_0t5
private theorem n906_0_0j6 : SpanFeatureComponent (atomOwner ⟨906,by decide⟩) 79 (⟨7032269,17694720,by decide,by decide⟩ : ℚ) (⟨159,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n906_0_0v (fun _ => activeSpan79) n906_0_0t6
private theorem n906_0_0j7 : SpanFeatureComponent (atomOwner ⟨906,by decide⟩) 79 (⟨7032269,17694720,by decide,by decide⟩ : ℚ) (⟨159,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n906_0_0v (by simp) n906_0_0t7
private theorem n906_0_0j8 : SpanFeatureComponent (atomOwner ⟨906,by decide⟩) 79 (⟨7032269,17694720,by decide,by decide⟩ : ℚ) (⟨159,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n906_0_0v (by simp) n906_0_0t8
private theorem n906_0_0j9 : SpanFeatureComponent (atomOwner ⟨906,by decide⟩) 79 (⟨7032269,17694720,by decide,by decide⟩ : ℚ) (⟨159,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n906_0_0v (by simp) n906_0_0t9
private theorem n906_0_0j4 : SpanFeatureComponent (atomOwner ⟨906,by decide⟩) 79 (⟨7032269,17694720,by decide,by decide⟩ : ℚ) (⟨159,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue906_valid endpointValue907_valid endpointPass906_4
private theorem n906_0_0j10 : SpanFeatureComponent (atomOwner ⟨906,by decide⟩) 79 (⟨7032269,17694720,by decide,by decide⟩ : ℚ) (⟨159,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue906_valid endpointValue907_valid endpointPass906_10
theorem atomReplay906 : Numerics.SpanFeatureBounds (atomOwner ⟨906,by decide⟩) (atomSpan ⟨906,by decide⟩) (atomLeft ⟨906,by decide⟩) (atomRight ⟨906,by decide⟩) := by
  have hs : atomSpan ⟨906,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨906,by decide⟩ = (⟨7032269,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨906,by decide⟩ = (⟨159,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n906_0_0j0
  · exact n906_0_0j1
  · exact n906_0_0j2
  · exact n906_0_0j3
  · exact n906_0_0j4
  · exact n906_0_0j5
  · exact n906_0_0j6
  · exact n906_0_0j7
  · exact n906_0_0j8
  · exact n906_0_0j9
  · exact n906_0_0j10
private theorem n907_0_0j0 : SpanFeatureComponent (atomOwner ⟨907,by decide⟩) 79 (⟨159,400,by decide,by decide⟩ : ℚ) (⟨35175167,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n907_0_0v (by simp) n907_0_0t0
private theorem n907_0_0j1 : SpanFeatureComponent (atomOwner ⟨907,by decide⟩) 79 (⟨159,400,by decide,by decide⟩ : ℚ) (⟨35175167,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n907_0_0v (by simp) n907_0_0t1
private theorem n907_0_0j2 : SpanFeatureComponent (atomOwner ⟨907,by decide⟩) 79 (⟨159,400,by decide,by decide⟩ : ℚ) (⟨35175167,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n907_0_0v (by simp) n907_0_0t2
private theorem n907_0_0j3 : SpanFeatureComponent (atomOwner ⟨907,by decide⟩) 79 (⟨159,400,by decide,by decide⟩ : ℚ) (⟨35175167,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n907_0_0v (by simp) n907_0_0t3
private theorem n907_0_0j5 : SpanFeatureComponent (atomOwner ⟨907,by decide⟩) 79 (⟨159,400,by decide,by decide⟩ : ℚ) (⟨35175167,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n907_0_0v (by simp) n907_0_0t5
private theorem n907_0_0j6 : SpanFeatureComponent (atomOwner ⟨907,by decide⟩) 79 (⟨159,400,by decide,by decide⟩ : ℚ) (⟨35175167,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n907_0_0v (fun _ => activeSpan79) n907_0_0t6
private theorem n907_0_0j7 : SpanFeatureComponent (atomOwner ⟨907,by decide⟩) 79 (⟨159,400,by decide,by decide⟩ : ℚ) (⟨35175167,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n907_0_0v (by simp) n907_0_0t7
private theorem n907_0_0j8 : SpanFeatureComponent (atomOwner ⟨907,by decide⟩) 79 (⟨159,400,by decide,by decide⟩ : ℚ) (⟨35175167,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n907_0_0v (by simp) n907_0_0t8
private theorem n907_0_0j9 : SpanFeatureComponent (atomOwner ⟨907,by decide⟩) 79 (⟨159,400,by decide,by decide⟩ : ℚ) (⟨35175167,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n907_0_0v (by simp) n907_0_0t9
private theorem n907_0_0j4 : SpanFeatureComponent (atomOwner ⟨907,by decide⟩) 79 (⟨159,400,by decide,by decide⟩ : ℚ) (⟨35175167,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue907_valid endpointValue908_valid endpointPass907_4
private theorem n907_0_0j10 : SpanFeatureComponent (atomOwner ⟨907,by decide⟩) 79 (⟨159,400,by decide,by decide⟩ : ℚ) (⟨35175167,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue907_valid endpointValue908_valid endpointPass907_10
theorem atomReplay907 : Numerics.SpanFeatureBounds (atomOwner ⟨907,by decide⟩) (atomSpan ⟨907,by decide⟩) (atomLeft ⟨907,by decide⟩) (atomRight ⟨907,by decide⟩) := by
  have hs : atomSpan ⟨907,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨907,by decide⟩ = (⟨159,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨907,by decide⟩ = (⟨35175167,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n907_0_0j0
  · exact n907_0_0j1
  · exact n907_0_0j2
  · exact n907_0_0j3
  · exact n907_0_0j4
  · exact n907_0_0j5
  · exact n907_0_0j6
  · exact n907_0_0j7
  · exact n907_0_0j8
  · exact n907_0_0j9
  · exact n907_0_0j10
private theorem n908_0_0j0 : SpanFeatureComponent (atomOwner ⟨908,by decide⟩) 79 (⟨35175167,88473600,by decide,by decide⟩ : ℚ) (⟨4397759,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n908_0_0v (by simp) n908_0_0t0
private theorem n908_0_0j1 : SpanFeatureComponent (atomOwner ⟨908,by decide⟩) 79 (⟨35175167,88473600,by decide,by decide⟩ : ℚ) (⟨4397759,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n908_0_0v (by simp) n908_0_0t1
private theorem n908_0_0j2 : SpanFeatureComponent (atomOwner ⟨908,by decide⟩) 79 (⟨35175167,88473600,by decide,by decide⟩ : ℚ) (⟨4397759,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n908_0_0v (by simp) n908_0_0t2
private theorem n908_0_0j3 : SpanFeatureComponent (atomOwner ⟨908,by decide⟩) 79 (⟨35175167,88473600,by decide,by decide⟩ : ℚ) (⟨4397759,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n908_0_0v (by simp) n908_0_0t3
private theorem n908_0_0j5 : SpanFeatureComponent (atomOwner ⟨908,by decide⟩) 79 (⟨35175167,88473600,by decide,by decide⟩ : ℚ) (⟨4397759,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n908_0_0v (by simp) n908_0_0t5
private theorem n908_0_0j6 : SpanFeatureComponent (atomOwner ⟨908,by decide⟩) 79 (⟨35175167,88473600,by decide,by decide⟩ : ℚ) (⟨4397759,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n908_0_0v (fun _ => activeSpan79) n908_0_0t6
private theorem n908_0_0j7 : SpanFeatureComponent (atomOwner ⟨908,by decide⟩) 79 (⟨35175167,88473600,by decide,by decide⟩ : ℚ) (⟨4397759,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n908_0_0v (by simp) n908_0_0t7
private theorem n908_0_0j8 : SpanFeatureComponent (atomOwner ⟨908,by decide⟩) 79 (⟨35175167,88473600,by decide,by decide⟩ : ℚ) (⟨4397759,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n908_0_0v (by simp) n908_0_0t8
private theorem n908_0_0j9 : SpanFeatureComponent (atomOwner ⟨908,by decide⟩) 79 (⟨35175167,88473600,by decide,by decide⟩ : ℚ) (⟨4397759,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n908_0_0v (by simp) n908_0_0t9
private theorem n908_0_0j4 : SpanFeatureComponent (atomOwner ⟨908,by decide⟩) 79 (⟨35175167,88473600,by decide,by decide⟩ : ℚ) (⟨4397759,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue908_valid endpointValue909_valid endpointPass908_4
private theorem n908_0_0j10 : SpanFeatureComponent (atomOwner ⟨908,by decide⟩) 79 (⟨35175167,88473600,by decide,by decide⟩ : ℚ) (⟨4397759,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue908_valid endpointValue909_valid endpointPass908_10
theorem atomReplay908 : Numerics.SpanFeatureBounds (atomOwner ⟨908,by decide⟩) (atomSpan ⟨908,by decide⟩) (atomLeft ⟨908,by decide⟩) (atomRight ⟨908,by decide⟩) := by
  have hs : atomSpan ⟨908,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨908,by decide⟩ = (⟨35175167,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨908,by decide⟩ = (⟨4397759,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n908_0_0j0
  · exact n908_0_0j1
  · exact n908_0_0j2
  · exact n908_0_0j3
  · exact n908_0_0j4
  · exact n908_0_0j5
  · exact n908_0_0j6
  · exact n908_0_0j7
  · exact n908_0_0j8
  · exact n908_0_0j9
  · exact n908_0_0j10
private theorem n909_0_0j0 : SpanFeatureComponent (atomOwner ⟨909,by decide⟩) 79 (⟨4397759,11059200,by decide,by decide⟩ : ℚ) (⟨260659,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n909_0_0v (by simp) n909_0_0t0
private theorem n909_0_0j1 : SpanFeatureComponent (atomOwner ⟨909,by decide⟩) 79 (⟨4397759,11059200,by decide,by decide⟩ : ℚ) (⟨260659,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n909_0_0v (by simp) n909_0_0t1
private theorem n909_0_0j2 : SpanFeatureComponent (atomOwner ⟨909,by decide⟩) 79 (⟨4397759,11059200,by decide,by decide⟩ : ℚ) (⟨260659,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n909_0_0v (by simp) n909_0_0t2
private theorem n909_0_0j3 : SpanFeatureComponent (atomOwner ⟨909,by decide⟩) 79 (⟨4397759,11059200,by decide,by decide⟩ : ℚ) (⟨260659,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n909_0_0v (by simp) n909_0_0t3
private theorem n909_0_0j5 : SpanFeatureComponent (atomOwner ⟨909,by decide⟩) 79 (⟨4397759,11059200,by decide,by decide⟩ : ℚ) (⟨260659,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n909_0_0v (by simp) n909_0_0t5
private theorem n909_0_0j6 : SpanFeatureComponent (atomOwner ⟨909,by decide⟩) 79 (⟨4397759,11059200,by decide,by decide⟩ : ℚ) (⟨260659,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n909_0_0v (fun _ => activeSpan79) n909_0_0t6
private theorem n909_0_0j7 : SpanFeatureComponent (atomOwner ⟨909,by decide⟩) 79 (⟨4397759,11059200,by decide,by decide⟩ : ℚ) (⟨260659,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n909_0_0v (by simp) n909_0_0t7
private theorem n909_0_0j8 : SpanFeatureComponent (atomOwner ⟨909,by decide⟩) 79 (⟨4397759,11059200,by decide,by decide⟩ : ℚ) (⟨260659,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n909_0_0v (by simp) n909_0_0t8
private theorem n909_0_0j9 : SpanFeatureComponent (atomOwner ⟨909,by decide⟩) 79 (⟨4397759,11059200,by decide,by decide⟩ : ℚ) (⟨260659,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n909_0_0v (by simp) n909_0_0t9
private theorem n909_0_0j4 : SpanFeatureComponent (atomOwner ⟨909,by decide⟩) 79 (⟨4397759,11059200,by decide,by decide⟩ : ℚ) (⟨260659,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue909_valid endpointValue910_valid endpointPass909_4
private theorem n909_0_0j10 : SpanFeatureComponent (atomOwner ⟨909,by decide⟩) 79 (⟨4397759,11059200,by decide,by decide⟩ : ℚ) (⟨260659,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue909_valid endpointValue910_valid endpointPass909_10
theorem atomReplay909 : Numerics.SpanFeatureBounds (atomOwner ⟨909,by decide⟩) (atomSpan ⟨909,by decide⟩) (atomLeft ⟨909,by decide⟩) (atomRight ⟨909,by decide⟩) := by
  have hs : atomSpan ⟨909,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨909,by decide⟩ = (⟨4397759,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨909,by decide⟩ = (⟨260659,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n909_0_0j0
  · exact n909_0_0j1
  · exact n909_0_0j2
  · exact n909_0_0j3
  · exact n909_0_0j4
  · exact n909_0_0j5
  · exact n909_0_0j6
  · exact n909_0_0j7
  · exact n909_0_0j8
  · exact n909_0_0j9
  · exact n909_0_0j10
private theorem n910_0_0j0 : SpanFeatureComponent (atomOwner ⟨910,by decide⟩) 79 (⟨260659,655360,by decide,by decide⟩ : ℚ) (⟨109987,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n910_0_0v (by simp) n910_0_0t0
private theorem n910_0_0j1 : SpanFeatureComponent (atomOwner ⟨910,by decide⟩) 79 (⟨260659,655360,by decide,by decide⟩ : ℚ) (⟨109987,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n910_0_0v (by simp) n910_0_0t1
private theorem n910_0_0j2 : SpanFeatureComponent (atomOwner ⟨910,by decide⟩) 79 (⟨260659,655360,by decide,by decide⟩ : ℚ) (⟨109987,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n910_0_0v (by simp) n910_0_0t2
private theorem n910_0_0j3 : SpanFeatureComponent (atomOwner ⟨910,by decide⟩) 79 (⟨260659,655360,by decide,by decide⟩ : ℚ) (⟨109987,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n910_0_0v (by simp) n910_0_0t3
private theorem n910_0_0j5 : SpanFeatureComponent (atomOwner ⟨910,by decide⟩) 79 (⟨260659,655360,by decide,by decide⟩ : ℚ) (⟨109987,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n910_0_0v (by simp) n910_0_0t5
private theorem n910_0_0j6 : SpanFeatureComponent (atomOwner ⟨910,by decide⟩) 79 (⟨260659,655360,by decide,by decide⟩ : ℚ) (⟨109987,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n910_0_0v (fun _ => activeSpan79) n910_0_0t6
private theorem n910_0_0j7 : SpanFeatureComponent (atomOwner ⟨910,by decide⟩) 79 (⟨260659,655360,by decide,by decide⟩ : ℚ) (⟨109987,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n910_0_0v (by simp) n910_0_0t7
private theorem n910_0_0j8 : SpanFeatureComponent (atomOwner ⟨910,by decide⟩) 79 (⟨260659,655360,by decide,by decide⟩ : ℚ) (⟨109987,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n910_0_0v (by simp) n910_0_0t8
private theorem n910_0_0j9 : SpanFeatureComponent (atomOwner ⟨910,by decide⟩) 79 (⟨260659,655360,by decide,by decide⟩ : ℚ) (⟨109987,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n910_0_0v (by simp) n910_0_0t9
private theorem n910_0_0j4 : SpanFeatureComponent (atomOwner ⟨910,by decide⟩) 79 (⟨260659,655360,by decide,by decide⟩ : ℚ) (⟨109987,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue910_valid endpointValue911_valid endpointPass910_4
private theorem n910_0_0j10 : SpanFeatureComponent (atomOwner ⟨910,by decide⟩) 79 (⟨260659,655360,by decide,by decide⟩ : ℚ) (⟨109987,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue910_valid endpointValue911_valid endpointPass910_10
theorem atomReplay910 : Numerics.SpanFeatureBounds (atomOwner ⟨910,by decide⟩) (atomSpan ⟨910,by decide⟩) (atomLeft ⟨910,by decide⟩) (atomRight ⟨910,by decide⟩) := by
  have hs : atomSpan ⟨910,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨910,by decide⟩ = (⟨260659,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨910,by decide⟩ = (⟨109987,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n910_0_0j0
  · exact n910_0_0j1
  · exact n910_0_0j2
  · exact n910_0_0j3
  · exact n910_0_0j4
  · exact n910_0_0j5
  · exact n910_0_0j6
  · exact n910_0_0j7
  · exact n910_0_0j8
  · exact n910_0_0j9
  · exact n910_0_0j10
private theorem n911_0_0j0 : SpanFeatureComponent (atomOwner ⟨911,by decide⟩) 79 (⟨109987,276480,by decide,by decide⟩ : ℚ) (⟨35202691,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n911_0_0v (by simp) n911_0_0t0
private theorem n911_0_0j1 : SpanFeatureComponent (atomOwner ⟨911,by decide⟩) 79 (⟨109987,276480,by decide,by decide⟩ : ℚ) (⟨35202691,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n911_0_0v (by simp) n911_0_0t1
private theorem n911_0_0j2 : SpanFeatureComponent (atomOwner ⟨911,by decide⟩) 79 (⟨109987,276480,by decide,by decide⟩ : ℚ) (⟨35202691,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n911_0_0v (by simp) n911_0_0t2
private theorem n911_0_0j3 : SpanFeatureComponent (atomOwner ⟨911,by decide⟩) 79 (⟨109987,276480,by decide,by decide⟩ : ℚ) (⟨35202691,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n911_0_0v (by simp) n911_0_0t3
private theorem n911_0_0j5 : SpanFeatureComponent (atomOwner ⟨911,by decide⟩) 79 (⟨109987,276480,by decide,by decide⟩ : ℚ) (⟨35202691,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n911_0_0v (by simp) n911_0_0t5
private theorem n911_0_0j6 : SpanFeatureComponent (atomOwner ⟨911,by decide⟩) 79 (⟨109987,276480,by decide,by decide⟩ : ℚ) (⟨35202691,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n911_0_0v (fun _ => activeSpan79) n911_0_0t6
private theorem n911_0_0j7 : SpanFeatureComponent (atomOwner ⟨911,by decide⟩) 79 (⟨109987,276480,by decide,by decide⟩ : ℚ) (⟨35202691,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n911_0_0v (by simp) n911_0_0t7
private theorem n911_0_0j8 : SpanFeatureComponent (atomOwner ⟨911,by decide⟩) 79 (⟨109987,276480,by decide,by decide⟩ : ℚ) (⟨35202691,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n911_0_0v (by simp) n911_0_0t8
private theorem n911_0_0j9 : SpanFeatureComponent (atomOwner ⟨911,by decide⟩) 79 (⟨109987,276480,by decide,by decide⟩ : ℚ) (⟨35202691,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n911_0_0v (by simp) n911_0_0t9
private theorem n911_0_0j4 : SpanFeatureComponent (atomOwner ⟨911,by decide⟩) 79 (⟨109987,276480,by decide,by decide⟩ : ℚ) (⟨35202691,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue911_valid endpointValue912_valid endpointPass911_4
private theorem n911_0_0j10 : SpanFeatureComponent (atomOwner ⟨911,by decide⟩) 79 (⟨109987,276480,by decide,by decide⟩ : ℚ) (⟨35202691,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue911_valid endpointValue912_valid endpointPass911_10
theorem atomReplay911 : Numerics.SpanFeatureBounds (atomOwner ⟨911,by decide⟩) (atomSpan ⟨911,by decide⟩) (atomLeft ⟨911,by decide⟩) (atomRight ⟨911,by decide⟩) := by
  have hs : atomSpan ⟨911,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨911,by decide⟩ = (⟨109987,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨911,by decide⟩ = (⟨35202691,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n911_0_0j0
  · exact n911_0_0j1
  · exact n911_0_0j2
  · exact n911_0_0j3
  · exact n911_0_0j4
  · exact n911_0_0j5
  · exact n911_0_0j6
  · exact n911_0_0j7
  · exact n911_0_0j8
  · exact n911_0_0j9
  · exact n911_0_0j10
private theorem n912_0_0j0 : SpanFeatureComponent (atomOwner ⟨912,by decide⟩) 79 (⟨35202691,88473600,by decide,by decide⟩ : ℚ) (⟨163007,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n912_0_0v (by simp) n912_0_0t0
private theorem n912_0_0j1 : SpanFeatureComponent (atomOwner ⟨912,by decide⟩) 79 (⟨35202691,88473600,by decide,by decide⟩ : ℚ) (⟨163007,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n912_0_0v (by simp) n912_0_0t1
private theorem n912_0_0j2 : SpanFeatureComponent (atomOwner ⟨912,by decide⟩) 79 (⟨35202691,88473600,by decide,by decide⟩ : ℚ) (⟨163007,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n912_0_0v (by simp) n912_0_0t2
private theorem n912_0_0j3 : SpanFeatureComponent (atomOwner ⟨912,by decide⟩) 79 (⟨35202691,88473600,by decide,by decide⟩ : ℚ) (⟨163007,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n912_0_0v (by simp) n912_0_0t3
private theorem n912_0_0j5 : SpanFeatureComponent (atomOwner ⟨912,by decide⟩) 79 (⟨35202691,88473600,by decide,by decide⟩ : ℚ) (⟨163007,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n912_0_0v (by simp) n912_0_0t5
private theorem n912_0_0j6 : SpanFeatureComponent (atomOwner ⟨912,by decide⟩) 79 (⟨35202691,88473600,by decide,by decide⟩ : ℚ) (⟨163007,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n912_0_0v (fun _ => activeSpan79) n912_0_0t6
private theorem n912_0_0j7 : SpanFeatureComponent (atomOwner ⟨912,by decide⟩) 79 (⟨35202691,88473600,by decide,by decide⟩ : ℚ) (⟨163007,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n912_0_0v (by simp) n912_0_0t7
private theorem n912_0_0j8 : SpanFeatureComponent (atomOwner ⟨912,by decide⟩) 79 (⟨35202691,88473600,by decide,by decide⟩ : ℚ) (⟨163007,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n912_0_0v (by simp) n912_0_0t8
private theorem n912_0_0j9 : SpanFeatureComponent (atomOwner ⟨912,by decide⟩) 79 (⟨35202691,88473600,by decide,by decide⟩ : ℚ) (⟨163007,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n912_0_0v (by simp) n912_0_0t9
private theorem n912_0_0j4 : SpanFeatureComponent (atomOwner ⟨912,by decide⟩) 79 (⟨35202691,88473600,by decide,by decide⟩ : ℚ) (⟨163007,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue912_valid endpointValue913_valid endpointPass912_4
private theorem n912_0_0j10 : SpanFeatureComponent (atomOwner ⟨912,by decide⟩) 79 (⟨35202691,88473600,by decide,by decide⟩ : ℚ) (⟨163007,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue912_valid endpointValue913_valid endpointPass912_10
theorem atomReplay912 : Numerics.SpanFeatureBounds (atomOwner ⟨912,by decide⟩) (atomSpan ⟨912,by decide⟩) (atomLeft ⟨912,by decide⟩) (atomRight ⟨912,by decide⟩) := by
  have hs : atomSpan ⟨912,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨912,by decide⟩ = (⟨35202691,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨912,by decide⟩ = (⟨163007,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n912_0_0j0
  · exact n912_0_0j1
  · exact n912_0_0j2
  · exact n912_0_0j3
  · exact n912_0_0j4
  · exact n912_0_0j5
  · exact n912_0_0j6
  · exact n912_0_0j7
  · exact n912_0_0j8
  · exact n912_0_0j9
  · exact n912_0_0j10
private theorem n913_0_0j0 : SpanFeatureComponent (atomOwner ⟨913,by decide⟩) 79 (⟨163007,409600,by decide,by decide⟩ : ℚ) (⟨35216297,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n913_0_0v (by simp) n913_0_0t0
private theorem n913_0_0j1 : SpanFeatureComponent (atomOwner ⟨913,by decide⟩) 79 (⟨163007,409600,by decide,by decide⟩ : ℚ) (⟨35216297,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n913_0_0v (by simp) n913_0_0t1
private theorem n913_0_0j2 : SpanFeatureComponent (atomOwner ⟨913,by decide⟩) 79 (⟨163007,409600,by decide,by decide⟩ : ℚ) (⟨35216297,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n913_0_0v (by simp) n913_0_0t2
private theorem n913_0_0j3 : SpanFeatureComponent (atomOwner ⟨913,by decide⟩) 79 (⟨163007,409600,by decide,by decide⟩ : ℚ) (⟨35216297,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n913_0_0v (by simp) n913_0_0t3
private theorem n913_0_0j5 : SpanFeatureComponent (atomOwner ⟨913,by decide⟩) 79 (⟨163007,409600,by decide,by decide⟩ : ℚ) (⟨35216297,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n913_0_0v (by simp) n913_0_0t5
private theorem n913_0_0j6 : SpanFeatureComponent (atomOwner ⟨913,by decide⟩) 79 (⟨163007,409600,by decide,by decide⟩ : ℚ) (⟨35216297,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n913_0_0v (fun _ => activeSpan79) n913_0_0t6
private theorem n913_0_0j7 : SpanFeatureComponent (atomOwner ⟨913,by decide⟩) 79 (⟨163007,409600,by decide,by decide⟩ : ℚ) (⟨35216297,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n913_0_0v (by simp) n913_0_0t7
private theorem n913_0_0j8 : SpanFeatureComponent (atomOwner ⟨913,by decide⟩) 79 (⟨163007,409600,by decide,by decide⟩ : ℚ) (⟨35216297,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n913_0_0v (by simp) n913_0_0t8
private theorem n913_0_0j9 : SpanFeatureComponent (atomOwner ⟨913,by decide⟩) 79 (⟨163007,409600,by decide,by decide⟩ : ℚ) (⟨35216297,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n913_0_0v (by simp) n913_0_0t9
private theorem n913_0_0j4 : SpanFeatureComponent (atomOwner ⟨913,by decide⟩) 79 (⟨163007,409600,by decide,by decide⟩ : ℚ) (⟨35216297,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue913_valid endpointValue914_valid endpointPass913_4
private theorem n913_0_0j10 : SpanFeatureComponent (atomOwner ⟨913,by decide⟩) 79 (⟨163007,409600,by decide,by decide⟩ : ℚ) (⟨35216297,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue913_valid endpointValue914_valid endpointPass913_10
theorem atomReplay913 : Numerics.SpanFeatureBounds (atomOwner ⟨913,by decide⟩) (atomSpan ⟨913,by decide⟩) (atomLeft ⟨913,by decide⟩) (atomRight ⟨913,by decide⟩) := by
  have hs : atomSpan ⟨913,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨913,by decide⟩ = (⟨163007,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨913,by decide⟩ = (⟨35216297,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n913_0_0j0
  · exact n913_0_0j1
  · exact n913_0_0j2
  · exact n913_0_0j3
  · exact n913_0_0j4
  · exact n913_0_0j5
  · exact n913_0_0j6
  · exact n913_0_0j7
  · exact n913_0_0j8
  · exact n913_0_0j9
  · exact n913_0_0j10
private theorem n914_0_0j0 : SpanFeatureComponent (atomOwner ⟨914,by decide⟩) 79 (⟨35216297,88473600,by decide,by decide⟩ : ℚ) (⟨13759,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n914_0_0v (by simp) n914_0_0t0
private theorem n914_0_0j1 : SpanFeatureComponent (atomOwner ⟨914,by decide⟩) 79 (⟨35216297,88473600,by decide,by decide⟩ : ℚ) (⟨13759,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n914_0_0v (by simp) n914_0_0t1
private theorem n914_0_0j2 : SpanFeatureComponent (atomOwner ⟨914,by decide⟩) 79 (⟨35216297,88473600,by decide,by decide⟩ : ℚ) (⟨13759,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n914_0_0v (by simp) n914_0_0t2
private theorem n914_0_0j3 : SpanFeatureComponent (atomOwner ⟨914,by decide⟩) 79 (⟨35216297,88473600,by decide,by decide⟩ : ℚ) (⟨13759,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n914_0_0v (by simp) n914_0_0t3
private theorem n914_0_0j5 : SpanFeatureComponent (atomOwner ⟨914,by decide⟩) 79 (⟨35216297,88473600,by decide,by decide⟩ : ℚ) (⟨13759,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n914_0_0v (by simp) n914_0_0t5
private theorem n914_0_0j6 : SpanFeatureComponent (atomOwner ⟨914,by decide⟩) 79 (⟨35216297,88473600,by decide,by decide⟩ : ℚ) (⟨13759,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n914_0_0v (fun _ => activeSpan79) n914_0_0t6
private theorem n914_0_0j7 : SpanFeatureComponent (atomOwner ⟨914,by decide⟩) 79 (⟨35216297,88473600,by decide,by decide⟩ : ℚ) (⟨13759,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n914_0_0v (by simp) n914_0_0t7
private theorem n914_0_0j8 : SpanFeatureComponent (atomOwner ⟨914,by decide⟩) 79 (⟨35216297,88473600,by decide,by decide⟩ : ℚ) (⟨13759,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n914_0_0v (by simp) n914_0_0t8
private theorem n914_0_0j9 : SpanFeatureComponent (atomOwner ⟨914,by decide⟩) 79 (⟨35216297,88473600,by decide,by decide⟩ : ℚ) (⟨13759,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n914_0_0v (by simp) n914_0_0t9
private theorem n914_0_0j4 : SpanFeatureComponent (atomOwner ⟨914,by decide⟩) 79 (⟨35216297,88473600,by decide,by decide⟩ : ℚ) (⟨13759,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue914_valid endpointValue915_valid endpointPass914_4
private theorem n914_0_0j10 : SpanFeatureComponent (atomOwner ⟨914,by decide⟩) 79 (⟨35216297,88473600,by decide,by decide⟩ : ℚ) (⟨13759,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue914_valid endpointValue915_valid endpointPass914_10
theorem atomReplay914 : Numerics.SpanFeatureBounds (atomOwner ⟨914,by decide⟩) (atomSpan ⟨914,by decide⟩) (atomLeft ⟨914,by decide⟩) (atomRight ⟨914,by decide⟩) := by
  have hs : atomSpan ⟨914,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨914,by decide⟩ = (⟨35216297,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨914,by decide⟩ = (⟨13759,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n914_0_0j0
  · exact n914_0_0j1
  · exact n914_0_0j2
  · exact n914_0_0j3
  · exact n914_0_0j4
  · exact n914_0_0j5
  · exact n914_0_0j6
  · exact n914_0_0j7
  · exact n914_0_0j8
  · exact n914_0_0j9
  · exact n914_0_0j10
private theorem n915_0_0j0 : SpanFeatureComponent (atomOwner ⟨915,by decide⟩) 79 (⟨13759,34560,by decide,by decide⟩ : ℚ) (⟨260961,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n915_0_0v (by simp) n915_0_0t0
private theorem n915_0_0j1 : SpanFeatureComponent (atomOwner ⟨915,by decide⟩) 79 (⟨13759,34560,by decide,by decide⟩ : ℚ) (⟨260961,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n915_0_0v (by simp) n915_0_0t1
private theorem n915_0_0j2 : SpanFeatureComponent (atomOwner ⟨915,by decide⟩) 79 (⟨13759,34560,by decide,by decide⟩ : ℚ) (⟨260961,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n915_0_0v (by simp) n915_0_0t2
private theorem n915_0_0j3 : SpanFeatureComponent (atomOwner ⟨915,by decide⟩) 79 (⟨13759,34560,by decide,by decide⟩ : ℚ) (⟨260961,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n915_0_0v (by simp) n915_0_0t3
private theorem n915_0_0j5 : SpanFeatureComponent (atomOwner ⟨915,by decide⟩) 79 (⟨13759,34560,by decide,by decide⟩ : ℚ) (⟨260961,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n915_0_0v (by simp) n915_0_0t5
private theorem n915_0_0j6 : SpanFeatureComponent (atomOwner ⟨915,by decide⟩) 79 (⟨13759,34560,by decide,by decide⟩ : ℚ) (⟨260961,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n915_0_0v (fun _ => activeSpan79) n915_0_0t6
private theorem n915_0_0j7 : SpanFeatureComponent (atomOwner ⟨915,by decide⟩) 79 (⟨13759,34560,by decide,by decide⟩ : ℚ) (⟨260961,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n915_0_0v (by simp) n915_0_0t7
private theorem n915_0_0j8 : SpanFeatureComponent (atomOwner ⟨915,by decide⟩) 79 (⟨13759,34560,by decide,by decide⟩ : ℚ) (⟨260961,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n915_0_0v (by simp) n915_0_0t8
private theorem n915_0_0j9 : SpanFeatureComponent (atomOwner ⟨915,by decide⟩) 79 (⟨13759,34560,by decide,by decide⟩ : ℚ) (⟨260961,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n915_0_0v (by simp) n915_0_0t9
private theorem n915_0_0j4 : SpanFeatureComponent (atomOwner ⟨915,by decide⟩) 79 (⟨13759,34560,by decide,by decide⟩ : ℚ) (⟨260961,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue915_valid endpointValue916_valid endpointPass915_4
private theorem n915_0_0j10 : SpanFeatureComponent (atomOwner ⟨915,by decide⟩) 79 (⟨13759,34560,by decide,by decide⟩ : ℚ) (⟨260961,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue915_valid endpointValue916_valid endpointPass915_10
theorem atomReplay915 : Numerics.SpanFeatureBounds (atomOwner ⟨915,by decide⟩) (atomSpan ⟨915,by decide⟩) (atomLeft ⟨915,by decide⟩) (atomRight ⟨915,by decide⟩) := by
  have hs : atomSpan ⟨915,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨915,by decide⟩ = (⟨13759,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨915,by decide⟩ = (⟨260961,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n915_0_0j0
  · exact n915_0_0j1
  · exact n915_0_0j2
  · exact n915_0_0j3
  · exact n915_0_0j4
  · exact n915_0_0j5
  · exact n915_0_0j6
  · exact n915_0_0j7
  · exact n915_0_0j8
  · exact n915_0_0j9
  · exact n915_0_0j10
private theorem n916_0_0j0 : SpanFeatureComponent (atomOwner ⟨916,by decide⟩) 79 (⟨260961,655360,by decide,by decide⟩ : ℚ) (⟨4404547,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n916_0_0v (by simp) n916_0_0t0
private theorem n916_0_0j1 : SpanFeatureComponent (atomOwner ⟨916,by decide⟩) 79 (⟨260961,655360,by decide,by decide⟩ : ℚ) (⟨4404547,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n916_0_0v (by simp) n916_0_0t1
private theorem n916_0_0j2 : SpanFeatureComponent (atomOwner ⟨916,by decide⟩) 79 (⟨260961,655360,by decide,by decide⟩ : ℚ) (⟨4404547,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n916_0_0v (by simp) n916_0_0t2
private theorem n916_0_0j3 : SpanFeatureComponent (atomOwner ⟨916,by decide⟩) 79 (⟨260961,655360,by decide,by decide⟩ : ℚ) (⟨4404547,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n916_0_0v (by simp) n916_0_0t3
private theorem n916_0_0j5 : SpanFeatureComponent (atomOwner ⟨916,by decide⟩) 79 (⟨260961,655360,by decide,by decide⟩ : ℚ) (⟨4404547,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n916_0_0v (by simp) n916_0_0t5
private theorem n916_0_0j6 : SpanFeatureComponent (atomOwner ⟨916,by decide⟩) 79 (⟨260961,655360,by decide,by decide⟩ : ℚ) (⟨4404547,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n916_0_0v (fun _ => activeSpan79) n916_0_0t6
private theorem n916_0_0j7 : SpanFeatureComponent (atomOwner ⟨916,by decide⟩) 79 (⟨260961,655360,by decide,by decide⟩ : ℚ) (⟨4404547,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n916_0_0v (by simp) n916_0_0t7
private theorem n916_0_0j8 : SpanFeatureComponent (atomOwner ⟨916,by decide⟩) 79 (⟨260961,655360,by decide,by decide⟩ : ℚ) (⟨4404547,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n916_0_0v (by simp) n916_0_0t8
private theorem n916_0_0j9 : SpanFeatureComponent (atomOwner ⟨916,by decide⟩) 79 (⟨260961,655360,by decide,by decide⟩ : ℚ) (⟨4404547,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n916_0_0v (by simp) n916_0_0t9
private theorem n916_0_0j4 : SpanFeatureComponent (atomOwner ⟨916,by decide⟩) 79 (⟨260961,655360,by decide,by decide⟩ : ℚ) (⟨4404547,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue916_valid endpointValue917_valid endpointPass916_4
private theorem n916_0_0j10 : SpanFeatureComponent (atomOwner ⟨916,by decide⟩) 79 (⟨260961,655360,by decide,by decide⟩ : ℚ) (⟨4404547,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue916_valid endpointValue917_valid endpointPass916_10
theorem atomReplay916 : Numerics.SpanFeatureBounds (atomOwner ⟨916,by decide⟩) (atomSpan ⟨916,by decide⟩) (atomLeft ⟨916,by decide⟩) (atomRight ⟨916,by decide⟩) := by
  have hs : atomSpan ⟨916,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨916,by decide⟩ = (⟨260961,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨916,by decide⟩ = (⟨4404547,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n916_0_0j0
  · exact n916_0_0j1
  · exact n916_0_0j2
  · exact n916_0_0j3
  · exact n916_0_0j4
  · exact n916_0_0j5
  · exact n916_0_0j6
  · exact n916_0_0j7
  · exact n916_0_0j8
  · exact n916_0_0j9
  · exact n916_0_0j10
private theorem n917_0_0j0 : SpanFeatureComponent (atomOwner ⟨917,by decide⟩) 79 (⟨4404547,11059200,by decide,by decide⟩ : ℚ) (⟨35242957,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n917_0_0v (by simp) n917_0_0t0
private theorem n917_0_0j1 : SpanFeatureComponent (atomOwner ⟨917,by decide⟩) 79 (⟨4404547,11059200,by decide,by decide⟩ : ℚ) (⟨35242957,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n917_0_0v (by simp) n917_0_0t1
private theorem n917_0_0j2 : SpanFeatureComponent (atomOwner ⟨917,by decide⟩) 79 (⟨4404547,11059200,by decide,by decide⟩ : ℚ) (⟨35242957,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n917_0_0v (by simp) n917_0_0t2
private theorem n917_0_0j3 : SpanFeatureComponent (atomOwner ⟨917,by decide⟩) 79 (⟨4404547,11059200,by decide,by decide⟩ : ℚ) (⟨35242957,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n917_0_0v (by simp) n917_0_0t3
private theorem n917_0_0j5 : SpanFeatureComponent (atomOwner ⟨917,by decide⟩) 79 (⟨4404547,11059200,by decide,by decide⟩ : ℚ) (⟨35242957,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n917_0_0v (by simp) n917_0_0t5
private theorem n917_0_0j6 : SpanFeatureComponent (atomOwner ⟨917,by decide⟩) 79 (⟨4404547,11059200,by decide,by decide⟩ : ℚ) (⟨35242957,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n917_0_0v (fun _ => activeSpan79) n917_0_0t6
private theorem n917_0_0j7 : SpanFeatureComponent (atomOwner ⟨917,by decide⟩) 79 (⟨4404547,11059200,by decide,by decide⟩ : ℚ) (⟨35242957,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n917_0_0v (by simp) n917_0_0t7
private theorem n917_0_0j8 : SpanFeatureComponent (atomOwner ⟨917,by decide⟩) 79 (⟨4404547,11059200,by decide,by decide⟩ : ℚ) (⟨35242957,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n917_0_0v (by simp) n917_0_0t8
private theorem n917_0_0j9 : SpanFeatureComponent (atomOwner ⟨917,by decide⟩) 79 (⟨4404547,11059200,by decide,by decide⟩ : ℚ) (⟨35242957,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n917_0_0v (by simp) n917_0_0t9
private theorem n917_0_0j4 : SpanFeatureComponent (atomOwner ⟨917,by decide⟩) 79 (⟨4404547,11059200,by decide,by decide⟩ : ℚ) (⟨35242957,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue917_valid endpointValue918_valid endpointPass917_4
private theorem n917_0_0j10 : SpanFeatureComponent (atomOwner ⟨917,by decide⟩) 79 (⟨4404547,11059200,by decide,by decide⟩ : ℚ) (⟨35242957,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue917_valid endpointValue918_valid endpointPass917_10
theorem atomReplay917 : Numerics.SpanFeatureBounds (atomOwner ⟨917,by decide⟩) (atomSpan ⟨917,by decide⟩) (atomLeft ⟨917,by decide⟩) (atomRight ⟨917,by decide⟩) := by
  have hs : atomSpan ⟨917,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨917,by decide⟩ = (⟨4404547,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨917,by decide⟩ = (⟨35242957,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n917_0_0j0
  · exact n917_0_0j1
  · exact n917_0_0j2
  · exact n917_0_0j3
  · exact n917_0_0j4
  · exact n917_0_0j5
  · exact n917_0_0j6
  · exact n917_0_0j7
  · exact n917_0_0j8
  · exact n917_0_0j9
  · exact n917_0_0j10
private theorem n918_0_0j0 : SpanFeatureComponent (atomOwner ⟨918,by decide⟩) 79 (⟨35242957,88473600,by decide,by decide⟩ : ℚ) (⟨20399,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n918_0_0v (by simp) n918_0_0t0
private theorem n918_0_0j1 : SpanFeatureComponent (atomOwner ⟨918,by decide⟩) 79 (⟨35242957,88473600,by decide,by decide⟩ : ℚ) (⟨20399,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n918_0_0v (by simp) n918_0_0t1
private theorem n918_0_0j2 : SpanFeatureComponent (atomOwner ⟨918,by decide⟩) 79 (⟨35242957,88473600,by decide,by decide⟩ : ℚ) (⟨20399,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n918_0_0v (by simp) n918_0_0t2
private theorem n918_0_0j3 : SpanFeatureComponent (atomOwner ⟨918,by decide⟩) 79 (⟨35242957,88473600,by decide,by decide⟩ : ℚ) (⟨20399,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n918_0_0v (by simp) n918_0_0t3
private theorem n918_0_0j5 : SpanFeatureComponent (atomOwner ⟨918,by decide⟩) 79 (⟨35242957,88473600,by decide,by decide⟩ : ℚ) (⟨20399,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n918_0_0v (by simp) n918_0_0t5
private theorem n918_0_0j6 : SpanFeatureComponent (atomOwner ⟨918,by decide⟩) 79 (⟨35242957,88473600,by decide,by decide⟩ : ℚ) (⟨20399,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n918_0_0v (fun _ => activeSpan79) n918_0_0t6
private theorem n918_0_0j7 : SpanFeatureComponent (atomOwner ⟨918,by decide⟩) 79 (⟨35242957,88473600,by decide,by decide⟩ : ℚ) (⟨20399,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n918_0_0v (by simp) n918_0_0t7
private theorem n918_0_0j8 : SpanFeatureComponent (atomOwner ⟨918,by decide⟩) 79 (⟨35242957,88473600,by decide,by decide⟩ : ℚ) (⟨20399,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n918_0_0v (by simp) n918_0_0t8
private theorem n918_0_0j9 : SpanFeatureComponent (atomOwner ⟨918,by decide⟩) 79 (⟨35242957,88473600,by decide,by decide⟩ : ℚ) (⟨20399,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n918_0_0v (by simp) n918_0_0t9
private theorem n918_0_0j4 : SpanFeatureComponent (atomOwner ⟨918,by decide⟩) 79 (⟨35242957,88473600,by decide,by decide⟩ : ℚ) (⟨20399,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue918_valid endpointValue919_valid endpointPass918_4
private theorem n918_0_0j10 : SpanFeatureComponent (atomOwner ⟨918,by decide⟩) 79 (⟨35242957,88473600,by decide,by decide⟩ : ℚ) (⟨20399,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue918_valid endpointValue919_valid endpointPass918_10
theorem atomReplay918 : Numerics.SpanFeatureBounds (atomOwner ⟨918,by decide⟩) (atomSpan ⟨918,by decide⟩) (atomLeft ⟨918,by decide⟩) (atomRight ⟨918,by decide⟩) := by
  have hs : atomSpan ⟨918,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨918,by decide⟩ = (⟨35242957,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨918,by decide⟩ = (⟨20399,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n918_0_0j0
  · exact n918_0_0j1
  · exact n918_0_0j2
  · exact n918_0_0j3
  · exact n918_0_0j4
  · exact n918_0_0j5
  · exact n918_0_0j6
  · exact n918_0_0j7
  · exact n918_0_0j8
  · exact n918_0_0j9
  · exact n918_0_0j10
private theorem n919_0_0j0 : SpanFeatureComponent (atomOwner ⟨919,by decide⟩) 79 (⟨20399,51200,by decide,by decide⟩ : ℚ) (⟨7051183,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n919_0_0v (by simp) n919_0_0t0
private theorem n919_0_0j1 : SpanFeatureComponent (atomOwner ⟨919,by decide⟩) 79 (⟨20399,51200,by decide,by decide⟩ : ℚ) (⟨7051183,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n919_0_0v (by simp) n919_0_0t1
private theorem n919_0_0j2 : SpanFeatureComponent (atomOwner ⟨919,by decide⟩) 79 (⟨20399,51200,by decide,by decide⟩ : ℚ) (⟨7051183,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n919_0_0v (by simp) n919_0_0t2
private theorem n919_0_0j3 : SpanFeatureComponent (atomOwner ⟨919,by decide⟩) 79 (⟨20399,51200,by decide,by decide⟩ : ℚ) (⟨7051183,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n919_0_0v (by simp) n919_0_0t3
private theorem n919_0_0j5 : SpanFeatureComponent (atomOwner ⟨919,by decide⟩) 79 (⟨20399,51200,by decide,by decide⟩ : ℚ) (⟨7051183,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n919_0_0v (by simp) n919_0_0t5
private theorem n919_0_0j6 : SpanFeatureComponent (atomOwner ⟨919,by decide⟩) 79 (⟨20399,51200,by decide,by decide⟩ : ℚ) (⟨7051183,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n919_0_0v (fun _ => activeSpan79) n919_0_0t6
private theorem n919_0_0j7 : SpanFeatureComponent (atomOwner ⟨919,by decide⟩) 79 (⟨20399,51200,by decide,by decide⟩ : ℚ) (⟨7051183,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n919_0_0v (by simp) n919_0_0t7
private theorem n919_0_0j8 : SpanFeatureComponent (atomOwner ⟨919,by decide⟩) 79 (⟨20399,51200,by decide,by decide⟩ : ℚ) (⟨7051183,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n919_0_0v (by simp) n919_0_0t8
private theorem n919_0_0j9 : SpanFeatureComponent (atomOwner ⟨919,by decide⟩) 79 (⟨20399,51200,by decide,by decide⟩ : ℚ) (⟨7051183,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n919_0_0v (by simp) n919_0_0t9
private theorem n919_0_0j4 : SpanFeatureComponent (atomOwner ⟨919,by decide⟩) 79 (⟨20399,51200,by decide,by decide⟩ : ℚ) (⟨7051183,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue919_valid endpointValue920_valid endpointPass919_4
private theorem n919_0_0j10 : SpanFeatureComponent (atomOwner ⟨919,by decide⟩) 79 (⟨20399,51200,by decide,by decide⟩ : ℚ) (⟨7051183,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue919_valid endpointValue920_valid endpointPass919_10
theorem atomReplay919 : Numerics.SpanFeatureBounds (atomOwner ⟨919,by decide⟩) (atomSpan ⟨919,by decide⟩) (atomLeft ⟨919,by decide⟩) (atomRight ⟨919,by decide⟩) := by
  have hs : atomSpan ⟨919,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨919,by decide⟩ = (⟨20399,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨919,by decide⟩ = (⟨7051183,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n919_0_0j0
  · exact n919_0_0j1
  · exact n919_0_0j2
  · exact n919_0_0j3
  · exact n919_0_0j4
  · exact n919_0_0j5
  · exact n919_0_0j6
  · exact n919_0_0j7
  · exact n919_0_0j8
  · exact n919_0_0j9
  · exact n919_0_0j10
private theorem n920_0_0j0 : SpanFeatureComponent (atomOwner ⟨920,by decide⟩) 79 (⟨7051183,17694720,by decide,by decide⟩ : ℚ) (⟨881557,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n920_0_0v (by simp) n920_0_0t0
private theorem n920_0_0j1 : SpanFeatureComponent (atomOwner ⟨920,by decide⟩) 79 (⟨7051183,17694720,by decide,by decide⟩ : ℚ) (⟨881557,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n920_0_0v (by simp) n920_0_0t1
private theorem n920_0_0j2 : SpanFeatureComponent (atomOwner ⟨920,by decide⟩) 79 (⟨7051183,17694720,by decide,by decide⟩ : ℚ) (⟨881557,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n920_0_0v (by simp) n920_0_0t2
private theorem n920_0_0j3 : SpanFeatureComponent (atomOwner ⟨920,by decide⟩) 79 (⟨7051183,17694720,by decide,by decide⟩ : ℚ) (⟨881557,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n920_0_0v (by simp) n920_0_0t3
private theorem n920_0_0j5 : SpanFeatureComponent (atomOwner ⟨920,by decide⟩) 79 (⟨7051183,17694720,by decide,by decide⟩ : ℚ) (⟨881557,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n920_0_0v (by simp) n920_0_0t5
private theorem n920_0_0j6 : SpanFeatureComponent (atomOwner ⟨920,by decide⟩) 79 (⟨7051183,17694720,by decide,by decide⟩ : ℚ) (⟨881557,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n920_0_0v (fun _ => activeSpan79) n920_0_0t6
private theorem n920_0_0j7 : SpanFeatureComponent (atomOwner ⟨920,by decide⟩) 79 (⟨7051183,17694720,by decide,by decide⟩ : ℚ) (⟨881557,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n920_0_0v (by simp) n920_0_0t7
private theorem n920_0_0j8 : SpanFeatureComponent (atomOwner ⟨920,by decide⟩) 79 (⟨7051183,17694720,by decide,by decide⟩ : ℚ) (⟨881557,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n920_0_0v (by simp) n920_0_0t8
private theorem n920_0_0j9 : SpanFeatureComponent (atomOwner ⟨920,by decide⟩) 79 (⟨7051183,17694720,by decide,by decide⟩ : ℚ) (⟨881557,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n920_0_0v (by simp) n920_0_0t9
private theorem n920_0_0j4 : SpanFeatureComponent (atomOwner ⟨920,by decide⟩) 79 (⟨7051183,17694720,by decide,by decide⟩ : ℚ) (⟨881557,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue920_valid endpointValue921_valid endpointPass920_4
private theorem n920_0_0j10 : SpanFeatureComponent (atomOwner ⟨920,by decide⟩) 79 (⟨7051183,17694720,by decide,by decide⟩ : ℚ) (⟨881557,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue920_valid endpointValue921_valid endpointPass920_10
theorem atomReplay920 : Numerics.SpanFeatureBounds (atomOwner ⟨920,by decide⟩) (atomSpan ⟨920,by decide⟩) (atomLeft ⟨920,by decide⟩) (atomRight ⟨920,by decide⟩) := by
  have hs : atomSpan ⟨920,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨920,by decide⟩ = (⟨7051183,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨920,by decide⟩ = (⟨881557,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n920_0_0j0
  · exact n920_0_0j1
  · exact n920_0_0j2
  · exact n920_0_0j3
  · exact n920_0_0j4
  · exact n920_0_0j5
  · exact n920_0_0j6
  · exact n920_0_0j7
  · exact n920_0_0j8
  · exact n920_0_0j9
  · exact n920_0_0j10
private theorem n921_0_0j0 : SpanFeatureComponent (atomOwner ⟨921,by decide⟩) 79 (⟨881557,2211840,by decide,by decide⟩ : ℚ) (⟨1306243,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n921_0_0v (by simp) n921_0_0t0
private theorem n921_0_0j1 : SpanFeatureComponent (atomOwner ⟨921,by decide⟩) 79 (⟨881557,2211840,by decide,by decide⟩ : ℚ) (⟨1306243,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n921_0_0v (by simp) n921_0_0t1
private theorem n921_0_0j2 : SpanFeatureComponent (atomOwner ⟨921,by decide⟩) 79 (⟨881557,2211840,by decide,by decide⟩ : ℚ) (⟨1306243,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n921_0_0v (by simp) n921_0_0t2
private theorem n921_0_0j3 : SpanFeatureComponent (atomOwner ⟨921,by decide⟩) 79 (⟨881557,2211840,by decide,by decide⟩ : ℚ) (⟨1306243,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n921_0_0v (by simp) n921_0_0t3
private theorem n921_0_0j5 : SpanFeatureComponent (atomOwner ⟨921,by decide⟩) 79 (⟨881557,2211840,by decide,by decide⟩ : ℚ) (⟨1306243,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n921_0_0v (by simp) n921_0_0t5
private theorem n921_0_0j6 : SpanFeatureComponent (atomOwner ⟨921,by decide⟩) 79 (⟨881557,2211840,by decide,by decide⟩ : ℚ) (⟨1306243,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n921_0_0v (fun _ => activeSpan79) n921_0_0t6
private theorem n921_0_0j7 : SpanFeatureComponent (atomOwner ⟨921,by decide⟩) 79 (⟨881557,2211840,by decide,by decide⟩ : ℚ) (⟨1306243,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n921_0_0v (by simp) n921_0_0t7
private theorem n921_0_0j8 : SpanFeatureComponent (atomOwner ⟨921,by decide⟩) 79 (⟨881557,2211840,by decide,by decide⟩ : ℚ) (⟨1306243,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n921_0_0v (by simp) n921_0_0t8
private theorem n921_0_0j9 : SpanFeatureComponent (atomOwner ⟨921,by decide⟩) 79 (⟨881557,2211840,by decide,by decide⟩ : ℚ) (⟨1306243,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n921_0_0v (by simp) n921_0_0t9
private theorem n921_0_0j4 : SpanFeatureComponent (atomOwner ⟨921,by decide⟩) 79 (⟨881557,2211840,by decide,by decide⟩ : ℚ) (⟨1306243,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue921_valid endpointValue922_valid endpointPass921_4
private theorem n921_0_0j10 : SpanFeatureComponent (atomOwner ⟨921,by decide⟩) 79 (⟨881557,2211840,by decide,by decide⟩ : ℚ) (⟨1306243,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue921_valid endpointValue922_valid endpointPass921_10
theorem atomReplay921 : Numerics.SpanFeatureBounds (atomOwner ⟨921,by decide⟩) (atomSpan ⟨921,by decide⟩) (atomLeft ⟨921,by decide⟩) (atomRight ⟨921,by decide⟩) := by
  have hs : atomSpan ⟨921,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨921,by decide⟩ = (⟨881557,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨921,by decide⟩ = (⟨1306243,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n921_0_0j0
  · exact n921_0_0j1
  · exact n921_0_0j2
  · exact n921_0_0j3
  · exact n921_0_0j4
  · exact n921_0_0j5
  · exact n921_0_0j6
  · exact n921_0_0j7
  · exact n921_0_0j8
  · exact n921_0_0j9
  · exact n921_0_0j10
private theorem n922_0_0j0 : SpanFeatureComponent (atomOwner ⟨922,by decide⟩) 79 (⟨1306243,3276800,by decide,by decide⟩ : ℚ) (⟨2153,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n922_0_0v (by simp) n922_0_0t0
private theorem n922_0_0j1 : SpanFeatureComponent (atomOwner ⟨922,by decide⟩) 79 (⟨1306243,3276800,by decide,by decide⟩ : ℚ) (⟨2153,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n922_0_0v (by simp) n922_0_0t1
private theorem n922_0_0j2 : SpanFeatureComponent (atomOwner ⟨922,by decide⟩) 79 (⟨1306243,3276800,by decide,by decide⟩ : ℚ) (⟨2153,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n922_0_0v (by simp) n922_0_0t2
private theorem n922_0_0j3 : SpanFeatureComponent (atomOwner ⟨922,by decide⟩) 79 (⟨1306243,3276800,by decide,by decide⟩ : ℚ) (⟨2153,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n922_0_0v (by simp) n922_0_0t3
private theorem n922_0_0j5 : SpanFeatureComponent (atomOwner ⟨922,by decide⟩) 79 (⟨1306243,3276800,by decide,by decide⟩ : ℚ) (⟨2153,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n922_0_0v (by simp) n922_0_0t5
private theorem n922_0_0j6 : SpanFeatureComponent (atomOwner ⟨922,by decide⟩) 79 (⟨1306243,3276800,by decide,by decide⟩ : ℚ) (⟨2153,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n922_0_0v (fun _ => activeSpan79) n922_0_0t6
private theorem n922_0_0j7 : SpanFeatureComponent (atomOwner ⟨922,by decide⟩) 79 (⟨1306243,3276800,by decide,by decide⟩ : ℚ) (⟨2153,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n922_0_0v (by simp) n922_0_0t7
private theorem n922_0_0j8 : SpanFeatureComponent (atomOwner ⟨922,by decide⟩) 79 (⟨1306243,3276800,by decide,by decide⟩ : ℚ) (⟨2153,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n922_0_0v (by simp) n922_0_0t8
private theorem n922_0_0j9 : SpanFeatureComponent (atomOwner ⟨922,by decide⟩) 79 (⟨1306243,3276800,by decide,by decide⟩ : ℚ) (⟨2153,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n922_0_0v (by simp) n922_0_0t9
private theorem n922_0_0j4 : SpanFeatureComponent (atomOwner ⟨922,by decide⟩) 79 (⟨1306243,3276800,by decide,by decide⟩ : ℚ) (⟨2153,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue922_valid endpointValue923_valid endpointPass922_4
private theorem n922_0_0j10 : SpanFeatureComponent (atomOwner ⟨922,by decide⟩) 79 (⟨1306243,3276800,by decide,by decide⟩ : ℚ) (⟨2153,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue922_valid endpointValue923_valid endpointPass922_10
theorem atomReplay922 : Numerics.SpanFeatureBounds (atomOwner ⟨922,by decide⟩) (atomSpan ⟨922,by decide⟩) (atomLeft ⟨922,by decide⟩) (atomRight ⟨922,by decide⟩) := by
  have hs : atomSpan ⟨922,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨922,by decide⟩ = (⟨1306243,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨922,by decide⟩ = (⟨2153,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n922_0_0j0
  · exact n922_0_0j1
  · exact n922_0_0j2
  · exact n922_0_0j3
  · exact n922_0_0j4
  · exact n922_0_0j5
  · exact n922_0_0j6
  · exact n922_0_0j7
  · exact n922_0_0j8
  · exact n922_0_0j9
  · exact n922_0_0j10
private theorem n923_0_0j0 : SpanFeatureComponent (atomOwner ⟨923,by decide⟩) 79 (⟨2153,5400,by decide,by decide⟩ : ℚ) (⟨35280847,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n923_0_0v (by simp) n923_0_0t0
private theorem n923_0_0j1 : SpanFeatureComponent (atomOwner ⟨923,by decide⟩) 79 (⟨2153,5400,by decide,by decide⟩ : ℚ) (⟨35280847,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n923_0_0v (by simp) n923_0_0t1
private theorem n923_0_0j2 : SpanFeatureComponent (atomOwner ⟨923,by decide⟩) 79 (⟨2153,5400,by decide,by decide⟩ : ℚ) (⟨35280847,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n923_0_0v (by simp) n923_0_0t2
private theorem n923_0_0j3 : SpanFeatureComponent (atomOwner ⟨923,by decide⟩) 79 (⟨2153,5400,by decide,by decide⟩ : ℚ) (⟨35280847,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n923_0_0v (by simp) n923_0_0t3
private theorem n923_0_0j5 : SpanFeatureComponent (atomOwner ⟨923,by decide⟩) 79 (⟨2153,5400,by decide,by decide⟩ : ℚ) (⟨35280847,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n923_0_0v (by simp) n923_0_0t5
private theorem n923_0_0j6 : SpanFeatureComponent (atomOwner ⟨923,by decide⟩) 79 (⟨2153,5400,by decide,by decide⟩ : ℚ) (⟨35280847,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n923_0_0v (fun _ => activeSpan79) n923_0_0t6
private theorem n923_0_0j7 : SpanFeatureComponent (atomOwner ⟨923,by decide⟩) 79 (⟨2153,5400,by decide,by decide⟩ : ℚ) (⟨35280847,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n923_0_0v (by simp) n923_0_0t7
private theorem n923_0_0j8 : SpanFeatureComponent (atomOwner ⟨923,by decide⟩) 79 (⟨2153,5400,by decide,by decide⟩ : ℚ) (⟨35280847,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n923_0_0v (by simp) n923_0_0t8
private theorem n923_0_0j9 : SpanFeatureComponent (atomOwner ⟨923,by decide⟩) 79 (⟨2153,5400,by decide,by decide⟩ : ℚ) (⟨35280847,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n923_0_0v (by simp) n923_0_0t9
private theorem n923_0_0j4 : SpanFeatureComponent (atomOwner ⟨923,by decide⟩) 79 (⟨2153,5400,by decide,by decide⟩ : ℚ) (⟨35280847,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue923_valid endpointValue924_valid endpointPass923_4
private theorem n923_0_0j10 : SpanFeatureComponent (atomOwner ⟨923,by decide⟩) 79 (⟨2153,5400,by decide,by decide⟩ : ℚ) (⟨35280847,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue923_valid endpointValue924_valid endpointPass923_10
theorem atomReplay923 : Numerics.SpanFeatureBounds (atomOwner ⟨923,by decide⟩) (atomSpan ⟨923,by decide⟩) (atomLeft ⟨923,by decide⟩) (atomRight ⟨923,by decide⟩) := by
  have hs : atomSpan ⟨923,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨923,by decide⟩ = (⟨2153,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨923,by decide⟩ = (⟨35280847,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n923_0_0j0
  · exact n923_0_0j1
  · exact n923_0_0j2
  · exact n923_0_0j3
  · exact n923_0_0j4
  · exact n923_0_0j5
  · exact n923_0_0j6
  · exact n923_0_0j7
  · exact n923_0_0j8
  · exact n923_0_0j9
  · exact n923_0_0j10
private theorem n924_0_0j0 : SpanFeatureComponent (atomOwner ⟨924,by decide⟩) 79 (⟨35280847,88473600,by decide,by decide⟩ : ℚ) (⟨32673,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n924_0_0v (by simp) n924_0_0t0
private theorem n924_0_0j1 : SpanFeatureComponent (atomOwner ⟨924,by decide⟩) 79 (⟨35280847,88473600,by decide,by decide⟩ : ℚ) (⟨32673,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n924_0_0v (by simp) n924_0_0t1
private theorem n924_0_0j2 : SpanFeatureComponent (atomOwner ⟨924,by decide⟩) 79 (⟨35280847,88473600,by decide,by decide⟩ : ℚ) (⟨32673,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n924_0_0v (by simp) n924_0_0t2
private theorem n924_0_0j3 : SpanFeatureComponent (atomOwner ⟨924,by decide⟩) 79 (⟨35280847,88473600,by decide,by decide⟩ : ℚ) (⟨32673,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n924_0_0v (by simp) n924_0_0t3
private theorem n924_0_0j5 : SpanFeatureComponent (atomOwner ⟨924,by decide⟩) 79 (⟨35280847,88473600,by decide,by decide⟩ : ℚ) (⟨32673,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n924_0_0v (by simp) n924_0_0t5
private theorem n924_0_0j6 : SpanFeatureComponent (atomOwner ⟨924,by decide⟩) 79 (⟨35280847,88473600,by decide,by decide⟩ : ℚ) (⟨32673,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n924_0_0v (fun _ => activeSpan79) n924_0_0t6
private theorem n924_0_0j7 : SpanFeatureComponent (atomOwner ⟨924,by decide⟩) 79 (⟨35280847,88473600,by decide,by decide⟩ : ℚ) (⟨32673,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n924_0_0v (by simp) n924_0_0t7
private theorem n924_0_0j8 : SpanFeatureComponent (atomOwner ⟨924,by decide⟩) 79 (⟨35280847,88473600,by decide,by decide⟩ : ℚ) (⟨32673,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n924_0_0v (by simp) n924_0_0t8
private theorem n924_0_0j9 : SpanFeatureComponent (atomOwner ⟨924,by decide⟩) 79 (⟨35280847,88473600,by decide,by decide⟩ : ℚ) (⟨32673,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n924_0_0v (by simp) n924_0_0t9
private theorem n924_0_0j4 : SpanFeatureComponent (atomOwner ⟨924,by decide⟩) 79 (⟨35280847,88473600,by decide,by decide⟩ : ℚ) (⟨32673,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue924_valid endpointValue925_valid endpointPass924_4
private theorem n924_0_0j10 : SpanFeatureComponent (atomOwner ⟨924,by decide⟩) 79 (⟨35280847,88473600,by decide,by decide⟩ : ℚ) (⟨32673,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue924_valid endpointValue925_valid endpointPass924_10
theorem atomReplay924 : Numerics.SpanFeatureBounds (atomOwner ⟨924,by decide⟩) (atomSpan ⟨924,by decide⟩) (atomLeft ⟨924,by decide⟩) (atomRight ⟨924,by decide⟩) := by
  have hs : atomSpan ⟨924,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨924,by decide⟩ = (⟨35280847,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨924,by decide⟩ = (⟨32673,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n924_0_0j0
  · exact n924_0_0j1
  · exact n924_0_0j2
  · exact n924_0_0j3
  · exact n924_0_0j4
  · exact n924_0_0j5
  · exact n924_0_0j6
  · exact n924_0_0j7
  · exact n924_0_0j8
  · exact n924_0_0j9
  · exact n924_0_0j10
private theorem n925_0_0j0 : SpanFeatureComponent (atomOwner ⟨925,by decide⟩) 79 (⟨32673,81920,by decide,by decide⟩ : ℚ) (⟨282318371,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n925_0_0v (by simp) n925_0_0t0
private theorem n925_0_0j1 : SpanFeatureComponent (atomOwner ⟨925,by decide⟩) 79 (⟨32673,81920,by decide,by decide⟩ : ℚ) (⟨282318371,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n925_0_0v (by simp) n925_0_0t1
private theorem n925_0_0j2 : SpanFeatureComponent (atomOwner ⟨925,by decide⟩) 79 (⟨32673,81920,by decide,by decide⟩ : ℚ) (⟨282318371,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n925_0_0v (by simp) n925_0_0t2
private theorem n925_0_0j3 : SpanFeatureComponent (atomOwner ⟨925,by decide⟩) 79 (⟨32673,81920,by decide,by decide⟩ : ℚ) (⟨282318371,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n925_0_0v (by simp) n925_0_0t3
private theorem n925_0_0j5 : SpanFeatureComponent (atomOwner ⟨925,by decide⟩) 79 (⟨32673,81920,by decide,by decide⟩ : ℚ) (⟨282318371,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n925_0_0v (by simp) n925_0_0t5
private theorem n925_0_0j6 : SpanFeatureComponent (atomOwner ⟨925,by decide⟩) 79 (⟨32673,81920,by decide,by decide⟩ : ℚ) (⟨282318371,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n925_0_0v (fun _ => activeSpan79) n925_0_0t6
private theorem n925_0_0j7 : SpanFeatureComponent (atomOwner ⟨925,by decide⟩) 79 (⟨32673,81920,by decide,by decide⟩ : ℚ) (⟨282318371,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n925_0_0v (by simp) n925_0_0t7
private theorem n925_0_0j8 : SpanFeatureComponent (atomOwner ⟨925,by decide⟩) 79 (⟨32673,81920,by decide,by decide⟩ : ℚ) (⟨282318371,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n925_0_0v (by simp) n925_0_0t8
private theorem n925_0_0j9 : SpanFeatureComponent (atomOwner ⟨925,by decide⟩) 79 (⟨32673,81920,by decide,by decide⟩ : ℚ) (⟨282318371,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n925_0_0v (by simp) n925_0_0t9
private theorem n925_0_0j4 : SpanFeatureComponent (atomOwner ⟨925,by decide⟩) 79 (⟨32673,81920,by decide,by decide⟩ : ℚ) (⟨282318371,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue925_valid endpointValue926_valid endpointPass925_4
private theorem n925_0_0j10 : SpanFeatureComponent (atomOwner ⟨925,by decide⟩) 79 (⟨32673,81920,by decide,by decide⟩ : ℚ) (⟨282318371,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue925_valid endpointValue926_valid endpointPass925_10
theorem atomReplay925 : Numerics.SpanFeatureBounds (atomOwner ⟨925,by decide⟩) (atomSpan ⟨925,by decide⟩) (atomLeft ⟨925,by decide⟩) (atomRight ⟨925,by decide⟩) := by
  have hs : atomSpan ⟨925,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨925,by decide⟩ = (⟨32673,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨925,by decide⟩ = (⟨282318371,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n925_0_0j0
  · exact n925_0_0j1
  · exact n925_0_0j2
  · exact n925_0_0j3
  · exact n925_0_0j4
  · exact n925_0_0j5
  · exact n925_0_0j6
  · exact n925_0_0j7
  · exact n925_0_0j8
  · exact n925_0_0j9
  · exact n925_0_0j10
private theorem n926_0_0j0 : SpanFeatureComponent (atomOwner ⟨926,by decide⟩) 79 (⟨282318371,707788800,by decide,by decide⟩ : ℚ) (⟨1411709,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n926_0_0v (by simp) n926_0_0t0
private theorem n926_0_0j1 : SpanFeatureComponent (atomOwner ⟨926,by decide⟩) 79 (⟨282318371,707788800,by decide,by decide⟩ : ℚ) (⟨1411709,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n926_0_0v (by simp) n926_0_0t1
private theorem n926_0_0j2 : SpanFeatureComponent (atomOwner ⟨926,by decide⟩) 79 (⟨282318371,707788800,by decide,by decide⟩ : ℚ) (⟨1411709,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n926_0_0v (by simp) n926_0_0t2
private theorem n926_0_0j3 : SpanFeatureComponent (atomOwner ⟨926,by decide⟩) 79 (⟨282318371,707788800,by decide,by decide⟩ : ℚ) (⟨1411709,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n926_0_0v (by simp) n926_0_0t3
private theorem n926_0_0j5 : SpanFeatureComponent (atomOwner ⟨926,by decide⟩) 79 (⟨282318371,707788800,by decide,by decide⟩ : ℚ) (⟨1411709,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n926_0_0v (by simp) n926_0_0t5
private theorem n926_0_0j6 : SpanFeatureComponent (atomOwner ⟨926,by decide⟩) 79 (⟨282318371,707788800,by decide,by decide⟩ : ℚ) (⟨1411709,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n926_0_0v (fun _ => activeSpan79) n926_0_0t6
private theorem n926_0_0j7 : SpanFeatureComponent (atomOwner ⟨926,by decide⟩) 79 (⟨282318371,707788800,by decide,by decide⟩ : ℚ) (⟨1411709,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n926_0_0v (by simp) n926_0_0t7
private theorem n926_0_0j8 : SpanFeatureComponent (atomOwner ⟨926,by decide⟩) 79 (⟨282318371,707788800,by decide,by decide⟩ : ℚ) (⟨1411709,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n926_0_0v (by simp) n926_0_0t8
private theorem n926_0_0j9 : SpanFeatureComponent (atomOwner ⟨926,by decide⟩) 79 (⟨282318371,707788800,by decide,by decide⟩ : ℚ) (⟨1411709,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n926_0_0v (by simp) n926_0_0t9
private theorem n926_0_0j4 : SpanFeatureComponent (atomOwner ⟨926,by decide⟩) 79 (⟨282318371,707788800,by decide,by decide⟩ : ℚ) (⟨1411709,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue926_valid endpointValue927_valid endpointPass926_4
private theorem n926_0_0j10 : SpanFeatureComponent (atomOwner ⟨926,by decide⟩) 79 (⟨282318371,707788800,by decide,by decide⟩ : ℚ) (⟨1411709,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue926_valid endpointValue927_valid endpointPass926_10
theorem atomReplay926 : Numerics.SpanFeatureBounds (atomOwner ⟨926,by decide⟩) (atomSpan ⟨926,by decide⟩) (atomLeft ⟨926,by decide⟩) (atomRight ⟨926,by decide⟩) := by
  have hs : atomSpan ⟨926,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨926,by decide⟩ = (⟨282318371,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨926,by decide⟩ = (⟨1411709,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n926_0_0j0
  · exact n926_0_0j1
  · exact n926_0_0j2
  · exact n926_0_0j3
  · exact n926_0_0j4
  · exact n926_0_0j5
  · exact n926_0_0j6
  · exact n926_0_0j7
  · exact n926_0_0j8
  · exact n926_0_0j9
  · exact n926_0_0j10
private theorem n927_0_0j0 : SpanFeatureComponent (atomOwner ⟨927,by decide⟩) 79 (⟨1411709,3538944,by decide,by decide⟩ : ℚ) (⟨10457963,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n927_0_0v (by simp) n927_0_0t0
private theorem n927_0_0j1 : SpanFeatureComponent (atomOwner ⟨927,by decide⟩) 79 (⟨1411709,3538944,by decide,by decide⟩ : ℚ) (⟨10457963,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n927_0_0v (by simp) n927_0_0t1
private theorem n927_0_0j2 : SpanFeatureComponent (atomOwner ⟨927,by decide⟩) 79 (⟨1411709,3538944,by decide,by decide⟩ : ℚ) (⟨10457963,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n927_0_0v (by simp) n927_0_0t2
private theorem n927_0_0j3 : SpanFeatureComponent (atomOwner ⟨927,by decide⟩) 79 (⟨1411709,3538944,by decide,by decide⟩ : ℚ) (⟨10457963,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n927_0_0v (by simp) n927_0_0t3
private theorem n927_0_0j5 : SpanFeatureComponent (atomOwner ⟨927,by decide⟩) 79 (⟨1411709,3538944,by decide,by decide⟩ : ℚ) (⟨10457963,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n927_0_0v (by simp) n927_0_0t5
private theorem n927_0_0j6 : SpanFeatureComponent (atomOwner ⟨927,by decide⟩) 79 (⟨1411709,3538944,by decide,by decide⟩ : ℚ) (⟨10457963,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n927_0_0v (fun _ => activeSpan79) n927_0_0t6
private theorem n927_0_0j7 : SpanFeatureComponent (atomOwner ⟨927,by decide⟩) 79 (⟨1411709,3538944,by decide,by decide⟩ : ℚ) (⟨10457963,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n927_0_0v (by simp) n927_0_0t7
private theorem n927_0_0j8 : SpanFeatureComponent (atomOwner ⟨927,by decide⟩) 79 (⟨1411709,3538944,by decide,by decide⟩ : ℚ) (⟨10457963,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n927_0_0v (by simp) n927_0_0t8
private theorem n927_0_0j9 : SpanFeatureComponent (atomOwner ⟨927,by decide⟩) 79 (⟨1411709,3538944,by decide,by decide⟩ : ℚ) (⟨10457963,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n927_0_0v (by simp) n927_0_0t9
private theorem n927_0_0j4 : SpanFeatureComponent (atomOwner ⟨927,by decide⟩) 79 (⟨1411709,3538944,by decide,by decide⟩ : ℚ) (⟨10457963,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue927_valid endpointValue928_valid endpointPass927_4
private theorem n927_0_0j10 : SpanFeatureComponent (atomOwner ⟨927,by decide⟩) 79 (⟨1411709,3538944,by decide,by decide⟩ : ℚ) (⟨10457963,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue927_valid endpointValue928_valid endpointPass927_10
theorem atomReplay927 : Numerics.SpanFeatureBounds (atomOwner ⟨927,by decide⟩) (atomSpan ⟨927,by decide⟩) (atomLeft ⟨927,by decide⟩) (atomRight ⟨927,by decide⟩) := by
  have hs : atomSpan ⟨927,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨927,by decide⟩ = (⟨1411709,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨927,by decide⟩ = (⟨10457963,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n927_0_0j0
  · exact n927_0_0j1
  · exact n927_0_0j2
  · exact n927_0_0j3
  · exact n927_0_0j4
  · exact n927_0_0j5
  · exact n927_0_0j6
  · exact n927_0_0j7
  · exact n927_0_0j8
  · exact n927_0_0j9
  · exact n927_0_0j10

theorem replayPart28 : CoversIndices AtomReplayed 896 928 := by
  refine coversIndices_of_fin (P := AtomReplayed) 896 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay896
  · intro h
    exact atomReplay897
  · intro h
    exact atomReplay898
  · intro h
    exact atomReplay899
  · intro h
    exact atomReplay900
  · intro h
    exact atomReplay901
  · intro h
    exact atomReplay902
  · intro h
    exact atomReplay903
  · intro h
    exact atomReplay904
  · intro h
    exact atomReplay905
  · intro h
    exact atomReplay906
  · intro h
    exact atomReplay907
  · intro h
    exact atomReplay908
  · intro h
    exact atomReplay909
  · intro h
    exact atomReplay910
  · intro h
    exact atomReplay911
  · intro h
    exact atomReplay912
  · intro h
    exact atomReplay913
  · intro h
    exact atomReplay914
  · intro h
    exact atomReplay915
  · intro h
    exact atomReplay916
  · intro h
    exact atomReplay917
  · intro h
    exact atomReplay918
  · intro h
    exact atomReplay919
  · intro h
    exact atomReplay920
  · intro h
    exact atomReplay921
  · intro h
    exact atomReplay922
  · intro h
    exact atomReplay923
  · intro h
    exact atomReplay924
  · intro h
    exact atomReplay925
  · intro h
    exact atomReplay926
  · intro h
    exact atomReplay927
end Frankl.CertificateFeature
