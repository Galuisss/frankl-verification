import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part006
import Frankl.CertificateFeatureReplay.Part004
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n192_0_0j0 : SpanFeatureComponent (atomOwner ⟨192,by decide⟩) 0 (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n192_0_0v (by simp) n192_0_0t0
private theorem n192_0_0j1 : SpanFeatureComponent (atomOwner ⟨192,by decide⟩) 0 (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n192_0_0v (by simp) n192_0_0t1
private theorem n192_0_0j2 : SpanFeatureComponent (atomOwner ⟨192,by decide⟩) 0 (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n192_0_0v (by simp) n192_0_0t2
private theorem n192_0_0j3 : SpanFeatureComponent (atomOwner ⟨192,by decide⟩) 0 (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n192_0_0v (by simp) n192_0_0t3
private theorem n192_0_0j5 : SpanFeatureComponent (atomOwner ⟨192,by decide⟩) 0 (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n192_0_0v (by simp) n192_0_0t5
private theorem n192_0_0j6 : SpanFeatureComponent (atomOwner ⟨192,by decide⟩) 0 (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n192_0_0v (fun _ => activeSpan0) n192_0_0t6
private theorem n192_0_0j7 : SpanFeatureComponent (atomOwner ⟨192,by decide⟩) 0 (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n192_0_0v (by simp) n192_0_0t7
private theorem n192_0_0j8 : SpanFeatureComponent (atomOwner ⟨192,by decide⟩) 0 (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n192_0_0v (by simp) n192_0_0t8
private theorem n192_0_0j9 : SpanFeatureComponent (atomOwner ⟨192,by decide⟩) 0 (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n192_0_0v (by simp) n192_0_0t9
private theorem n192_0_0j4 : SpanFeatureComponent (atomOwner ⟨192,by decide⟩) 0 (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue192_valid endpointValue193_valid endpointPass192_4
private theorem n192_0_0j10 : SpanFeatureComponent (atomOwner ⟨192,by decide⟩) 0 (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue192_valid endpointValue193_valid endpointPass192_10
theorem atomReplay192 : Numerics.SpanFeatureBounds (atomOwner ⟨192,by decide⟩) (atomSpan ⟨192,by decide⟩) (atomLeft ⟨192,by decide⟩) (atomRight ⟨192,by decide⟩) := by
  have hs : atomSpan ⟨192,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨192,by decide⟩ = (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨192,by decide⟩ = (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n192_0_0j0
  · exact n192_0_0j1
  · exact n192_0_0j2
  · exact n192_0_0j3
  · exact n192_0_0j4
  · exact n192_0_0j5
  · exact n192_0_0j6
  · exact n192_0_0j7
  · exact n192_0_0j8
  · exact n192_0_0j9
  · exact n192_0_0j10
private theorem n193_0_0j0 : SpanFeatureComponent (atomOwner ⟨193,by decide⟩) 0 (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) (⟨53911,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n193_0_0v (by simp) n193_0_0t0
private theorem n193_0_0j1 : SpanFeatureComponent (atomOwner ⟨193,by decide⟩) 0 (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) (⟨53911,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n193_0_0v (by simp) n193_0_0t1
private theorem n193_0_0j2 : SpanFeatureComponent (atomOwner ⟨193,by decide⟩) 0 (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) (⟨53911,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n193_0_0v (by simp) n193_0_0t2
private theorem n193_0_0j3 : SpanFeatureComponent (atomOwner ⟨193,by decide⟩) 0 (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) (⟨53911,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n193_0_0v (by simp) n193_0_0t3
private theorem n193_0_0j5 : SpanFeatureComponent (atomOwner ⟨193,by decide⟩) 0 (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) (⟨53911,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n193_0_0v (by simp) n193_0_0t5
private theorem n193_0_0j6 : SpanFeatureComponent (atomOwner ⟨193,by decide⟩) 0 (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) (⟨53911,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n193_0_0v (fun _ => activeSpan0) n193_0_0t6
private theorem n193_0_0j7 : SpanFeatureComponent (atomOwner ⟨193,by decide⟩) 0 (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) (⟨53911,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n193_0_0v (by simp) n193_0_0t7
private theorem n193_0_0j8 : SpanFeatureComponent (atomOwner ⟨193,by decide⟩) 0 (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) (⟨53911,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n193_0_0v (by simp) n193_0_0t8
private theorem n193_0_0j9 : SpanFeatureComponent (atomOwner ⟨193,by decide⟩) 0 (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) (⟨53911,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n193_0_0v (by simp) n193_0_0t9
private theorem n193_0_0j4 : SpanFeatureComponent (atomOwner ⟨193,by decide⟩) 0 (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) (⟨53911,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue193_valid endpointValue194_valid endpointPass193_4
private theorem n193_0_0j10 : SpanFeatureComponent (atomOwner ⟨193,by decide⟩) 0 (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) (⟨53911,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue193_valid endpointValue194_valid endpointPass193_10
theorem atomReplay193 : Numerics.SpanFeatureBounds (atomOwner ⟨193,by decide⟩) (atomSpan ⟨193,by decide⟩) (atomLeft ⟨193,by decide⟩) (atomRight ⟨193,by decide⟩) := by
  have hs : atomSpan ⟨193,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨193,by decide⟩ = (⟨4506911,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨193,by decide⟩ = (⟨53911,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n193_0_0j0
  · exact n193_0_0j1
  · exact n193_0_0j2
  · exact n193_0_0j3
  · exact n193_0_0j4
  · exact n193_0_0j5
  · exact n193_0_0j6
  · exact n193_0_0j7
  · exact n193_0_0j8
  · exact n193_0_0j9
  · exact n193_0_0j10
private theorem n194_0_0j0 : SpanFeatureComponent (atomOwner ⟨194,by decide⟩) 0 (⟨53911,67108864,by decide,by decide⟩ : ℚ) (⟨573839,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n194_0_0v (by simp) n194_0_0t0
private theorem n194_0_0j1 : SpanFeatureComponent (atomOwner ⟨194,by decide⟩) 0 (⟨53911,67108864,by decide,by decide⟩ : ℚ) (⟨573839,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n194_0_0v (by simp) n194_0_0t1
private theorem n194_0_0j2 : SpanFeatureComponent (atomOwner ⟨194,by decide⟩) 0 (⟨53911,67108864,by decide,by decide⟩ : ℚ) (⟨573839,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n194_0_0v (by simp) n194_0_0t2
private theorem n194_0_0j3 : SpanFeatureComponent (atomOwner ⟨194,by decide⟩) 0 (⟨53911,67108864,by decide,by decide⟩ : ℚ) (⟨573839,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n194_0_0v (by simp) n194_0_0t3
private theorem n194_0_0j5 : SpanFeatureComponent (atomOwner ⟨194,by decide⟩) 0 (⟨53911,67108864,by decide,by decide⟩ : ℚ) (⟨573839,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n194_0_0v (by simp) n194_0_0t5
private theorem n194_0_0j6 : SpanFeatureComponent (atomOwner ⟨194,by decide⟩) 0 (⟨53911,67108864,by decide,by decide⟩ : ℚ) (⟨573839,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n194_0_0v (fun _ => activeSpan0) n194_0_0t6
private theorem n194_0_0j7 : SpanFeatureComponent (atomOwner ⟨194,by decide⟩) 0 (⟨53911,67108864,by decide,by decide⟩ : ℚ) (⟨573839,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n194_0_0v (by simp) n194_0_0t7
private theorem n194_0_0j8 : SpanFeatureComponent (atomOwner ⟨194,by decide⟩) 0 (⟨53911,67108864,by decide,by decide⟩ : ℚ) (⟨573839,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n194_0_0v (by simp) n194_0_0t8
private theorem n194_0_0j9 : SpanFeatureComponent (atomOwner ⟨194,by decide⟩) 0 (⟨53911,67108864,by decide,by decide⟩ : ℚ) (⟨573839,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n194_0_0v (by simp) n194_0_0t9
private theorem n194_0_0j4 : SpanFeatureComponent (atomOwner ⟨194,by decide⟩) 0 (⟨53911,67108864,by decide,by decide⟩ : ℚ) (⟨573839,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue194_valid endpointValue195_valid endpointPass194_4
private theorem n194_0_0j10 : SpanFeatureComponent (atomOwner ⟨194,by decide⟩) 0 (⟨53911,67108864,by decide,by decide⟩ : ℚ) (⟨573839,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue194_valid endpointValue195_valid endpointPass194_10
theorem atomReplay194 : Numerics.SpanFeatureBounds (atomOwner ⟨194,by decide⟩) (atomSpan ⟨194,by decide⟩) (atomLeft ⟨194,by decide⟩) (atomRight ⟨194,by decide⟩) := by
  have hs : atomSpan ⟨194,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨194,by decide⟩ = (⟨53911,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨194,by decide⟩ = (⟨573839,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n194_0_0j0
  · exact n194_0_0j1
  · exact n194_0_0j2
  · exact n194_0_0j3
  · exact n194_0_0j4
  · exact n194_0_0j5
  · exact n194_0_0j6
  · exact n194_0_0j7
  · exact n194_0_0j8
  · exact n194_0_0j9
  · exact n194_0_0j10
private theorem n195_0_0j0 : SpanFeatureComponent (atomOwner ⟨195,by decide⟩) 0 (⟨573839,707788800,by decide,by decide⟩ : ℚ) (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n195_0_0v (by simp) n195_0_0t0
private theorem n195_0_0j1 : SpanFeatureComponent (atomOwner ⟨195,by decide⟩) 0 (⟨573839,707788800,by decide,by decide⟩ : ℚ) (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n195_0_0v (by simp) n195_0_0t1
private theorem n195_0_0j2 : SpanFeatureComponent (atomOwner ⟨195,by decide⟩) 0 (⟨573839,707788800,by decide,by decide⟩ : ℚ) (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n195_0_0v (by simp) n195_0_0t2
private theorem n195_0_0j3 : SpanFeatureComponent (atomOwner ⟨195,by decide⟩) 0 (⟨573839,707788800,by decide,by decide⟩ : ℚ) (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n195_0_0v (by simp) n195_0_0t3
private theorem n195_0_0j5 : SpanFeatureComponent (atomOwner ⟨195,by decide⟩) 0 (⟨573839,707788800,by decide,by decide⟩ : ℚ) (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n195_0_0v (by simp) n195_0_0t5
private theorem n195_0_0j6 : SpanFeatureComponent (atomOwner ⟨195,by decide⟩) 0 (⟨573839,707788800,by decide,by decide⟩ : ℚ) (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n195_0_0v (fun _ => activeSpan0) n195_0_0t6
private theorem n195_0_0j7 : SpanFeatureComponent (atomOwner ⟨195,by decide⟩) 0 (⟨573839,707788800,by decide,by decide⟩ : ℚ) (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n195_0_0v (by simp) n195_0_0t7
private theorem n195_0_0j8 : SpanFeatureComponent (atomOwner ⟨195,by decide⟩) 0 (⟨573839,707788800,by decide,by decide⟩ : ℚ) (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n195_0_0v (by simp) n195_0_0t8
private theorem n195_0_0j9 : SpanFeatureComponent (atomOwner ⟨195,by decide⟩) 0 (⟨573839,707788800,by decide,by decide⟩ : ℚ) (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n195_0_0v (by simp) n195_0_0t9
private theorem n195_0_0j4 : SpanFeatureComponent (atomOwner ⟨195,by decide⟩) 0 (⟨573839,707788800,by decide,by decide⟩ : ℚ) (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue195_valid endpointValue196_valid endpointPass195_4
private theorem n195_0_0j10 : SpanFeatureComponent (atomOwner ⟨195,by decide⟩) 0 (⟨573839,707788800,by decide,by decide⟩ : ℚ) (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue195_valid endpointValue196_valid endpointPass195_10
theorem atomReplay195 : Numerics.SpanFeatureBounds (atomOwner ⟨195,by decide⟩) (atomSpan ⟨195,by decide⟩) (atomLeft ⟨195,by decide⟩) (atomRight ⟨195,by decide⟩) := by
  have hs : atomSpan ⟨195,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨195,by decide⟩ = (⟨573839,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨195,by decide⟩ = (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n195_0_0j0
  · exact n195_0_0j1
  · exact n195_0_0j2
  · exact n195_0_0j3
  · exact n195_0_0j4
  · exact n195_0_0j5
  · exact n195_0_0j6
  · exact n195_0_0j7
  · exact n195_0_0j8
  · exact n195_0_0j9
  · exact n195_0_0j10
private theorem n196_0_0j0 : SpanFeatureComponent (atomOwner ⟨196,by decide⟩) 0 (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) (⟨173151,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n196_0_0v (by simp) n196_0_0t0
private theorem n196_0_0j1 : SpanFeatureComponent (atomOwner ⟨196,by decide⟩) 0 (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) (⟨173151,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n196_0_0v (by simp) n196_0_0t1
private theorem n196_0_0j2 : SpanFeatureComponent (atomOwner ⟨196,by decide⟩) 0 (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) (⟨173151,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n196_0_0v (by simp) n196_0_0t2
private theorem n196_0_0j3 : SpanFeatureComponent (atomOwner ⟨196,by decide⟩) 0 (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) (⟨173151,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n196_0_0v (by simp) n196_0_0t3
private theorem n196_0_0j5 : SpanFeatureComponent (atomOwner ⟨196,by decide⟩) 0 (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) (⟨173151,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n196_0_0v (by simp) n196_0_0t5
private theorem n196_0_0j6 : SpanFeatureComponent (atomOwner ⟨196,by decide⟩) 0 (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) (⟨173151,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n196_0_0v (fun _ => activeSpan0) n196_0_0t6
private theorem n196_0_0j7 : SpanFeatureComponent (atomOwner ⟨196,by decide⟩) 0 (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) (⟨173151,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n196_0_0v (by simp) n196_0_0t7
private theorem n196_0_0j8 : SpanFeatureComponent (atomOwner ⟨196,by decide⟩) 0 (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) (⟨173151,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n196_0_0v (by simp) n196_0_0t8
private theorem n196_0_0j9 : SpanFeatureComponent (atomOwner ⟨196,by decide⟩) 0 (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) (⟨173151,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n196_0_0v (by simp) n196_0_0t9
private theorem n196_0_0j4 : SpanFeatureComponent (atomOwner ⟨196,by decide⟩) 0 (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) (⟨173151,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue196_valid endpointValue197_valid endpointPass196_4
private theorem n196_0_0j10 : SpanFeatureComponent (atomOwner ⟨196,by decide⟩) 0 (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) (⟨173151,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue196_valid endpointValue197_valid endpointPass196_10
theorem atomReplay196 : Numerics.SpanFeatureBounds (atomOwner ⟨196,by decide⟩) (atomSpan ⟨196,by decide⟩) (atomLeft ⟨196,by decide⟩) (atomRight ⟨196,by decide⟩) := by
  have hs : atomSpan ⟨196,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨196,by decide⟩ = (⟨7412519,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨196,by decide⟩ = (⟨173151,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n196_0_0j0
  · exact n196_0_0j1
  · exact n196_0_0j2
  · exact n196_0_0j3
  · exact n196_0_0j4
  · exact n196_0_0j5
  · exact n196_0_0j6
  · exact n196_0_0j7
  · exact n196_0_0j8
  · exact n196_0_0j9
  · exact n196_0_0j10
private theorem n197_0_0j0 : SpanFeatureComponent (atomOwner ⟨197,by decide⟩) 0 (⟨173151,209715200,by decide,by decide⟩ : ℚ) (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n197_0_0v (by simp) n197_0_0t0
private theorem n197_0_0j1 : SpanFeatureComponent (atomOwner ⟨197,by decide⟩) 0 (⟨173151,209715200,by decide,by decide⟩ : ℚ) (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n197_0_0v (by simp) n197_0_0t1
private theorem n197_0_0j2 : SpanFeatureComponent (atomOwner ⟨197,by decide⟩) 0 (⟨173151,209715200,by decide,by decide⟩ : ℚ) (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n197_0_0v (by simp) n197_0_0t2
private theorem n197_0_0j3 : SpanFeatureComponent (atomOwner ⟨197,by decide⟩) 0 (⟨173151,209715200,by decide,by decide⟩ : ℚ) (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n197_0_0v (by simp) n197_0_0t3
private theorem n197_0_0j5 : SpanFeatureComponent (atomOwner ⟨197,by decide⟩) 0 (⟨173151,209715200,by decide,by decide⟩ : ℚ) (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n197_0_0v (by simp) n197_0_0t5
private theorem n197_0_0j6 : SpanFeatureComponent (atomOwner ⟨197,by decide⟩) 0 (⟨173151,209715200,by decide,by decide⟩ : ℚ) (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n197_0_0v (fun _ => activeSpan0) n197_0_0t6
private theorem n197_0_0j7 : SpanFeatureComponent (atomOwner ⟨197,by decide⟩) 0 (⟨173151,209715200,by decide,by decide⟩ : ℚ) (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n197_0_0v (by simp) n197_0_0t7
private theorem n197_0_0j8 : SpanFeatureComponent (atomOwner ⟨197,by decide⟩) 0 (⟨173151,209715200,by decide,by decide⟩ : ℚ) (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n197_0_0v (by simp) n197_0_0t8
private theorem n197_0_0j9 : SpanFeatureComponent (atomOwner ⟨197,by decide⟩) 0 (⟨173151,209715200,by decide,by decide⟩ : ℚ) (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n197_0_0v (by simp) n197_0_0t9
private theorem n197_0_0j4 : SpanFeatureComponent (atomOwner ⟨197,by decide⟩) 0 (⟨173151,209715200,by decide,by decide⟩ : ℚ) (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue197_valid endpointValue198_valid endpointPass197_4
private theorem n197_0_0j10 : SpanFeatureComponent (atomOwner ⟨197,by decide⟩) 0 (⟨173151,209715200,by decide,by decide⟩ : ℚ) (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue197_valid endpointValue198_valid endpointPass197_10
theorem atomReplay197 : Numerics.SpanFeatureBounds (atomOwner ⟨197,by decide⟩) (atomSpan ⟨197,by decide⟩) (atomLeft ⟨197,by decide⟩) (atomRight ⟨197,by decide⟩) := by
  have hs : atomSpan ⟨197,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨197,by decide⟩ = (⟨173151,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨197,by decide⟩ = (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n197_0_0j0
  · exact n197_0_0j1
  · exact n197_0_0j2
  · exact n197_0_0j3
  · exact n197_0_0j4
  · exact n197_0_0j5
  · exact n197_0_0j6
  · exact n197_0_0j7
  · exact n197_0_0j8
  · exact n197_0_0j9
  · exact n197_0_0j10
private theorem n198_0_0j0 : SpanFeatureComponent (atomOwner ⟨198,by decide⟩) 0 (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) (⟨2975,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n198_0_0v (by simp) n198_0_0t0
private theorem n198_0_0j1 : SpanFeatureComponent (atomOwner ⟨198,by decide⟩) 0 (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) (⟨2975,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n198_0_0v (by simp) n198_0_0t1
private theorem n198_0_0j2 : SpanFeatureComponent (atomOwner ⟨198,by decide⟩) 0 (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) (⟨2975,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n198_0_0v (by simp) n198_0_0t2
private theorem n198_0_0j3 : SpanFeatureComponent (atomOwner ⟨198,by decide⟩) 0 (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) (⟨2975,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n198_0_0v (by simp) n198_0_0t3
private theorem n198_0_0j5 : SpanFeatureComponent (atomOwner ⟨198,by decide⟩) 0 (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) (⟨2975,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n198_0_0v (by simp) n198_0_0t5
private theorem n198_0_0j6 : SpanFeatureComponent (atomOwner ⟨198,by decide⟩) 0 (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) (⟨2975,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n198_0_0v (fun _ => activeSpan0) n198_0_0t6
private theorem n198_0_0j7 : SpanFeatureComponent (atomOwner ⟨198,by decide⟩) 0 (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) (⟨2975,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n198_0_0v (by simp) n198_0_0t7
private theorem n198_0_0j8 : SpanFeatureComponent (atomOwner ⟨198,by decide⟩) 0 (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) (⟨2975,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n198_0_0v (by simp) n198_0_0t8
private theorem n198_0_0j9 : SpanFeatureComponent (atomOwner ⟨198,by decide⟩) 0 (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) (⟨2975,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n198_0_0v (by simp) n198_0_0t9
private theorem n198_0_0j4 : SpanFeatureComponent (atomOwner ⟨198,by decide⟩) 0 (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) (⟨2975,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue198_valid endpointValue199_valid endpointPass198_4
private theorem n198_0_0j10 : SpanFeatureComponent (atomOwner ⟨198,by decide⟩) 0 (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) (⟨2975,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue198_valid endpointValue199_valid endpointPass198_10
theorem atomReplay198 : Numerics.SpanFeatureBounds (atomOwner ⟨198,by decide⟩) (atomSpan ⟨198,by decide⟩) (atomLeft ⟨198,by decide⟩) (atomRight ⟨198,by decide⟩) := by
  have hs : atomSpan ⟨198,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨198,by decide⟩ = (⟨37739753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨198,by decide⟩ = (⟨2975,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n198_0_0j0
  · exact n198_0_0j1
  · exact n198_0_0j2
  · exact n198_0_0j3
  · exact n198_0_0j4
  · exact n198_0_0j5
  · exact n198_0_0j6
  · exact n198_0_0j7
  · exact n198_0_0j8
  · exact n198_0_0j9
  · exact n198_0_0j10
private theorem n199_0_0j0 : SpanFeatureComponent (atomOwner ⟨199,by decide⟩) 0 (⟨2975,3538944,by decide,by decide⟩ : ℚ) (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n199_0_0v (by simp) n199_0_0t0
private theorem n199_0_0j1 : SpanFeatureComponent (atomOwner ⟨199,by decide⟩) 0 (⟨2975,3538944,by decide,by decide⟩ : ℚ) (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n199_0_0v (by simp) n199_0_0t1
private theorem n199_0_0j2 : SpanFeatureComponent (atomOwner ⟨199,by decide⟩) 0 (⟨2975,3538944,by decide,by decide⟩ : ℚ) (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n199_0_0v (by simp) n199_0_0t2
private theorem n199_0_0j3 : SpanFeatureComponent (atomOwner ⟨199,by decide⟩) 0 (⟨2975,3538944,by decide,by decide⟩ : ℚ) (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n199_0_0v (by simp) n199_0_0t3
private theorem n199_0_0j5 : SpanFeatureComponent (atomOwner ⟨199,by decide⟩) 0 (⟨2975,3538944,by decide,by decide⟩ : ℚ) (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n199_0_0v (by simp) n199_0_0t5
private theorem n199_0_0j6 : SpanFeatureComponent (atomOwner ⟨199,by decide⟩) 0 (⟨2975,3538944,by decide,by decide⟩ : ℚ) (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n199_0_0v (fun _ => activeSpan0) n199_0_0t6
private theorem n199_0_0j7 : SpanFeatureComponent (atomOwner ⟨199,by decide⟩) 0 (⟨2975,3538944,by decide,by decide⟩ : ℚ) (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n199_0_0v (by simp) n199_0_0t7
private theorem n199_0_0j8 : SpanFeatureComponent (atomOwner ⟨199,by decide⟩) 0 (⟨2975,3538944,by decide,by decide⟩ : ℚ) (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n199_0_0v (by simp) n199_0_0t8
private theorem n199_0_0j9 : SpanFeatureComponent (atomOwner ⟨199,by decide⟩) 0 (⟨2975,3538944,by decide,by decide⟩ : ℚ) (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n199_0_0v (by simp) n199_0_0t9
private theorem n199_0_0j4 : SpanFeatureComponent (atomOwner ⟨199,by decide⟩) 0 (⟨2975,3538944,by decide,by decide⟩ : ℚ) (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue199_valid endpointValue200_valid endpointPass199_4
private theorem n199_0_0j10 : SpanFeatureComponent (atomOwner ⟨199,by decide⟩) 0 (⟨2975,3538944,by decide,by decide⟩ : ℚ) (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue199_valid endpointValue200_valid endpointPass199_10
theorem atomReplay199 : Numerics.SpanFeatureBounds (atomOwner ⟨199,by decide⟩) (atomSpan ⟨199,by decide⟩) (atomLeft ⟨199,by decide⟩) (atomRight ⟨199,by decide⟩) := by
  have hs : atomSpan ⟨199,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨199,by decide⟩ = (⟨2975,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨199,by decide⟩ = (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n199_0_0j0
  · exact n199_0_0j1
  · exact n199_0_0j2
  · exact n199_0_0j3
  · exact n199_0_0j4
  · exact n199_0_0j5
  · exact n199_0_0j6
  · exact n199_0_0j7
  · exact n199_0_0j8
  · exact n199_0_0j9
  · exact n199_0_0j10
private theorem n200_0_0j0 : SpanFeatureComponent (atomOwner ⟨200,by decide⟩) 0 (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) (⟨193819,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n200_0_0v (by simp) n200_0_0t0
private theorem n200_0_0j1 : SpanFeatureComponent (atomOwner ⟨200,by decide⟩) 0 (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) (⟨193819,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n200_0_0v (by simp) n200_0_0t1
private theorem n200_0_0j2 : SpanFeatureComponent (atomOwner ⟨200,by decide⟩) 0 (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) (⟨193819,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n200_0_0v (by simp) n200_0_0t2
private theorem n200_0_0j3 : SpanFeatureComponent (atomOwner ⟨200,by decide⟩) 0 (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) (⟨193819,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n200_0_0v (by simp) n200_0_0t3
private theorem n200_0_0j5 : SpanFeatureComponent (atomOwner ⟨200,by decide⟩) 0 (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) (⟨193819,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n200_0_0v (by simp) n200_0_0t5
private theorem n200_0_0j6 : SpanFeatureComponent (atomOwner ⟨200,by decide⟩) 0 (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) (⟨193819,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n200_0_0v (fun _ => activeSpan0) n200_0_0t6
private theorem n200_0_0j7 : SpanFeatureComponent (atomOwner ⟨200,by decide⟩) 0 (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) (⟨193819,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n200_0_0v (by simp) n200_0_0t7
private theorem n200_0_0j8 : SpanFeatureComponent (atomOwner ⟨200,by decide⟩) 0 (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) (⟨193819,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n200_0_0v (by simp) n200_0_0t8
private theorem n200_0_0j9 : SpanFeatureComponent (atomOwner ⟨200,by decide⟩) 0 (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) (⟨193819,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n200_0_0v (by simp) n200_0_0t9
private theorem n200_0_0j4 : SpanFeatureComponent (atomOwner ⟨200,by decide⟩) 0 (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) (⟨193819,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue200_valid endpointValue201_valid endpointPass200_4
private theorem n200_0_0j10 : SpanFeatureComponent (atomOwner ⟨200,by decide⟩) 0 (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) (⟨193819,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue200_valid endpointValue201_valid endpointPass200_10
theorem atomReplay200 : Numerics.SpanFeatureBounds (atomOwner ⟨200,by decide⟩) (atomSpan ⟨200,by decide⟩) (atomLeft ⟨200,by decide⟩) (atomRight ⟨200,by decide⟩) := by
  have hs : atomSpan ⟨200,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨200,by decide⟩ = (⟨1423013,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨200,by decide⟩ = (⟨193819,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n200_0_0j0
  · exact n200_0_0j1
  · exact n200_0_0j2
  · exact n200_0_0j3
  · exact n200_0_0j4
  · exact n200_0_0j5
  · exact n200_0_0j6
  · exact n200_0_0j7
  · exact n200_0_0j8
  · exact n200_0_0j9
  · exact n200_0_0j10
private theorem n201_0_0j0 : SpanFeatureComponent (atomOwner ⟨201,by decide⟩) 0 (⟨193819,226492416,by decide,by decide⟩ : ℚ) (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n201_0_0v (by simp) n201_0_0t0
private theorem n201_0_0j1 : SpanFeatureComponent (atomOwner ⟨201,by decide⟩) 0 (⟨193819,226492416,by decide,by decide⟩ : ℚ) (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n201_0_0v (by simp) n201_0_0t1
private theorem n201_0_0j2 : SpanFeatureComponent (atomOwner ⟨201,by decide⟩) 0 (⟨193819,226492416,by decide,by decide⟩ : ℚ) (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n201_0_0v (by simp) n201_0_0t2
private theorem n201_0_0j3 : SpanFeatureComponent (atomOwner ⟨201,by decide⟩) 0 (⟨193819,226492416,by decide,by decide⟩ : ℚ) (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n201_0_0v (by simp) n201_0_0t3
private theorem n201_0_0j5 : SpanFeatureComponent (atomOwner ⟨201,by decide⟩) 0 (⟨193819,226492416,by decide,by decide⟩ : ℚ) (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n201_0_0v (by simp) n201_0_0t5
private theorem n201_0_0j6 : SpanFeatureComponent (atomOwner ⟨201,by decide⟩) 0 (⟨193819,226492416,by decide,by decide⟩ : ℚ) (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n201_0_0v (fun _ => activeSpan0) n201_0_0t6
private theorem n201_0_0j7 : SpanFeatureComponent (atomOwner ⟨201,by decide⟩) 0 (⟨193819,226492416,by decide,by decide⟩ : ℚ) (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n201_0_0v (by simp) n201_0_0t7
private theorem n201_0_0j8 : SpanFeatureComponent (atomOwner ⟨201,by decide⟩) 0 (⟨193819,226492416,by decide,by decide⟩ : ℚ) (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n201_0_0v (by simp) n201_0_0t8
private theorem n201_0_0j9 : SpanFeatureComponent (atomOwner ⟨201,by decide⟩) 0 (⟨193819,226492416,by decide,by decide⟩ : ℚ) (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n201_0_0v (by simp) n201_0_0t9
private theorem n201_0_0j4 : SpanFeatureComponent (atomOwner ⟨201,by decide⟩) 0 (⟨193819,226492416,by decide,by decide⟩ : ℚ) (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue201_valid endpointValue202_valid endpointPass201_4
private theorem n201_0_0j10 : SpanFeatureComponent (atomOwner ⟨201,by decide⟩) 0 (⟨193819,226492416,by decide,by decide⟩ : ℚ) (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue201_valid endpointValue202_valid endpointPass201_10
theorem atomReplay201 : Numerics.SpanFeatureBounds (atomOwner ⟨201,by decide⟩) (atomSpan ⟨201,by decide⟩) (atomLeft ⟨201,by decide⟩) (atomRight ⟨201,by decide⟩) := by
  have hs : atomSpan ⟨201,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨201,by decide⟩ = (⟨193819,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨201,by decide⟩ = (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n201_0_0j0
  · exact n201_0_0j1
  · exact n201_0_0j2
  · exact n201_0_0j3
  · exact n201_0_0j4
  · exact n201_0_0j5
  · exact n201_0_0j6
  · exact n201_0_0j7
  · exact n201_0_0j8
  · exact n201_0_0j9
  · exact n201_0_0j10
private theorem n202_0_0j0 : SpanFeatureComponent (atomOwner ⟨202,by decide⟩) 0 (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) (⟨22831,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n202_0_0v (by simp) n202_0_0t0
private theorem n202_0_0j1 : SpanFeatureComponent (atomOwner ⟨202,by decide⟩) 0 (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) (⟨22831,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n202_0_0v (by simp) n202_0_0t1
private theorem n202_0_0j2 : SpanFeatureComponent (atomOwner ⟨202,by decide⟩) 0 (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) (⟨22831,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n202_0_0v (by simp) n202_0_0t2
private theorem n202_0_0j3 : SpanFeatureComponent (atomOwner ⟨202,by decide⟩) 0 (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) (⟨22831,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n202_0_0v (by simp) n202_0_0t3
private theorem n202_0_0j5 : SpanFeatureComponent (atomOwner ⟨202,by decide⟩) 0 (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) (⟨22831,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n202_0_0v (by simp) n202_0_0t5
private theorem n202_0_0j6 : SpanFeatureComponent (atomOwner ⟨202,by decide⟩) 0 (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) (⟨22831,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n202_0_0v (fun _ => activeSpan0) n202_0_0t6
private theorem n202_0_0j7 : SpanFeatureComponent (atomOwner ⟨202,by decide⟩) 0 (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) (⟨22831,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n202_0_0v (by simp) n202_0_0t7
private theorem n202_0_0j8 : SpanFeatureComponent (atomOwner ⟨202,by decide⟩) 0 (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) (⟨22831,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n202_0_0v (by simp) n202_0_0t8
private theorem n202_0_0j9 : SpanFeatureComponent (atomOwner ⟨202,by decide⟩) 0 (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) (⟨22831,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n202_0_0v (by simp) n202_0_0t9
private theorem n202_0_0j4 : SpanFeatureComponent (atomOwner ⟨202,by decide⟩) 0 (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) (⟨22831,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue202_valid endpointValue203_valid endpointPass202_4
private theorem n202_0_0j10 : SpanFeatureComponent (atomOwner ⟨202,by decide⟩) 0 (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) (⟨22831,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue202_valid endpointValue203_valid endpointPass202_10
theorem atomReplay202 : Numerics.SpanFeatureBounds (atomOwner ⟨202,by decide⟩) (atomSpan ⟨202,by decide⟩) (atomLeft ⟨202,by decide⟩) (atomRight ⟨202,by decide⟩) := by
  have hs : atomSpan ⟨202,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨202,by decide⟩ = (⟨39107341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨202,by decide⟩ = (⟨22831,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n202_0_0j0
  · exact n202_0_0j1
  · exact n202_0_0j2
  · exact n202_0_0j3
  · exact n202_0_0j4
  · exact n202_0_0j5
  · exact n202_0_0j6
  · exact n202_0_0j7
  · exact n202_0_0j8
  · exact n202_0_0j9
  · exact n202_0_0j10
private theorem n203_0_0j0 : SpanFeatureComponent (atomOwner ⟨203,by decide⟩) 0 (⟨22831,26214400,by decide,by decide⟩ : ℚ) (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n203_0_0v (by simp) n203_0_0t0
private theorem n203_0_0j1 : SpanFeatureComponent (atomOwner ⟨203,by decide⟩) 0 (⟨22831,26214400,by decide,by decide⟩ : ℚ) (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n203_0_0v (by simp) n203_0_0t1
private theorem n203_0_0j2 : SpanFeatureComponent (atomOwner ⟨203,by decide⟩) 0 (⟨22831,26214400,by decide,by decide⟩ : ℚ) (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n203_0_0v (by simp) n203_0_0t2
private theorem n203_0_0j3 : SpanFeatureComponent (atomOwner ⟨203,by decide⟩) 0 (⟨22831,26214400,by decide,by decide⟩ : ℚ) (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n203_0_0v (by simp) n203_0_0t3
private theorem n203_0_0j5 : SpanFeatureComponent (atomOwner ⟨203,by decide⟩) 0 (⟨22831,26214400,by decide,by decide⟩ : ℚ) (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n203_0_0v (by simp) n203_0_0t5
private theorem n203_0_0j6 : SpanFeatureComponent (atomOwner ⟨203,by decide⟩) 0 (⟨22831,26214400,by decide,by decide⟩ : ℚ) (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n203_0_0v (fun _ => activeSpan0) n203_0_0t6
private theorem n203_0_0j7 : SpanFeatureComponent (atomOwner ⟨203,by decide⟩) 0 (⟨22831,26214400,by decide,by decide⟩ : ℚ) (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n203_0_0v (by simp) n203_0_0t7
private theorem n203_0_0j8 : SpanFeatureComponent (atomOwner ⟨203,by decide⟩) 0 (⟨22831,26214400,by decide,by decide⟩ : ℚ) (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n203_0_0v (by simp) n203_0_0t8
private theorem n203_0_0j9 : SpanFeatureComponent (atomOwner ⟨203,by decide⟩) 0 (⟨22831,26214400,by decide,by decide⟩ : ℚ) (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n203_0_0v (by simp) n203_0_0t9
private theorem n203_0_0j4 : SpanFeatureComponent (atomOwner ⟨203,by decide⟩) 0 (⟨22831,26214400,by decide,by decide⟩ : ℚ) (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue203_valid endpointValue204_valid endpointPass203_4
private theorem n203_0_0j10 : SpanFeatureComponent (atomOwner ⟨203,by decide⟩) 0 (⟨22831,26214400,by decide,by decide⟩ : ℚ) (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue203_valid endpointValue204_valid endpointPass203_10
theorem atomReplay203 : Numerics.SpanFeatureBounds (atomOwner ⟨203,by decide⟩) (atomSpan ⟨203,by decide⟩) (atomLeft ⟨203,by decide⟩) (atomRight ⟨203,by decide⟩) := by
  have hs : atomSpan ⟨203,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨203,by decide⟩ = (⟨22831,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨203,by decide⟩ = (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n203_0_0j0
  · exact n203_0_0j1
  · exact n203_0_0j2
  · exact n203_0_0j3
  · exact n203_0_0j4
  · exact n203_0_0j5
  · exact n203_0_0j6
  · exact n203_0_0j7
  · exact n203_0_0j8
  · exact n203_0_0j9
  · exact n203_0_0j10
private theorem n204_0_0j0 : SpanFeatureComponent (atomOwner ⟨204,by decide⟩) 0 (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n204_0_0v (by simp) n204_0_0t0
private theorem n204_0_0j1 : SpanFeatureComponent (atomOwner ⟨204,by decide⟩) 0 (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n204_0_0v (by simp) n204_0_0t1
private theorem n204_0_0j2 : SpanFeatureComponent (atomOwner ⟨204,by decide⟩) 0 (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n204_0_0v (by simp) n204_0_0t2
private theorem n204_0_0j3 : SpanFeatureComponent (atomOwner ⟨204,by decide⟩) 0 (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n204_0_0v (by simp) n204_0_0t3
private theorem n204_0_0j5 : SpanFeatureComponent (atomOwner ⟨204,by decide⟩) 0 (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n204_0_0v (by simp) n204_0_0t5
private theorem n204_0_0j6 : SpanFeatureComponent (atomOwner ⟨204,by decide⟩) 0 (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n204_0_0v (fun _ => activeSpan0) n204_0_0t6
private theorem n204_0_0j7 : SpanFeatureComponent (atomOwner ⟨204,by decide⟩) 0 (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n204_0_0v (by simp) n204_0_0t7
private theorem n204_0_0j8 : SpanFeatureComponent (atomOwner ⟨204,by decide⟩) 0 (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n204_0_0v (by simp) n204_0_0t8
private theorem n204_0_0j9 : SpanFeatureComponent (atomOwner ⟨204,by decide⟩) 0 (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n204_0_0v (by simp) n204_0_0t9
private theorem n204_0_0j4 : SpanFeatureComponent (atomOwner ⟨204,by decide⟩) 0 (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue204_valid endpointValue205_valid endpointPass204_4
private theorem n204_0_0j10 : SpanFeatureComponent (atomOwner ⟨204,by decide⟩) 0 (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue204_valid endpointValue205_valid endpointPass204_10
theorem atomReplay204 : Numerics.SpanFeatureBounds (atomOwner ⟨204,by decide⟩) (atomSpan ⟨204,by decide⟩) (atomLeft ⟨204,by decide⟩) (atomRight ⟨204,by decide⟩) := by
  have hs : atomSpan ⟨204,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨204,by decide⟩ = (⟨1591907,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨204,by decide⟩ = (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n204_0_0j0
  · exact n204_0_0j1
  · exact n204_0_0j2
  · exact n204_0_0j3
  · exact n204_0_0j4
  · exact n204_0_0j5
  · exact n204_0_0j6
  · exact n204_0_0j7
  · exact n204_0_0j8
  · exact n204_0_0j9
  · exact n204_0_0j10
private theorem n205_0_0j0 : SpanFeatureComponent (atomOwner ⟨205,by decide⟩) 0 (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) (⟨299943,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n205_0_0v (by simp) n205_0_0t0
private theorem n205_0_0j1 : SpanFeatureComponent (atomOwner ⟨205,by decide⟩) 0 (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) (⟨299943,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n205_0_0v (by simp) n205_0_0t1
private theorem n205_0_0j2 : SpanFeatureComponent (atomOwner ⟨205,by decide⟩) 0 (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) (⟨299943,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n205_0_0v (by simp) n205_0_0t2
private theorem n205_0_0j3 : SpanFeatureComponent (atomOwner ⟨205,by decide⟩) 0 (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) (⟨299943,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n205_0_0v (by simp) n205_0_0t3
private theorem n205_0_0j5 : SpanFeatureComponent (atomOwner ⟨205,by decide⟩) 0 (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) (⟨299943,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n205_0_0v (by simp) n205_0_0t5
private theorem n205_0_0j6 : SpanFeatureComponent (atomOwner ⟨205,by decide⟩) 0 (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) (⟨299943,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n205_0_0v (fun _ => activeSpan0) n205_0_0t6
private theorem n205_0_0j7 : SpanFeatureComponent (atomOwner ⟨205,by decide⟩) 0 (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) (⟨299943,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n205_0_0v (by simp) n205_0_0t7
private theorem n205_0_0j8 : SpanFeatureComponent (atomOwner ⟨205,by decide⟩) 0 (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) (⟨299943,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n205_0_0v (by simp) n205_0_0t8
private theorem n205_0_0j9 : SpanFeatureComponent (atomOwner ⟨205,by decide⟩) 0 (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) (⟨299943,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n205_0_0v (by simp) n205_0_0t9
private theorem n205_0_0j4 : SpanFeatureComponent (atomOwner ⟨205,by decide⟩) 0 (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) (⟨299943,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue205_valid endpointValue206_valid endpointPass205_4
private theorem n205_0_0j10 : SpanFeatureComponent (atomOwner ⟨205,by decide⟩) 0 (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) (⟨299943,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue205_valid endpointValue206_valid endpointPass205_10
theorem atomReplay205 : Numerics.SpanFeatureBounds (atomOwner ⟨205,by decide⟩) (atomSpan ⟨205,by decide⟩) (atomLeft ⟨205,by decide⟩) (atomRight ⟨205,by decide⟩) := by
  have hs : atomSpan ⟨205,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨205,by decide⟩ = (⟨5018057,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨205,by decide⟩ = (⟨299943,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n205_0_0j0
  · exact n205_0_0j1
  · exact n205_0_0j2
  · exact n205_0_0j3
  · exact n205_0_0j4
  · exact n205_0_0j5
  · exact n205_0_0j6
  · exact n205_0_0j7
  · exact n205_0_0j8
  · exact n205_0_0j9
  · exact n205_0_0j10
private theorem n206_0_0j0 : SpanFeatureComponent (atomOwner ⟨206,by decide⟩) 0 (⟨299943,335544320,by decide,by decide⟩ : ℚ) (⟨9971,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n206_0_0v (by simp) n206_0_0t0
private theorem n206_0_0j1 : SpanFeatureComponent (atomOwner ⟨206,by decide⟩) 0 (⟨299943,335544320,by decide,by decide⟩ : ℚ) (⟨9971,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n206_0_0v (by simp) n206_0_0t1
private theorem n206_0_0j2 : SpanFeatureComponent (atomOwner ⟨206,by decide⟩) 0 (⟨299943,335544320,by decide,by decide⟩ : ℚ) (⟨9971,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n206_0_0v (by simp) n206_0_0t2
private theorem n206_0_0j3 : SpanFeatureComponent (atomOwner ⟨206,by decide⟩) 0 (⟨299943,335544320,by decide,by decide⟩ : ℚ) (⟨9971,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n206_0_0v (by simp) n206_0_0t3
private theorem n206_0_0j5 : SpanFeatureComponent (atomOwner ⟨206,by decide⟩) 0 (⟨299943,335544320,by decide,by decide⟩ : ℚ) (⟨9971,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n206_0_0v (by simp) n206_0_0t5
private theorem n206_0_0j6 : SpanFeatureComponent (atomOwner ⟨206,by decide⟩) 0 (⟨299943,335544320,by decide,by decide⟩ : ℚ) (⟨9971,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n206_0_0v (fun _ => activeSpan0) n206_0_0t6
private theorem n206_0_0j7 : SpanFeatureComponent (atomOwner ⟨206,by decide⟩) 0 (⟨299943,335544320,by decide,by decide⟩ : ℚ) (⟨9971,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n206_0_0v (by simp) n206_0_0t7
private theorem n206_0_0j8 : SpanFeatureComponent (atomOwner ⟨206,by decide⟩) 0 (⟨299943,335544320,by decide,by decide⟩ : ℚ) (⟨9971,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n206_0_0v (by simp) n206_0_0t8
private theorem n206_0_0j9 : SpanFeatureComponent (atomOwner ⟨206,by decide⟩) 0 (⟨299943,335544320,by decide,by decide⟩ : ℚ) (⟨9971,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n206_0_0v (by simp) n206_0_0t9
private theorem n206_0_0j4 : SpanFeatureComponent (atomOwner ⟨206,by decide⟩) 0 (⟨299943,335544320,by decide,by decide⟩ : ℚ) (⟨9971,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue206_valid endpointValue207_valid endpointPass206_4
private theorem n206_0_0j10 : SpanFeatureComponent (atomOwner ⟨206,by decide⟩) 0 (⟨299943,335544320,by decide,by decide⟩ : ℚ) (⟨9971,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue206_valid endpointValue207_valid endpointPass206_10
theorem atomReplay206 : Numerics.SpanFeatureBounds (atomOwner ⟨206,by decide⟩) (atomSpan ⟨206,by decide⟩) (atomLeft ⟨206,by decide⟩) (atomRight ⟨206,by decide⟩) := by
  have hs : atomSpan ⟨206,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨206,by decide⟩ = (⟨299943,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨206,by decide⟩ = (⟨9971,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n206_0_0j0
  · exact n206_0_0j1
  · exact n206_0_0j2
  · exact n206_0_0j3
  · exact n206_0_0j4
  · exact n206_0_0j5
  · exact n206_0_0j6
  · exact n206_0_0j7
  · exact n206_0_0j8
  · exact n206_0_0j9
  · exact n206_0_0j10
private theorem n207_0_0j0 : SpanFeatureComponent (atomOwner ⟨207,by decide⟩) 0 (⟨9971,11059200,by decide,by decide⟩ : ℚ) (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n207_0_0v (by simp) n207_0_0t0
private theorem n207_0_0j1 : SpanFeatureComponent (atomOwner ⟨207,by decide⟩) 0 (⟨9971,11059200,by decide,by decide⟩ : ℚ) (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n207_0_0v (by simp) n207_0_0t1
private theorem n207_0_0j2 : SpanFeatureComponent (atomOwner ⟨207,by decide⟩) 0 (⟨9971,11059200,by decide,by decide⟩ : ℚ) (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n207_0_0v (by simp) n207_0_0t2
private theorem n207_0_0j3 : SpanFeatureComponent (atomOwner ⟨207,by decide⟩) 0 (⟨9971,11059200,by decide,by decide⟩ : ℚ) (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n207_0_0v (by simp) n207_0_0t3
private theorem n207_0_0j5 : SpanFeatureComponent (atomOwner ⟨207,by decide⟩) 0 (⟨9971,11059200,by decide,by decide⟩ : ℚ) (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n207_0_0v (by simp) n207_0_0t5
private theorem n207_0_0j6 : SpanFeatureComponent (atomOwner ⟨207,by decide⟩) 0 (⟨9971,11059200,by decide,by decide⟩ : ℚ) (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n207_0_0v (fun _ => activeSpan0) n207_0_0t6
private theorem n207_0_0j7 : SpanFeatureComponent (atomOwner ⟨207,by decide⟩) 0 (⟨9971,11059200,by decide,by decide⟩ : ℚ) (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n207_0_0v (by simp) n207_0_0t7
private theorem n207_0_0j8 : SpanFeatureComponent (atomOwner ⟨207,by decide⟩) 0 (⟨9971,11059200,by decide,by decide⟩ : ℚ) (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n207_0_0v (by simp) n207_0_0t8
private theorem n207_0_0j9 : SpanFeatureComponent (atomOwner ⟨207,by decide⟩) 0 (⟨9971,11059200,by decide,by decide⟩ : ℚ) (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n207_0_0v (by simp) n207_0_0t9
private theorem n207_0_0j4 : SpanFeatureComponent (atomOwner ⟨207,by decide⟩) 0 (⟨9971,11059200,by decide,by decide⟩ : ℚ) (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue207_valid endpointValue208_valid endpointPass207_4
private theorem n207_0_0j10 : SpanFeatureComponent (atomOwner ⟨207,by decide⟩) 0 (⟨9971,11059200,by decide,by decide⟩ : ℚ) (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue207_valid endpointValue208_valid endpointPass207_10
theorem atomReplay207 : Numerics.SpanFeatureBounds (atomOwner ⟨207,by decide⟩) (atomSpan ⟨207,by decide⟩) (atomLeft ⟨207,by decide⟩) (atomRight ⟨207,by decide⟩) := by
  have hs : atomSpan ⟨207,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨207,by decide⟩ = (⟨9971,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨207,by decide⟩ = (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n207_0_0j0
  · exact n207_0_0j1
  · exact n207_0_0j2
  · exact n207_0_0j3
  · exact n207_0_0j4
  · exact n207_0_0j5
  · exact n207_0_0j6
  · exact n207_0_0j7
  · exact n207_0_0j8
  · exact n207_0_0j9
  · exact n207_0_0j10
private theorem n208_0_0j0 : SpanFeatureComponent (atomOwner ⟨208,by decide⟩) 0 (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) (⟨7693,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n208_0_0v (by simp) n208_0_0t0
private theorem n208_0_0j1 : SpanFeatureComponent (atomOwner ⟨208,by decide⟩) 0 (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) (⟨7693,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n208_0_0v (by simp) n208_0_0t1
private theorem n208_0_0j2 : SpanFeatureComponent (atomOwner ⟨208,by decide⟩) 0 (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) (⟨7693,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n208_0_0v (by simp) n208_0_0t2
private theorem n208_0_0j3 : SpanFeatureComponent (atomOwner ⟨208,by decide⟩) 0 (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) (⟨7693,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n208_0_0v (by simp) n208_0_0t3
private theorem n208_0_0j5 : SpanFeatureComponent (atomOwner ⟨208,by decide⟩) 0 (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) (⟨7693,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n208_0_0v (by simp) n208_0_0t5
private theorem n208_0_0j6 : SpanFeatureComponent (atomOwner ⟨208,by decide⟩) 0 (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) (⟨7693,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n208_0_0v (fun _ => activeSpan0) n208_0_0t6
private theorem n208_0_0j7 : SpanFeatureComponent (atomOwner ⟨208,by decide⟩) 0 (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) (⟨7693,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n208_0_0v (by simp) n208_0_0t7
private theorem n208_0_0j8 : SpanFeatureComponent (atomOwner ⟨208,by decide⟩) 0 (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) (⟨7693,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n208_0_0v (by simp) n208_0_0t8
private theorem n208_0_0j9 : SpanFeatureComponent (atomOwner ⟨208,by decide⟩) 0 (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) (⟨7693,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n208_0_0v (by simp) n208_0_0t9
private theorem n208_0_0j4 : SpanFeatureComponent (atomOwner ⟨208,by decide⟩) 0 (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) (⟨7693,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue208_valid endpointValue209_valid endpointPass208_4
private theorem n208_0_0j10 : SpanFeatureComponent (atomOwner ⟨208,by decide⟩) 0 (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) (⟨7693,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue208_valid endpointValue209_valid endpointPass208_10
theorem atomReplay208 : Numerics.SpanFeatureBounds (atomOwner ⟨208,by decide⟩) (atomSpan ⟨208,by decide⟩) (atomLeft ⟨208,by decide⟩) (atomRight ⟨208,by decide⟩) := by
  have hs : atomSpan ⟨208,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨208,by decide⟩ = (⟨41191183,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨208,by decide⟩ = (⟨7693,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n208_0_0j0
  · exact n208_0_0j1
  · exact n208_0_0j2
  · exact n208_0_0j3
  · exact n208_0_0j4
  · exact n208_0_0j5
  · exact n208_0_0j6
  · exact n208_0_0j7
  · exact n208_0_0j8
  · exact n208_0_0j9
  · exact n208_0_0j10
private theorem n209_0_0j0 : SpanFeatureComponent (atomOwner ⟨209,by decide⟩) 0 (⟨7693,8388608,by decide,by decide⟩ : ℚ) (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n209_0_0v (by simp) n209_0_0t0
private theorem n209_0_0j1 : SpanFeatureComponent (atomOwner ⟨209,by decide⟩) 0 (⟨7693,8388608,by decide,by decide⟩ : ℚ) (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n209_0_0v (by simp) n209_0_0t1
private theorem n209_0_0j2 : SpanFeatureComponent (atomOwner ⟨209,by decide⟩) 0 (⟨7693,8388608,by decide,by decide⟩ : ℚ) (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n209_0_0v (by simp) n209_0_0t2
private theorem n209_0_0j3 : SpanFeatureComponent (atomOwner ⟨209,by decide⟩) 0 (⟨7693,8388608,by decide,by decide⟩ : ℚ) (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n209_0_0v (by simp) n209_0_0t3
private theorem n209_0_0j5 : SpanFeatureComponent (atomOwner ⟨209,by decide⟩) 0 (⟨7693,8388608,by decide,by decide⟩ : ℚ) (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n209_0_0v (by simp) n209_0_0t5
private theorem n209_0_0j6 : SpanFeatureComponent (atomOwner ⟨209,by decide⟩) 0 (⟨7693,8388608,by decide,by decide⟩ : ℚ) (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n209_0_0v (fun _ => activeSpan0) n209_0_0t6
private theorem n209_0_0j7 : SpanFeatureComponent (atomOwner ⟨209,by decide⟩) 0 (⟨7693,8388608,by decide,by decide⟩ : ℚ) (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n209_0_0v (by simp) n209_0_0t7
private theorem n209_0_0j8 : SpanFeatureComponent (atomOwner ⟨209,by decide⟩) 0 (⟨7693,8388608,by decide,by decide⟩ : ℚ) (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n209_0_0v (by simp) n209_0_0t8
private theorem n209_0_0j9 : SpanFeatureComponent (atomOwner ⟨209,by decide⟩) 0 (⟨7693,8388608,by decide,by decide⟩ : ℚ) (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n209_0_0v (by simp) n209_0_0t9
private theorem n209_0_0j4 : SpanFeatureComponent (atomOwner ⟨209,by decide⟩) 0 (⟨7693,8388608,by decide,by decide⟩ : ℚ) (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue209_valid endpointValue210_valid endpointPass209_4
private theorem n209_0_0j10 : SpanFeatureComponent (atomOwner ⟨209,by decide⟩) 0 (⟨7693,8388608,by decide,by decide⟩ : ℚ) (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue209_valid endpointValue210_valid endpointPass209_10
theorem atomReplay209 : Numerics.SpanFeatureBounds (atomOwner ⟨209,by decide⟩) (atomSpan ⟨209,by decide⟩) (atomLeft ⟨209,by decide⟩) (atomRight ⟨209,by decide⟩) := by
  have hs : atomSpan ⟨209,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨209,by decide⟩ = (⟨7693,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨209,by decide⟩ = (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n209_0_0j0
  · exact n209_0_0j1
  · exact n209_0_0j2
  · exact n209_0_0j3
  · exact n209_0_0j4
  · exact n209_0_0j5
  · exact n209_0_0j6
  · exact n209_0_0j7
  · exact n209_0_0j8
  · exact n209_0_0j9
  · exact n209_0_0j10
private theorem n210_0_0j0 : SpanFeatureComponent (atomOwner ⟨210,by decide⟩) 0 (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) (⟨132023,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n210_0_0v (by simp) n210_0_0t0
private theorem n210_0_0j1 : SpanFeatureComponent (atomOwner ⟨210,by decide⟩) 0 (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) (⟨132023,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n210_0_0v (by simp) n210_0_0t1
private theorem n210_0_0j2 : SpanFeatureComponent (atomOwner ⟨210,by decide⟩) 0 (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) (⟨132023,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n210_0_0v (by simp) n210_0_0t2
private theorem n210_0_0j3 : SpanFeatureComponent (atomOwner ⟨210,by decide⟩) 0 (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) (⟨132023,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n210_0_0v (by simp) n210_0_0t3
private theorem n210_0_0j5 : SpanFeatureComponent (atomOwner ⟨210,by decide⟩) 0 (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) (⟨132023,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n210_0_0v (by simp) n210_0_0t5
private theorem n210_0_0j6 : SpanFeatureComponent (atomOwner ⟨210,by decide⟩) 0 (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) (⟨132023,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n210_0_0v (fun _ => activeSpan0) n210_0_0t6
private theorem n210_0_0j7 : SpanFeatureComponent (atomOwner ⟨210,by decide⟩) 0 (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) (⟨132023,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n210_0_0v (by simp) n210_0_0t7
private theorem n210_0_0j8 : SpanFeatureComponent (atomOwner ⟨210,by decide⟩) 0 (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) (⟨132023,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n210_0_0v (by simp) n210_0_0t8
private theorem n210_0_0j9 : SpanFeatureComponent (atomOwner ⟨210,by decide⟩) 0 (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) (⟨132023,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n210_0_0v (by simp) n210_0_0t9
private theorem n210_0_0j4 : SpanFeatureComponent (atomOwner ⟨210,by decide⟩) 0 (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) (⟨132023,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue210_valid endpointValue211_valid endpointPass210_4
private theorem n210_0_0j10 : SpanFeatureComponent (atomOwner ⟨210,by decide⟩) 0 (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) (⟨132023,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue210_valid endpointValue211_valid endpointPass210_10
theorem atomReplay210 : Numerics.SpanFeatureBounds (atomOwner ⟨210,by decide⟩) (atomSpan ⟨210,by decide⟩) (atomLeft ⟨210,by decide⟩) (atomRight ⟨210,by decide⟩) := by
  have hs : atomSpan ⟨210,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨210,by decide⟩ = (⟨41894261,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨210,by decide⟩ = (⟨132023,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n210_0_0j0
  · exact n210_0_0j1
  · exact n210_0_0j2
  · exact n210_0_0j3
  · exact n210_0_0j4
  · exact n210_0_0j5
  · exact n210_0_0j6
  · exact n210_0_0j7
  · exact n210_0_0j8
  · exact n210_0_0j9
  · exact n210_0_0j10
private theorem n211_0_0j0 : SpanFeatureComponent (atomOwner ⟨211,by decide⟩) 0 (⟨132023,141557760,by decide,by decide⟩ : ℚ) (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n211_0_0v (by simp) n211_0_0t0
private theorem n211_0_0j1 : SpanFeatureComponent (atomOwner ⟨211,by decide⟩) 0 (⟨132023,141557760,by decide,by decide⟩ : ℚ) (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n211_0_0v (by simp) n211_0_0t1
private theorem n211_0_0j2 : SpanFeatureComponent (atomOwner ⟨211,by decide⟩) 0 (⟨132023,141557760,by decide,by decide⟩ : ℚ) (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n211_0_0v (by simp) n211_0_0t2
private theorem n211_0_0j3 : SpanFeatureComponent (atomOwner ⟨211,by decide⟩) 0 (⟨132023,141557760,by decide,by decide⟩ : ℚ) (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n211_0_0v (by simp) n211_0_0t3
private theorem n211_0_0j5 : SpanFeatureComponent (atomOwner ⟨211,by decide⟩) 0 (⟨132023,141557760,by decide,by decide⟩ : ℚ) (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n211_0_0v (by simp) n211_0_0t5
private theorem n211_0_0j6 : SpanFeatureComponent (atomOwner ⟨211,by decide⟩) 0 (⟨132023,141557760,by decide,by decide⟩ : ℚ) (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n211_0_0v (fun _ => activeSpan0) n211_0_0t6
private theorem n211_0_0j7 : SpanFeatureComponent (atomOwner ⟨211,by decide⟩) 0 (⟨132023,141557760,by decide,by decide⟩ : ℚ) (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n211_0_0v (by simp) n211_0_0t7
private theorem n211_0_0j8 : SpanFeatureComponent (atomOwner ⟨211,by decide⟩) 0 (⟨132023,141557760,by decide,by decide⟩ : ℚ) (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n211_0_0v (by simp) n211_0_0t8
private theorem n211_0_0j9 : SpanFeatureComponent (atomOwner ⟨211,by decide⟩) 0 (⟨132023,141557760,by decide,by decide⟩ : ℚ) (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n211_0_0v (by simp) n211_0_0t9
private theorem n211_0_0j4 : SpanFeatureComponent (atomOwner ⟨211,by decide⟩) 0 (⟨132023,141557760,by decide,by decide⟩ : ℚ) (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue211_valid endpointValue212_valid endpointPass211_4
private theorem n211_0_0j10 : SpanFeatureComponent (atomOwner ⟨211,by decide⟩) 0 (⟨132023,141557760,by decide,by decide⟩ : ℚ) (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue211_valid endpointValue212_valid endpointPass211_10
theorem atomReplay211 : Numerics.SpanFeatureBounds (atomOwner ⟨211,by decide⟩) (atomSpan ⟨211,by decide⟩) (atomLeft ⟨211,by decide⟩) (atomRight ⟨211,by decide⟩) := by
  have hs : atomSpan ⟨211,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨211,by decide⟩ = (⟨132023,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨211,by decide⟩ = (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n211_0_0j0
  · exact n211_0_0j1
  · exact n211_0_0j2
  · exact n211_0_0j3
  · exact n211_0_0j4
  · exact n211_0_0j5
  · exact n211_0_0j6
  · exact n211_0_0j7
  · exact n211_0_0j8
  · exact n211_0_0j9
  · exact n211_0_0j10
private theorem n212_0_0j0 : SpanFeatureComponent (atomOwner ⟨212,by decide⟩) 0 (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n212_0_0v (by simp) n212_0_0t0
private theorem n212_0_0j1 : SpanFeatureComponent (atomOwner ⟨212,by decide⟩) 0 (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n212_0_0v (by simp) n212_0_0t1
private theorem n212_0_0j2 : SpanFeatureComponent (atomOwner ⟨212,by decide⟩) 0 (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n212_0_0v (by simp) n212_0_0t2
private theorem n212_0_0j3 : SpanFeatureComponent (atomOwner ⟨212,by decide⟩) 0 (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n212_0_0v (by simp) n212_0_0t3
private theorem n212_0_0j5 : SpanFeatureComponent (atomOwner ⟨212,by decide⟩) 0 (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n212_0_0v (by simp) n212_0_0t5
private theorem n212_0_0j6 : SpanFeatureComponent (atomOwner ⟨212,by decide⟩) 0 (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n212_0_0v (fun _ => activeSpan0) n212_0_0t6
private theorem n212_0_0j7 : SpanFeatureComponent (atomOwner ⟨212,by decide⟩) 0 (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n212_0_0v (by simp) n212_0_0t7
private theorem n212_0_0j8 : SpanFeatureComponent (atomOwner ⟨212,by decide⟩) 0 (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n212_0_0v (by simp) n212_0_0t8
private theorem n212_0_0j9 : SpanFeatureComponent (atomOwner ⟨212,by decide⟩) 0 (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n212_0_0v (by simp) n212_0_0t9
private theorem n212_0_0j4 : SpanFeatureComponent (atomOwner ⟨212,by decide⟩) 0 (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue212_valid endpointValue213_valid endpointPass212_4
private theorem n212_0_0j10 : SpanFeatureComponent (atomOwner ⟨212,by decide⟩) 0 (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue212_valid endpointValue213_valid endpointPass212_10
theorem atomReplay212 : Numerics.SpanFeatureBounds (atomOwner ⟨212,by decide⟩) (atomSpan ⟨212,by decide⟩) (atomLeft ⟨212,by decide⟩) (atomRight ⟨212,by decide⟩) := by
  have hs : atomSpan ⟨212,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨212,by decide⟩ = (⟨1577833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨212,by decide⟩ = (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n212_0_0j0
  · exact n212_0_0j1
  · exact n212_0_0j2
  · exact n212_0_0j3
  · exact n212_0_0j4
  · exact n212_0_0j5
  · exact n212_0_0j6
  · exact n212_0_0j7
  · exact n212_0_0j8
  · exact n212_0_0j9
  · exact n212_0_0j10
private theorem n213_0_0j0 : SpanFeatureComponent (atomOwner ⟨213,by decide⟩) 0 (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n213_0_0v (by simp) n213_0_0t0
private theorem n213_0_0j1 : SpanFeatureComponent (atomOwner ⟨213,by decide⟩) 0 (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n213_0_0v (by simp) n213_0_0t1
private theorem n213_0_0j2 : SpanFeatureComponent (atomOwner ⟨213,by decide⟩) 0 (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n213_0_0v (by simp) n213_0_0t2
private theorem n213_0_0j3 : SpanFeatureComponent (atomOwner ⟨213,by decide⟩) 0 (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n213_0_0v (by simp) n213_0_0t3
private theorem n213_0_0j5 : SpanFeatureComponent (atomOwner ⟨213,by decide⟩) 0 (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n213_0_0v (by simp) n213_0_0t5
private theorem n213_0_0j6 : SpanFeatureComponent (atomOwner ⟨213,by decide⟩) 0 (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n213_0_0v (fun _ => activeSpan0) n213_0_0t6
private theorem n213_0_0j7 : SpanFeatureComponent (atomOwner ⟨213,by decide⟩) 0 (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n213_0_0v (by simp) n213_0_0t7
private theorem n213_0_0j8 : SpanFeatureComponent (atomOwner ⟨213,by decide⟩) 0 (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n213_0_0v (by simp) n213_0_0t8
private theorem n213_0_0j9 : SpanFeatureComponent (atomOwner ⟨213,by decide⟩) 0 (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n213_0_0v (by simp) n213_0_0t9
private theorem n213_0_0j4 : SpanFeatureComponent (atomOwner ⟨213,by decide⟩) 0 (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue213_valid endpointValue214_valid endpointPass213_4
private theorem n213_0_0j10 : SpanFeatureComponent (atomOwner ⟨213,by decide⟩) 0 (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue213_valid endpointValue214_valid endpointPass213_10
theorem atomReplay213 : Numerics.SpanFeatureBounds (atomOwner ⟨213,by decide⟩) (atomSpan ⟨213,by decide⟩) (atomLeft ⟨213,by decide⟩) (atomRight ⟨213,by decide⟩) := by
  have hs : atomSpan ⟨213,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨213,by decide⟩ = (⟨5369581,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨213,by decide⟩ = (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n213_0_0j0
  · exact n213_0_0j1
  · exact n213_0_0j2
  · exact n213_0_0j3
  · exact n213_0_0j4
  · exact n213_0_0j5
  · exact n213_0_0j6
  · exact n213_0_0j7
  · exact n213_0_0j8
  · exact n213_0_0j9
  · exact n213_0_0j10
private theorem n214_0_0j0 : SpanFeatureComponent (atomOwner ⟨214,by decide⟩) 0 (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) (⟨3159,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n214_0_0v (by simp) n214_0_0t0
private theorem n214_0_0j1 : SpanFeatureComponent (atomOwner ⟨214,by decide⟩) 0 (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) (⟨3159,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n214_0_0v (by simp) n214_0_0t1
private theorem n214_0_0j2 : SpanFeatureComponent (atomOwner ⟨214,by decide⟩) 0 (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) (⟨3159,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n214_0_0v (by simp) n214_0_0t2
private theorem n214_0_0j3 : SpanFeatureComponent (atomOwner ⟨214,by decide⟩) 0 (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) (⟨3159,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n214_0_0v (by simp) n214_0_0t3
private theorem n214_0_0j5 : SpanFeatureComponent (atomOwner ⟨214,by decide⟩) 0 (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) (⟨3159,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n214_0_0v (by simp) n214_0_0t5
private theorem n214_0_0j6 : SpanFeatureComponent (atomOwner ⟨214,by decide⟩) 0 (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) (⟨3159,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n214_0_0v (fun _ => activeSpan0) n214_0_0t6
private theorem n214_0_0j7 : SpanFeatureComponent (atomOwner ⟨214,by decide⟩) 0 (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) (⟨3159,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n214_0_0v (by simp) n214_0_0t7
private theorem n214_0_0j8 : SpanFeatureComponent (atomOwner ⟨214,by decide⟩) 0 (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) (⟨3159,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n214_0_0v (by simp) n214_0_0t8
private theorem n214_0_0j9 : SpanFeatureComponent (atomOwner ⟨214,by decide⟩) 0 (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) (⟨3159,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n214_0_0v (by simp) n214_0_0t9
private theorem n214_0_0j4 : SpanFeatureComponent (atomOwner ⟨214,by decide⟩) 0 (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) (⟨3159,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue214_valid endpointValue215_valid endpointPass214_4
private theorem n214_0_0j10 : SpanFeatureComponent (atomOwner ⟨214,by decide⟩) 0 (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) (⟨3159,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue214_valid endpointValue215_valid endpointPass214_10
theorem atomReplay214 : Numerics.SpanFeatureBounds (atomOwner ⟨214,by decide⟩) (atomSpan ⟨214,by decide⟩) (atomLeft ⟨214,by decide⟩) (atomRight ⟨214,by decide⟩) := by
  have hs : atomSpan ⟨214,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨214,by decide⟩ = (⟨1732513,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨214,by decide⟩ = (⟨3159,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n214_0_0j0
  · exact n214_0_0j1
  · exact n214_0_0j2
  · exact n214_0_0j3
  · exact n214_0_0j4
  · exact n214_0_0j5
  · exact n214_0_0j6
  · exact n214_0_0j7
  · exact n214_0_0j8
  · exact n214_0_0j9
  · exact n214_0_0j10
private theorem n215_0_0j0 : SpanFeatureComponent (atomOwner ⟨215,by decide⟩) 0 (⟨3159,3276800,by decide,by decide⟩ : ℚ) (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n215_0_0v (by simp) n215_0_0t0
private theorem n215_0_0j1 : SpanFeatureComponent (atomOwner ⟨215,by decide⟩) 0 (⟨3159,3276800,by decide,by decide⟩ : ℚ) (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n215_0_0v (by simp) n215_0_0t1
private theorem n215_0_0j2 : SpanFeatureComponent (atomOwner ⟨215,by decide⟩) 0 (⟨3159,3276800,by decide,by decide⟩ : ℚ) (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n215_0_0v (by simp) n215_0_0t2
private theorem n215_0_0j3 : SpanFeatureComponent (atomOwner ⟨215,by decide⟩) 0 (⟨3159,3276800,by decide,by decide⟩ : ℚ) (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n215_0_0v (by simp) n215_0_0t3
private theorem n215_0_0j5 : SpanFeatureComponent (atomOwner ⟨215,by decide⟩) 0 (⟨3159,3276800,by decide,by decide⟩ : ℚ) (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n215_0_0v (by simp) n215_0_0t5
private theorem n215_0_0j6 : SpanFeatureComponent (atomOwner ⟨215,by decide⟩) 0 (⟨3159,3276800,by decide,by decide⟩ : ℚ) (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n215_0_0v (fun _ => activeSpan0) n215_0_0t6
private theorem n215_0_0j7 : SpanFeatureComponent (atomOwner ⟨215,by decide⟩) 0 (⟨3159,3276800,by decide,by decide⟩ : ℚ) (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n215_0_0v (by simp) n215_0_0t7
private theorem n215_0_0j8 : SpanFeatureComponent (atomOwner ⟨215,by decide⟩) 0 (⟨3159,3276800,by decide,by decide⟩ : ℚ) (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n215_0_0v (by simp) n215_0_0t8
private theorem n215_0_0j9 : SpanFeatureComponent (atomOwner ⟨215,by decide⟩) 0 (⟨3159,3276800,by decide,by decide⟩ : ℚ) (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n215_0_0v (by simp) n215_0_0t9
private theorem n215_0_0j4 : SpanFeatureComponent (atomOwner ⟨215,by decide⟩) 0 (⟨3159,3276800,by decide,by decide⟩ : ℚ) (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue215_valid endpointValue216_valid endpointPass215_4
private theorem n215_0_0j10 : SpanFeatureComponent (atomOwner ⟨215,by decide⟩) 0 (⟨3159,3276800,by decide,by decide⟩ : ℚ) (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue215_valid endpointValue216_valid endpointPass215_10
theorem atomReplay215 : Numerics.SpanFeatureBounds (atomOwner ⟨215,by decide⟩) (atomSpan ⟨215,by decide⟩) (atomLeft ⟨215,by decide⟩) (atomRight ⟨215,by decide⟩) := by
  have hs : atomSpan ⟨215,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨215,by decide⟩ = (⟨3159,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨215,by decide⟩ = (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n215_0_0j0
  · exact n215_0_0j1
  · exact n215_0_0j2
  · exact n215_0_0j3
  · exact n215_0_0j4
  · exact n215_0_0j5
  · exact n215_0_0j6
  · exact n215_0_0j7
  · exact n215_0_0j8
  · exact n215_0_0j9
  · exact n215_0_0j10
private theorem n216_0_0j0 : SpanFeatureComponent (atomOwner ⟨216,by decide⟩) 0 (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n216_0_0v (by simp) n216_0_0t0
private theorem n216_0_0j1 : SpanFeatureComponent (atomOwner ⟨216,by decide⟩) 0 (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n216_0_0v (by simp) n216_0_0t1
private theorem n216_0_0j2 : SpanFeatureComponent (atomOwner ⟨216,by decide⟩) 0 (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n216_0_0v (by simp) n216_0_0t2
private theorem n216_0_0j3 : SpanFeatureComponent (atomOwner ⟨216,by decide⟩) 0 (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n216_0_0v (by simp) n216_0_0t3
private theorem n216_0_0j5 : SpanFeatureComponent (atomOwner ⟨216,by decide⟩) 0 (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n216_0_0v (by simp) n216_0_0t5
private theorem n216_0_0j6 : SpanFeatureComponent (atomOwner ⟨216,by decide⟩) 0 (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n216_0_0v (fun _ => activeSpan0) n216_0_0t6
private theorem n216_0_0j7 : SpanFeatureComponent (atomOwner ⟨216,by decide⟩) 0 (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n216_0_0v (by simp) n216_0_0t7
private theorem n216_0_0j8 : SpanFeatureComponent (atomOwner ⟨216,by decide⟩) 0 (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n216_0_0v (by simp) n216_0_0t8
private theorem n216_0_0j9 : SpanFeatureComponent (atomOwner ⟨216,by decide⟩) 0 (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n216_0_0v (by simp) n216_0_0t9
private theorem n216_0_0j4 : SpanFeatureComponent (atomOwner ⟨216,by decide⟩) 0 (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue216_valid endpointValue217_valid endpointPass216_4
private theorem n216_0_0j10 : SpanFeatureComponent (atomOwner ⟨216,by decide⟩) 0 (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue216_valid endpointValue217_valid endpointPass216_10
theorem atomReplay216 : Numerics.SpanFeatureBounds (atomOwner ⟨216,by decide⟩) (atomSpan ⟨216,by decide⟩) (atomLeft ⟨216,by decide⟩) (atomRight ⟨216,by decide⟩) := by
  have hs : atomSpan ⟨216,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨216,by decide⟩ = (⟨8805643,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨216,by decide⟩ = (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n216_0_0j0
  · exact n216_0_0j1
  · exact n216_0_0j2
  · exact n216_0_0j3
  · exact n216_0_0j4
  · exact n216_0_0j5
  · exact n216_0_0j6
  · exact n216_0_0j7
  · exact n216_0_0j8
  · exact n216_0_0j9
  · exact n216_0_0j10
private theorem n217_0_0j0 : SpanFeatureComponent (atomOwner ⟨217,by decide⟩) 0 (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n217_0_0v (by simp) n217_0_0t0
private theorem n217_0_0j1 : SpanFeatureComponent (atomOwner ⟨217,by decide⟩) 0 (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n217_0_0v (by simp) n217_0_0t1
private theorem n217_0_0j2 : SpanFeatureComponent (atomOwner ⟨217,by decide⟩) 0 (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n217_0_0v (by simp) n217_0_0t2
private theorem n217_0_0j3 : SpanFeatureComponent (atomOwner ⟨217,by decide⟩) 0 (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n217_0_0v (by simp) n217_0_0t3
private theorem n217_0_0j5 : SpanFeatureComponent (atomOwner ⟨217,by decide⟩) 0 (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n217_0_0v (by simp) n217_0_0t5
private theorem n217_0_0j6 : SpanFeatureComponent (atomOwner ⟨217,by decide⟩) 0 (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n217_0_0v (fun _ => activeSpan0) n217_0_0t6
private theorem n217_0_0j7 : SpanFeatureComponent (atomOwner ⟨217,by decide⟩) 0 (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n217_0_0v (by simp) n217_0_0t7
private theorem n217_0_0j8 : SpanFeatureComponent (atomOwner ⟨217,by decide⟩) 0 (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n217_0_0v (by simp) n217_0_0t8
private theorem n217_0_0j9 : SpanFeatureComponent (atomOwner ⟨217,by decide⟩) 0 (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n217_0_0v (by simp) n217_0_0t9
private theorem n217_0_0j4 : SpanFeatureComponent (atomOwner ⟨217,by decide⟩) 0 (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue217_valid endpointValue218_valid endpointPass217_4
private theorem n217_0_0j10 : SpanFeatureComponent (atomOwner ⟨217,by decide⟩) 0 (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue217_valid endpointValue218_valid endpointPass217_10
theorem atomReplay217 : Numerics.SpanFeatureBounds (atomOwner ⟨217,by decide⟩) (atomSpan ⟨217,by decide⟩) (atomLeft ⟨217,by decide⟩) (atomRight ⟨217,by decide⟩) := by
  have hs : atomSpan ⟨217,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨217,by decide⟩ = (⟨5548427,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨217,by decide⟩ = (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n217_0_0j0
  · exact n217_0_0j1
  · exact n217_0_0j2
  · exact n217_0_0j3
  · exact n217_0_0j4
  · exact n217_0_0j5
  · exact n217_0_0j6
  · exact n217_0_0j7
  · exact n217_0_0j8
  · exact n217_0_0j9
  · exact n217_0_0j10
private theorem n218_0_0j0 : SpanFeatureComponent (atomOwner ⟨218,by decide⟩) 0 (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) (⟨28193,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n218_0_0v (by simp) n218_0_0t0
private theorem n218_0_0j1 : SpanFeatureComponent (atomOwner ⟨218,by decide⟩) 0 (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) (⟨28193,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n218_0_0v (by simp) n218_0_0t1
private theorem n218_0_0j2 : SpanFeatureComponent (atomOwner ⟨218,by decide⟩) 0 (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) (⟨28193,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n218_0_0v (by simp) n218_0_0t2
private theorem n218_0_0j3 : SpanFeatureComponent (atomOwner ⟨218,by decide⟩) 0 (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) (⟨28193,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n218_0_0v (by simp) n218_0_0t3
private theorem n218_0_0j5 : SpanFeatureComponent (atomOwner ⟨218,by decide⟩) 0 (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) (⟨28193,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n218_0_0v (by simp) n218_0_0t5
private theorem n218_0_0j6 : SpanFeatureComponent (atomOwner ⟨218,by decide⟩) 0 (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) (⟨28193,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n218_0_0v (fun _ => activeSpan0) n218_0_0t6
private theorem n218_0_0j7 : SpanFeatureComponent (atomOwner ⟨218,by decide⟩) 0 (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) (⟨28193,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n218_0_0v (by simp) n218_0_0t7
private theorem n218_0_0j8 : SpanFeatureComponent (atomOwner ⟨218,by decide⟩) 0 (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) (⟨28193,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n218_0_0v (by simp) n218_0_0t8
private theorem n218_0_0j9 : SpanFeatureComponent (atomOwner ⟨218,by decide⟩) 0 (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) (⟨28193,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n218_0_0v (by simp) n218_0_0t9
private theorem n218_0_0j4 : SpanFeatureComponent (atomOwner ⟨218,by decide⟩) 0 (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) (⟨28193,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue218_valid endpointValue219_valid endpointPass218_4
private theorem n218_0_0j10 : SpanFeatureComponent (atomOwner ⟨218,by decide⟩) 0 (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) (⟨28193,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue218_valid endpointValue219_valid endpointPass218_10
theorem atomReplay218 : Numerics.SpanFeatureBounds (atomOwner ⟨218,by decide⟩) (atomSpan ⟨218,by decide⟩) (atomLeft ⟨218,by decide⟩) (atomRight ⟨218,by decide⟩) := by
  have hs : atomSpan ⟨218,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨218,by decide⟩ = (⟨1657319,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨218,by decide⟩ = (⟨28193,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n218_0_0j0
  · exact n218_0_0j1
  · exact n218_0_0j2
  · exact n218_0_0j3
  · exact n218_0_0j4
  · exact n218_0_0j5
  · exact n218_0_0j6
  · exact n218_0_0j7
  · exact n218_0_0j8
  · exact n218_0_0j9
  · exact n218_0_0j10
private theorem n219_0_0j0 : SpanFeatureComponent (atomOwner ⟨219,by decide⟩) 0 (⟨28193,28311552,by decide,by decide⟩ : ℚ) (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n219_0_0v (by simp) n219_0_0t0
private theorem n219_0_0j1 : SpanFeatureComponent (atomOwner ⟨219,by decide⟩) 0 (⟨28193,28311552,by decide,by decide⟩ : ℚ) (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n219_0_0v (by simp) n219_0_0t1
private theorem n219_0_0j2 : SpanFeatureComponent (atomOwner ⟨219,by decide⟩) 0 (⟨28193,28311552,by decide,by decide⟩ : ℚ) (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n219_0_0v (by simp) n219_0_0t2
private theorem n219_0_0j3 : SpanFeatureComponent (atomOwner ⟨219,by decide⟩) 0 (⟨28193,28311552,by decide,by decide⟩ : ℚ) (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n219_0_0v (by simp) n219_0_0t3
private theorem n219_0_0j5 : SpanFeatureComponent (atomOwner ⟨219,by decide⟩) 0 (⟨28193,28311552,by decide,by decide⟩ : ℚ) (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n219_0_0v (by simp) n219_0_0t5
private theorem n219_0_0j6 : SpanFeatureComponent (atomOwner ⟨219,by decide⟩) 0 (⟨28193,28311552,by decide,by decide⟩ : ℚ) (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n219_0_0v (fun _ => activeSpan0) n219_0_0t6
private theorem n219_0_0j7 : SpanFeatureComponent (atomOwner ⟨219,by decide⟩) 0 (⟨28193,28311552,by decide,by decide⟩ : ℚ) (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n219_0_0v (by simp) n219_0_0t7
private theorem n219_0_0j8 : SpanFeatureComponent (atomOwner ⟨219,by decide⟩) 0 (⟨28193,28311552,by decide,by decide⟩ : ℚ) (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n219_0_0v (by simp) n219_0_0t8
private theorem n219_0_0j9 : SpanFeatureComponent (atomOwner ⟨219,by decide⟩) 0 (⟨28193,28311552,by decide,by decide⟩ : ℚ) (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n219_0_0v (by simp) n219_0_0t9
private theorem n219_0_0j4 : SpanFeatureComponent (atomOwner ⟨219,by decide⟩) 0 (⟨28193,28311552,by decide,by decide⟩ : ℚ) (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue219_valid endpointValue220_valid endpointPass219_4
private theorem n219_0_0j10 : SpanFeatureComponent (atomOwner ⟨219,by decide⟩) 0 (⟨28193,28311552,by decide,by decide⟩ : ℚ) (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue219_valid endpointValue220_valid endpointPass219_10
theorem atomReplay219 : Numerics.SpanFeatureBounds (atomOwner ⟨219,by decide⟩) (atomSpan ⟨219,by decide⟩) (atomLeft ⟨219,by decide⟩) (atomRight ⟨219,by decide⟩) := by
  have hs : atomSpan ⟨219,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨219,by decide⟩ = (⟨28193,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨219,by decide⟩ = (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n219_0_0j0
  · exact n219_0_0j1
  · exact n219_0_0j2
  · exact n219_0_0j3
  · exact n219_0_0j4
  · exact n219_0_0j5
  · exact n219_0_0j6
  · exact n219_0_0j7
  · exact n219_0_0j8
  · exact n219_0_0j9
  · exact n219_0_0j10
private theorem n220_0_0j0 : SpanFeatureComponent (atomOwner ⟨220,by decide⟩) 0 (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) (⟨42439,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n220_0_0v (by simp) n220_0_0t0
private theorem n220_0_0j1 : SpanFeatureComponent (atomOwner ⟨220,by decide⟩) 0 (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) (⟨42439,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n220_0_0v (by simp) n220_0_0t1
private theorem n220_0_0j2 : SpanFeatureComponent (atomOwner ⟨220,by decide⟩) 0 (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) (⟨42439,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n220_0_0v (by simp) n220_0_0t2
private theorem n220_0_0j3 : SpanFeatureComponent (atomOwner ⟨220,by decide⟩) 0 (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) (⟨42439,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n220_0_0v (by simp) n220_0_0t3
private theorem n220_0_0j5 : SpanFeatureComponent (atomOwner ⟨220,by decide⟩) 0 (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) (⟨42439,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n220_0_0v (by simp) n220_0_0t5
private theorem n220_0_0j6 : SpanFeatureComponent (atomOwner ⟨220,by decide⟩) 0 (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) (⟨42439,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n220_0_0v (fun _ => activeSpan0) n220_0_0t6
private theorem n220_0_0j7 : SpanFeatureComponent (atomOwner ⟨220,by decide⟩) 0 (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) (⟨42439,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n220_0_0v (by simp) n220_0_0t7
private theorem n220_0_0j8 : SpanFeatureComponent (atomOwner ⟨220,by decide⟩) 0 (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) (⟨42439,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n220_0_0v (by simp) n220_0_0t8
private theorem n220_0_0j9 : SpanFeatureComponent (atomOwner ⟨220,by decide⟩) 0 (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) (⟨42439,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n220_0_0v (by simp) n220_0_0t9
private theorem n220_0_0j4 : SpanFeatureComponent (atomOwner ⟨220,by decide⟩) 0 (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) (⟨42439,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue220_valid endpointValue221_valid endpointPass220_4
private theorem n220_0_0j10 : SpanFeatureComponent (atomOwner ⟨220,by decide⟩) 0 (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) (⟨42439,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue220_valid endpointValue221_valid endpointPass220_10
theorem atomReplay220 : Numerics.SpanFeatureBounds (atomOwner ⟨220,by decide⟩) (atomSpan ⟨220,by decide⟩) (atomLeft ⟨220,by decide⟩) (atomRight ⟨220,by decide⟩) := by
  have hs : atomSpan ⟨220,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨220,by decide⟩ = (⟨45470971,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨220,by decide⟩ = (⟨42439,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n220_0_0j0
  · exact n220_0_0j1
  · exact n220_0_0j2
  · exact n220_0_0j3
  · exact n220_0_0j4
  · exact n220_0_0j5
  · exact n220_0_0j6
  · exact n220_0_0j7
  · exact n220_0_0j8
  · exact n220_0_0j9
  · exact n220_0_0j10
private theorem n221_0_0j0 : SpanFeatureComponent (atomOwner ⟨221,by decide⟩) 0 (⟨42439,41943040,by decide,by decide⟩ : ℚ) (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n221_0_0v (by simp) n221_0_0t0
private theorem n221_0_0j1 : SpanFeatureComponent (atomOwner ⟨221,by decide⟩) 0 (⟨42439,41943040,by decide,by decide⟩ : ℚ) (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n221_0_0v (by simp) n221_0_0t1
private theorem n221_0_0j2 : SpanFeatureComponent (atomOwner ⟨221,by decide⟩) 0 (⟨42439,41943040,by decide,by decide⟩ : ℚ) (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n221_0_0v (by simp) n221_0_0t2
private theorem n221_0_0j3 : SpanFeatureComponent (atomOwner ⟨221,by decide⟩) 0 (⟨42439,41943040,by decide,by decide⟩ : ℚ) (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n221_0_0v (by simp) n221_0_0t3
private theorem n221_0_0j5 : SpanFeatureComponent (atomOwner ⟨221,by decide⟩) 0 (⟨42439,41943040,by decide,by decide⟩ : ℚ) (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n221_0_0v (by simp) n221_0_0t5
private theorem n221_0_0j6 : SpanFeatureComponent (atomOwner ⟨221,by decide⟩) 0 (⟨42439,41943040,by decide,by decide⟩ : ℚ) (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n221_0_0v (fun _ => activeSpan0) n221_0_0t6
private theorem n221_0_0j7 : SpanFeatureComponent (atomOwner ⟨221,by decide⟩) 0 (⟨42439,41943040,by decide,by decide⟩ : ℚ) (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n221_0_0v (by simp) n221_0_0t7
private theorem n221_0_0j8 : SpanFeatureComponent (atomOwner ⟨221,by decide⟩) 0 (⟨42439,41943040,by decide,by decide⟩ : ℚ) (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n221_0_0v (by simp) n221_0_0t8
private theorem n221_0_0j9 : SpanFeatureComponent (atomOwner ⟨221,by decide⟩) 0 (⟨42439,41943040,by decide,by decide⟩ : ℚ) (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n221_0_0v (by simp) n221_0_0t9
private theorem n221_0_0j4 : SpanFeatureComponent (atomOwner ⟨221,by decide⟩) 0 (⟨42439,41943040,by decide,by decide⟩ : ℚ) (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue221_valid endpointValue222_valid endpointPass221_4
private theorem n221_0_0j10 : SpanFeatureComponent (atomOwner ⟨221,by decide⟩) 0 (⟨42439,41943040,by decide,by decide⟩ : ℚ) (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue221_valid endpointValue222_valid endpointPass221_10
theorem atomReplay221 : Numerics.SpanFeatureBounds (atomOwner ⟨221,by decide⟩) (atomSpan ⟨221,by decide⟩) (atomLeft ⟨221,by decide⟩) (atomRight ⟨221,by decide⟩) := by
  have hs : atomSpan ⟨221,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨221,by decide⟩ = (⟨42439,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨221,by decide⟩ = (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n221_0_0j0
  · exact n221_0_0j1
  · exact n221_0_0j2
  · exact n221_0_0j3
  · exact n221_0_0j4
  · exact n221_0_0j5
  · exact n221_0_0j6
  · exact n221_0_0j7
  · exact n221_0_0j8
  · exact n221_0_0j9
  · exact n221_0_0j10
private theorem n222_0_0j0 : SpanFeatureComponent (atomOwner ⟨222,by decide⟩) 0 (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) (⟨1421,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n222_0_0v (by simp) n222_0_0t0
private theorem n222_0_0j1 : SpanFeatureComponent (atomOwner ⟨222,by decide⟩) 0 (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) (⟨1421,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n222_0_0v (by simp) n222_0_0t1
private theorem n222_0_0j2 : SpanFeatureComponent (atomOwner ⟨222,by decide⟩) 0 (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) (⟨1421,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n222_0_0v (by simp) n222_0_0t2
private theorem n222_0_0j3 : SpanFeatureComponent (atomOwner ⟨222,by decide⟩) 0 (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) (⟨1421,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n222_0_0v (by simp) n222_0_0t3
private theorem n222_0_0j5 : SpanFeatureComponent (atomOwner ⟨222,by decide⟩) 0 (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) (⟨1421,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n222_0_0v (by simp) n222_0_0t5
private theorem n222_0_0j6 : SpanFeatureComponent (atomOwner ⟨222,by decide⟩) 0 (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) (⟨1421,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n222_0_0v (fun _ => activeSpan0) n222_0_0t6
private theorem n222_0_0j7 : SpanFeatureComponent (atomOwner ⟨222,by decide⟩) 0 (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) (⟨1421,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n222_0_0v (by simp) n222_0_0t7
private theorem n222_0_0j8 : SpanFeatureComponent (atomOwner ⟨222,by decide⟩) 0 (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) (⟨1421,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n222_0_0v (by simp) n222_0_0t8
private theorem n222_0_0j9 : SpanFeatureComponent (atomOwner ⟨222,by decide⟩) 0 (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) (⟨1421,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n222_0_0v (by simp) n222_0_0t9
private theorem n222_0_0j4 : SpanFeatureComponent (atomOwner ⟨222,by decide⟩) 0 (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) (⟨1421,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue222_valid endpointValue223_valid endpointPass222_4
private theorem n222_0_0j10 : SpanFeatureComponent (atomOwner ⟨222,by decide⟩) 0 (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) (⟨1421,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue222_valid endpointValue223_valid endpointPass222_10
theorem atomReplay222 : Numerics.SpanFeatureBounds (atomOwner ⟨222,by decide⟩) (atomSpan ⟨222,by decide⟩) (atomLeft ⟨222,by decide⟩) (atomRight ⟨222,by decide⟩) := by
  have hs : atomSpan ⟨222,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨222,by decide⟩ = (⟨46198241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨222,by decide⟩ = (⟨1421,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n222_0_0j0
  · exact n222_0_0j1
  · exact n222_0_0j2
  · exact n222_0_0j3
  · exact n222_0_0j4
  · exact n222_0_0j5
  · exact n222_0_0j6
  · exact n222_0_0j7
  · exact n222_0_0j8
  · exact n222_0_0j9
  · exact n222_0_0j10
private theorem n223_0_0j0 : SpanFeatureComponent (atomOwner ⟨223,by decide⟩) 0 (⟨1421,1382400,by decide,by decide⟩ : ℚ) (⟨69525,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n223_0_0v (by simp) n223_0_0t0
private theorem n223_0_0j1 : SpanFeatureComponent (atomOwner ⟨223,by decide⟩) 0 (⟨1421,1382400,by decide,by decide⟩ : ℚ) (⟨69525,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n223_0_0v (by simp) n223_0_0t1
private theorem n223_0_0j2 : SpanFeatureComponent (atomOwner ⟨223,by decide⟩) 0 (⟨1421,1382400,by decide,by decide⟩ : ℚ) (⟨69525,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n223_0_0v (by simp) n223_0_0t2
private theorem n223_0_0j3 : SpanFeatureComponent (atomOwner ⟨223,by decide⟩) 0 (⟨1421,1382400,by decide,by decide⟩ : ℚ) (⟨69525,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n223_0_0v (by simp) n223_0_0t3
private theorem n223_0_0j5 : SpanFeatureComponent (atomOwner ⟨223,by decide⟩) 0 (⟨1421,1382400,by decide,by decide⟩ : ℚ) (⟨69525,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n223_0_0v (by simp) n223_0_0t5
private theorem n223_0_0j6 : SpanFeatureComponent (atomOwner ⟨223,by decide⟩) 0 (⟨1421,1382400,by decide,by decide⟩ : ℚ) (⟨69525,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n223_0_0v (fun _ => activeSpan0) n223_0_0t6
private theorem n223_0_0j7 : SpanFeatureComponent (atomOwner ⟨223,by decide⟩) 0 (⟨1421,1382400,by decide,by decide⟩ : ℚ) (⟨69525,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n223_0_0v (by simp) n223_0_0t7
private theorem n223_0_0j8 : SpanFeatureComponent (atomOwner ⟨223,by decide⟩) 0 (⟨1421,1382400,by decide,by decide⟩ : ℚ) (⟨69525,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n223_0_0v (by simp) n223_0_0t8
private theorem n223_0_0j9 : SpanFeatureComponent (atomOwner ⟨223,by decide⟩) 0 (⟨1421,1382400,by decide,by decide⟩ : ℚ) (⟨69525,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n223_0_0v (by simp) n223_0_0t9
private theorem n223_0_0j4 : SpanFeatureComponent (atomOwner ⟨223,by decide⟩) 0 (⟨1421,1382400,by decide,by decide⟩ : ℚ) (⟨69525,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue223_valid endpointValue224_valid endpointPass223_4
private theorem n223_0_0j10 : SpanFeatureComponent (atomOwner ⟨223,by decide⟩) 0 (⟨1421,1382400,by decide,by decide⟩ : ℚ) (⟨69525,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue223_valid endpointValue224_valid endpointPass223_10
theorem atomReplay223 : Numerics.SpanFeatureBounds (atomOwner ⟨223,by decide⟩) (atomSpan ⟨223,by decide⟩) (atomLeft ⟨223,by decide⟩) (atomRight ⟨223,by decide⟩) := by
  have hs : atomSpan ⟨223,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨223,by decide⟩ = (⟨1421,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨223,by decide⟩ = (⟨69525,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n223_0_0j0
  · exact n223_0_0j1
  · exact n223_0_0j2
  · exact n223_0_0j3
  · exact n223_0_0j4
  · exact n223_0_0j5
  · exact n223_0_0j6
  · exact n223_0_0j7
  · exact n223_0_0j8
  · exact n223_0_0j9
  · exact n223_0_0j10

theorem replayPart6 : CoversIndices AtomReplayed 192 224 := by
  refine coversIndices_of_fin (P := AtomReplayed) 192 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay192
  · intro h
    exact atomReplay193
  · intro h
    exact atomReplay194
  · intro h
    exact atomReplay195
  · intro h
    exact atomReplay196
  · intro h
    exact atomReplay197
  · intro h
    exact atomReplay198
  · intro h
    exact atomReplay199
  · intro h
    exact atomReplay200
  · intro h
    exact atomReplay201
  · intro h
    exact atomReplay202
  · intro h
    exact atomReplay203
  · intro h
    exact atomReplay204
  · intro h
    exact atomReplay205
  · intro h
    exact atomReplay206
  · intro h
    exact atomReplay207
  · intro h
    exact atomReplay208
  · intro h
    exact atomReplay209
  · intro h
    exact atomReplay210
  · intro h
    exact atomReplay211
  · intro h
    exact atomReplay212
  · intro h
    exact atomReplay213
  · intro h
    exact atomReplay214
  · intro h
    exact atomReplay215
  · intro h
    exact atomReplay216
  · intro h
    exact atomReplay217
  · intro h
    exact atomReplay218
  · intro h
    exact atomReplay219
  · intro h
    exact atomReplay220
  · intro h
    exact atomReplay221
  · intro h
    exact atomReplay222
  · intro h
    exact atomReplay223
end Frankl.CertificateFeature
