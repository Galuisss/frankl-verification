import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part031
import Frankl.CertificateFeatureReplay.Part029
import Frankl.CertificateActiveSets.Part019
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part010
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n992_0_0j0 : SpanFeatureComponent (atomOwner ⟨992,by decide⟩) 79 (⟨35382727,88473600,by decide,by decide⟩ : ℚ) (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n992_0_0v (by simp) n992_0_0t0
private theorem n992_0_0j1 : SpanFeatureComponent (atomOwner ⟨992,by decide⟩) 79 (⟨35382727,88473600,by decide,by decide⟩ : ℚ) (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n992_0_0v (by simp) n992_0_0t1
private theorem n992_0_0j2 : SpanFeatureComponent (atomOwner ⟨992,by decide⟩) 79 (⟨35382727,88473600,by decide,by decide⟩ : ℚ) (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n992_0_0v (by simp) n992_0_0t2
private theorem n992_0_0j3 : SpanFeatureComponent (atomOwner ⟨992,by decide⟩) 79 (⟨35382727,88473600,by decide,by decide⟩ : ℚ) (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n992_0_0v (by simp) n992_0_0t3
private theorem n992_0_0j5 : SpanFeatureComponent (atomOwner ⟨992,by decide⟩) 79 (⟨35382727,88473600,by decide,by decide⟩ : ℚ) (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n992_0_0v (by simp) n992_0_0t5
private theorem n992_0_0j6 : SpanFeatureComponent (atomOwner ⟨992,by decide⟩) 79 (⟨35382727,88473600,by decide,by decide⟩ : ℚ) (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n992_0_0v (fun _ => activeSpan79) n992_0_0t6
private theorem n992_0_0j7 : SpanFeatureComponent (atomOwner ⟨992,by decide⟩) 79 (⟨35382727,88473600,by decide,by decide⟩ : ℚ) (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n992_0_0v (by simp) n992_0_0t7
private theorem n992_0_0j8 : SpanFeatureComponent (atomOwner ⟨992,by decide⟩) 79 (⟨35382727,88473600,by decide,by decide⟩ : ℚ) (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n992_0_0v (by simp) n992_0_0t8
private theorem n992_0_0j9 : SpanFeatureComponent (atomOwner ⟨992,by decide⟩) 79 (⟨35382727,88473600,by decide,by decide⟩ : ℚ) (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n992_0_0v (by simp) n992_0_0t9
private theorem n992_0_0j4 : SpanFeatureComponent (atomOwner ⟨992,by decide⟩) 79 (⟨35382727,88473600,by decide,by decide⟩ : ℚ) (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue992_valid endpointValue993_valid endpointPass992_4
private theorem n992_0_0j10 : SpanFeatureComponent (atomOwner ⟨992,by decide⟩) 79 (⟨35382727,88473600,by decide,by decide⟩ : ℚ) (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue992_valid endpointValue993_valid endpointPass992_10
theorem atomReplay992 : Numerics.SpanFeatureBounds (atomOwner ⟨992,by decide⟩) (atomSpan ⟨992,by decide⟩) (atomLeft ⟨992,by decide⟩) (atomRight ⟨992,by decide⟩) := by
  have hs : atomSpan ⟨992,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨992,by decide⟩ = (⟨35382727,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨992,by decide⟩ = (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n992_0_0j0
  · exact n992_0_0j1
  · exact n992_0_0j2
  · exact n992_0_0j3
  · exact n992_0_0j4
  · exact n992_0_0j5
  · exact n992_0_0j6
  · exact n992_0_0j7
  · exact n992_0_0j8
  · exact n992_0_0j9
  · exact n992_0_0j10
private theorem n993_0_0j0 : SpanFeatureComponent (atomOwner ⟨993,by decide⟩) 79 (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) (⟨83871257,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n993_0_0v (by simp) n993_0_0t0
private theorem n993_0_0j1 : SpanFeatureComponent (atomOwner ⟨993,by decide⟩) 79 (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) (⟨83871257,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n993_0_0v (by simp) n993_0_0t1
private theorem n993_0_0j2 : SpanFeatureComponent (atomOwner ⟨993,by decide⟩) 79 (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) (⟨83871257,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n993_0_0v (by simp) n993_0_0t2
private theorem n993_0_0j3 : SpanFeatureComponent (atomOwner ⟨993,by decide⟩) 79 (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) (⟨83871257,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n993_0_0v (by simp) n993_0_0t3
private theorem n993_0_0j5 : SpanFeatureComponent (atomOwner ⟨993,by decide⟩) 79 (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) (⟨83871257,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n993_0_0v (by simp) n993_0_0t5
private theorem n993_0_0j6 : SpanFeatureComponent (atomOwner ⟨993,by decide⟩) 79 (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) (⟨83871257,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n993_0_0v (fun _ => activeSpan79) n993_0_0t6
private theorem n993_0_0j7 : SpanFeatureComponent (atomOwner ⟨993,by decide⟩) 79 (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) (⟨83871257,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n993_0_0v (by simp) n993_0_0t7
private theorem n993_0_0j8 : SpanFeatureComponent (atomOwner ⟨993,by decide⟩) 79 (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) (⟨83871257,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n993_0_0v (by simp) n993_0_0t8
private theorem n993_0_0j9 : SpanFeatureComponent (atomOwner ⟨993,by decide⟩) 79 (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) (⟨83871257,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n993_0_0v (by simp) n993_0_0t9
private theorem n993_0_0j4 : SpanFeatureComponent (atomOwner ⟨993,by decide⟩) 79 (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) (⟨83871257,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue993_valid endpointValue994_valid endpointPass993_4
private theorem n993_0_0j10 : SpanFeatureComponent (atomOwner ⟨993,by decide⟩) 79 (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) (⟨83871257,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue993_valid endpointValue994_valid endpointPass993_10
theorem atomReplay993 : Numerics.SpanFeatureBounds (atomOwner ⟨993,by decide⟩) (atomSpan ⟨993,by decide⟩) (atomLeft ⟨993,by decide⟩) (atomRight ⟨993,by decide⟩) := by
  have hs : atomSpan ⟨993,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨993,by decide⟩ = (⟨3623214971,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨993,by decide⟩ = (⟨83871257,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n993_0_0j0
  · exact n993_0_0j1
  · exact n993_0_0j2
  · exact n993_0_0j3
  · exact n993_0_0j4
  · exact n993_0_0j5
  · exact n993_0_0j6
  · exact n993_0_0j7
  · exact n993_0_0j8
  · exact n993_0_0j9
  · exact n993_0_0j10
private theorem n994_0_0j0 : SpanFeatureComponent (atomOwner ⟨994,by decide⟩) 79 (⟨83871257,209715200,by decide,by decide⟩ : ℚ) (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n994_0_0v (by simp) n994_0_0t0
private theorem n994_0_0j1 : SpanFeatureComponent (atomOwner ⟨994,by decide⟩) 79 (⟨83871257,209715200,by decide,by decide⟩ : ℚ) (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n994_0_0v (by simp) n994_0_0t1
private theorem n994_0_0j2 : SpanFeatureComponent (atomOwner ⟨994,by decide⟩) 79 (⟨83871257,209715200,by decide,by decide⟩ : ℚ) (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n994_0_0v (by simp) n994_0_0t2
private theorem n994_0_0j3 : SpanFeatureComponent (atomOwner ⟨994,by decide⟩) 79 (⟨83871257,209715200,by decide,by decide⟩ : ℚ) (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n994_0_0v (by simp) n994_0_0t3
private theorem n994_0_0j5 : SpanFeatureComponent (atomOwner ⟨994,by decide⟩) 79 (⟨83871257,209715200,by decide,by decide⟩ : ℚ) (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n994_0_0v (by simp) n994_0_0t5
private theorem n994_0_0j6 : SpanFeatureComponent (atomOwner ⟨994,by decide⟩) 79 (⟨83871257,209715200,by decide,by decide⟩ : ℚ) (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n994_0_0v (fun _ => activeSpan79) n994_0_0t6
private theorem n994_0_0j7 : SpanFeatureComponent (atomOwner ⟨994,by decide⟩) 79 (⟨83871257,209715200,by decide,by decide⟩ : ℚ) (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n994_0_0v (by simp) n994_0_0t7
private theorem n994_0_0j8 : SpanFeatureComponent (atomOwner ⟨994,by decide⟩) 79 (⟨83871257,209715200,by decide,by decide⟩ : ℚ) (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n994_0_0v (by simp) n994_0_0t8
private theorem n994_0_0j9 : SpanFeatureComponent (atomOwner ⟨994,by decide⟩) 79 (⟨83871257,209715200,by decide,by decide⟩ : ℚ) (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n994_0_0v (by simp) n994_0_0t9
private theorem n994_0_0j4 : SpanFeatureComponent (atomOwner ⟨994,by decide⟩) 79 (⟨83871257,209715200,by decide,by decide⟩ : ℚ) (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue994_valid endpointValue995_valid endpointPass994_4
private theorem n994_0_0j10 : SpanFeatureComponent (atomOwner ⟨994,by decide⟩) 79 (⟨83871257,209715200,by decide,by decide⟩ : ℚ) (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue994_valid endpointValue995_valid endpointPass994_10
theorem atomReplay994 : Numerics.SpanFeatureBounds (atomOwner ⟨994,by decide⟩) (atomSpan ⟨994,by decide⟩) (atomLeft ⟨994,by decide⟩) (atomRight ⟨994,by decide⟩) := by
  have hs : atomSpan ⟨994,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨994,by decide⟩ = (⟨83871257,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨994,by decide⟩ = (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n994_0_0j0
  · exact n994_0_0j1
  · exact n994_0_0j2
  · exact n994_0_0j3
  · exact n994_0_0j4
  · exact n994_0_0j5
  · exact n994_0_0j6
  · exact n994_0_0j7
  · exact n994_0_0j8
  · exact n994_0_0j9
  · exact n994_0_0j10
private theorem n995_0_0j0 : SpanFeatureComponent (atomOwner ⟨995,by decide⟩) 79 (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) (⟨56613809,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n995_0_0v (by simp) n995_0_0t0
private theorem n995_0_0j1 : SpanFeatureComponent (atomOwner ⟨995,by decide⟩) 79 (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) (⟨56613809,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n995_0_0v (by simp) n995_0_0t1
private theorem n995_0_0j2 : SpanFeatureComponent (atomOwner ⟨995,by decide⟩) 79 (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) (⟨56613809,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n995_0_0v (by simp) n995_0_0t2
private theorem n995_0_0j3 : SpanFeatureComponent (atomOwner ⟨995,by decide⟩) 79 (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) (⟨56613809,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n995_0_0v (by simp) n995_0_0t3
private theorem n995_0_0j5 : SpanFeatureComponent (atomOwner ⟨995,by decide⟩) 79 (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) (⟨56613809,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n995_0_0v (by simp) n995_0_0t5
private theorem n995_0_0j6 : SpanFeatureComponent (atomOwner ⟨995,by decide⟩) 79 (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) (⟨56613809,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n995_0_0v (fun _ => activeSpan79) n995_0_0t6
private theorem n995_0_0j7 : SpanFeatureComponent (atomOwner ⟨995,by decide⟩) 79 (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) (⟨56613809,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n995_0_0v (by simp) n995_0_0t7
private theorem n995_0_0j8 : SpanFeatureComponent (atomOwner ⟨995,by decide⟩) 79 (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) (⟨56613809,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n995_0_0v (by simp) n995_0_0t8
private theorem n995_0_0j9 : SpanFeatureComponent (atomOwner ⟨995,by decide⟩) 79 (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) (⟨56613809,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n995_0_0v (by simp) n995_0_0t9
private theorem n995_0_0j4 : SpanFeatureComponent (atomOwner ⟨995,by decide⟩) 79 (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) (⟨56613809,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue995_valid endpointValue996_valid endpointPass995_4
private theorem n995_0_0j10 : SpanFeatureComponent (atomOwner ⟨995,by decide⟩) 79 (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) (⟨56613809,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue995_valid endpointValue996_valid endpointPass995_10
theorem atomReplay995 : Numerics.SpanFeatureBounds (atomOwner ⟨995,by decide⟩) (atomSpan ⟨995,by decide⟩) (atomLeft ⟨995,by decide⟩) (atomRight ⟨995,by decide⟩) := by
  have hs : atomSpan ⟨995,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨995,by decide⟩ = (⟨18116306189,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨995,by decide⟩ = (⟨56613809,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n995_0_0j0
  · exact n995_0_0j1
  · exact n995_0_0j2
  · exact n995_0_0j3
  · exact n995_0_0j4
  · exact n995_0_0j5
  · exact n995_0_0j6
  · exact n995_0_0j7
  · exact n995_0_0j8
  · exact n995_0_0j9
  · exact n995_0_0j10
private theorem n996_0_0j0 : SpanFeatureComponent (atomOwner ⟨996,by decide⟩) 79 (⟨56613809,141557760,by decide,by decide⟩ : ℚ) (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n996_0_0v (by simp) n996_0_0t0
private theorem n996_0_0j1 : SpanFeatureComponent (atomOwner ⟨996,by decide⟩) 79 (⟨56613809,141557760,by decide,by decide⟩ : ℚ) (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n996_0_0v (by simp) n996_0_0t1
private theorem n996_0_0j2 : SpanFeatureComponent (atomOwner ⟨996,by decide⟩) 79 (⟨56613809,141557760,by decide,by decide⟩ : ℚ) (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n996_0_0v (by simp) n996_0_0t2
private theorem n996_0_0j3 : SpanFeatureComponent (atomOwner ⟨996,by decide⟩) 79 (⟨56613809,141557760,by decide,by decide⟩ : ℚ) (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n996_0_0v (by simp) n996_0_0t3
private theorem n996_0_0j5 : SpanFeatureComponent (atomOwner ⟨996,by decide⟩) 79 (⟨56613809,141557760,by decide,by decide⟩ : ℚ) (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n996_0_0v (by simp) n996_0_0t5
private theorem n996_0_0j6 : SpanFeatureComponent (atomOwner ⟨996,by decide⟩) 79 (⟨56613809,141557760,by decide,by decide⟩ : ℚ) (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n996_0_0v (fun _ => activeSpan79) n996_0_0t6
private theorem n996_0_0j7 : SpanFeatureComponent (atomOwner ⟨996,by decide⟩) 79 (⟨56613809,141557760,by decide,by decide⟩ : ℚ) (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n996_0_0v (by simp) n996_0_0t7
private theorem n996_0_0j8 : SpanFeatureComponent (atomOwner ⟨996,by decide⟩) 79 (⟨56613809,141557760,by decide,by decide⟩ : ℚ) (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n996_0_0v (by simp) n996_0_0t8
private theorem n996_0_0j9 : SpanFeatureComponent (atomOwner ⟨996,by decide⟩) 79 (⟨56613809,141557760,by decide,by decide⟩ : ℚ) (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n996_0_0v (by simp) n996_0_0t9
private theorem n996_0_0j4 : SpanFeatureComponent (atomOwner ⟨996,by decide⟩) 79 (⟨56613809,141557760,by decide,by decide⟩ : ℚ) (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue996_valid endpointValue997_valid endpointPass996_4
private theorem n996_0_0j10 : SpanFeatureComponent (atomOwner ⟨996,by decide⟩) 79 (⟨56613809,141557760,by decide,by decide⟩ : ℚ) (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue996_valid endpointValue997_valid endpointPass996_10
theorem atomReplay996 : Numerics.SpanFeatureBounds (atomOwner ⟨996,by decide⟩) (atomSpan ⟨996,by decide⟩) (atomLeft ⟨996,by decide⟩) (atomRight ⟨996,by decide⟩) := by
  have hs : atomSpan ⟨996,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨996,by decide⟩ = (⟨56613809,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨996,by decide⟩ = (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n996_0_0j0
  · exact n996_0_0j1
  · exact n996_0_0j2
  · exact n996_0_0j3
  · exact n996_0_0j4
  · exact n996_0_0j5
  · exact n996_0_0j6
  · exact n996_0_0j7
  · exact n996_0_0j8
  · exact n996_0_0j9
  · exact n996_0_0j10
private theorem n997_0_0j0 : SpanFeatureComponent (atomOwner ⟨997,by decide⟩) 79 (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n997_0_0v (by simp) n997_0_0t0
private theorem n997_0_0j1 : SpanFeatureComponent (atomOwner ⟨997,by decide⟩) 79 (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n997_0_0v (by simp) n997_0_0t1
private theorem n997_0_0j2 : SpanFeatureComponent (atomOwner ⟨997,by decide⟩) 79 (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n997_0_0v (by simp) n997_0_0t2
private theorem n997_0_0j3 : SpanFeatureComponent (atomOwner ⟨997,by decide⟩) 79 (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n997_0_0v (by simp) n997_0_0t3
private theorem n997_0_0j5 : SpanFeatureComponent (atomOwner ⟨997,by decide⟩) 79 (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n997_0_0v (by simp) n997_0_0t5
private theorem n997_0_0j6 : SpanFeatureComponent (atomOwner ⟨997,by decide⟩) 79 (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n997_0_0v (fun _ => activeSpan79) n997_0_0t6
private theorem n997_0_0j7 : SpanFeatureComponent (atomOwner ⟨997,by decide⟩) 79 (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n997_0_0v (by simp) n997_0_0t7
private theorem n997_0_0j8 : SpanFeatureComponent (atomOwner ⟨997,by decide⟩) 79 (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n997_0_0v (by simp) n997_0_0t8
private theorem n997_0_0j9 : SpanFeatureComponent (atomOwner ⟨997,by decide⟩) 79 (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n997_0_0v (by simp) n997_0_0t9
private theorem n997_0_0j4 : SpanFeatureComponent (atomOwner ⟨997,by decide⟩) 79 (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue997_valid endpointValue998_valid endpointPass997_4
private theorem n997_0_0j10 : SpanFeatureComponent (atomOwner ⟨997,by decide⟩) 79 (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue997_valid endpointValue998_valid endpointPass997_10
theorem atomReplay997 : Numerics.SpanFeatureBounds (atomOwner ⟨997,by decide⟩) (atomSpan ⟨997,by decide⟩) (atomLeft ⟨997,by decide⟩) (atomRight ⟨997,by decide⟩) := by
  have hs : atomSpan ⟨997,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨997,by decide⟩ = (⟨670982577,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨997,by decide⟩ = (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n997_0_0j0
  · exact n997_0_0j1
  · exact n997_0_0j2
  · exact n997_0_0j3
  · exact n997_0_0j4
  · exact n997_0_0j5
  · exact n997_0_0j6
  · exact n997_0_0j7
  · exact n997_0_0j8
  · exact n997_0_0j9
  · exact n997_0_0j10
private theorem n998_0_0j0 : SpanFeatureComponent (atomOwner ⟨998,by decide⟩) 79 (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n998_0_0v (by simp) n998_0_0t0
private theorem n998_0_0j1 : SpanFeatureComponent (atomOwner ⟨998,by decide⟩) 79 (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n998_0_0v (by simp) n998_0_0t1
private theorem n998_0_0j2 : SpanFeatureComponent (atomOwner ⟨998,by decide⟩) 79 (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n998_0_0v (by simp) n998_0_0t2
private theorem n998_0_0j3 : SpanFeatureComponent (atomOwner ⟨998,by decide⟩) 79 (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n998_0_0v (by simp) n998_0_0t3
private theorem n998_0_0j5 : SpanFeatureComponent (atomOwner ⟨998,by decide⟩) 79 (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n998_0_0v (by simp) n998_0_0t5
private theorem n998_0_0j6 : SpanFeatureComponent (atomOwner ⟨998,by decide⟩) 79 (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n998_0_0v (fun _ => activeSpan79) n998_0_0t6
private theorem n998_0_0j7 : SpanFeatureComponent (atomOwner ⟨998,by decide⟩) 79 (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n998_0_0v (by simp) n998_0_0t7
private theorem n998_0_0j8 : SpanFeatureComponent (atomOwner ⟨998,by decide⟩) 79 (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n998_0_0v (by simp) n998_0_0t8
private theorem n998_0_0j9 : SpanFeatureComponent (atomOwner ⟨998,by decide⟩) 79 (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n998_0_0v (by simp) n998_0_0t9
private theorem n998_0_0j4 : SpanFeatureComponent (atomOwner ⟨998,by decide⟩) 79 (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue998_valid endpointValue999_valid endpointPass998_4
private theorem n998_0_0j10 : SpanFeatureComponent (atomOwner ⟨998,by decide⟩) 79 (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue998_valid endpointValue999_valid endpointPass998_10
theorem atomReplay998 : Numerics.SpanFeatureBounds (atomOwner ⟨998,by decide⟩) (atomSpan ⟨998,by decide⟩) (atomLeft ⟨998,by decide⟩) (atomRight ⟨998,by decide⟩) := by
  have hs : atomSpan ⟨998,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨998,by decide⟩ = (⟨452915957,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨998,by decide⟩ = (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n998_0_0j0
  · exact n998_0_0j1
  · exact n998_0_0j2
  · exact n998_0_0j3
  · exact n998_0_0j4
  · exact n998_0_0j5
  · exact n998_0_0j6
  · exact n998_0_0j7
  · exact n998_0_0j8
  · exact n998_0_0j9
  · exact n998_0_0j10
private theorem n999_0_0j0 : SpanFeatureComponent (atomOwner ⟨999,by decide⟩) 79 (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) (⟨163817,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n999_0_0v (by simp) n999_0_0t0
private theorem n999_0_0j1 : SpanFeatureComponent (atomOwner ⟨999,by decide⟩) 79 (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) (⟨163817,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n999_0_0v (by simp) n999_0_0t1
private theorem n999_0_0j2 : SpanFeatureComponent (atomOwner ⟨999,by decide⟩) 79 (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) (⟨163817,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n999_0_0v (by simp) n999_0_0t2
private theorem n999_0_0j3 : SpanFeatureComponent (atomOwner ⟨999,by decide⟩) 79 (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) (⟨163817,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n999_0_0v (by simp) n999_0_0t3
private theorem n999_0_0j5 : SpanFeatureComponent (atomOwner ⟨999,by decide⟩) 79 (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) (⟨163817,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n999_0_0v (by simp) n999_0_0t5
private theorem n999_0_0j6 : SpanFeatureComponent (atomOwner ⟨999,by decide⟩) 79 (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) (⟨163817,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n999_0_0v (fun _ => activeSpan79) n999_0_0t6
private theorem n999_0_0j7 : SpanFeatureComponent (atomOwner ⟨999,by decide⟩) 79 (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) (⟨163817,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n999_0_0v (by simp) n999_0_0t7
private theorem n999_0_0j8 : SpanFeatureComponent (atomOwner ⟨999,by decide⟩) 79 (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) (⟨163817,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n999_0_0v (by simp) n999_0_0t8
private theorem n999_0_0j9 : SpanFeatureComponent (atomOwner ⟨999,by decide⟩) 79 (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) (⟨163817,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n999_0_0v (by simp) n999_0_0t9
private theorem n999_0_0j4 : SpanFeatureComponent (atomOwner ⟨999,by decide⟩) 79 (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) (⟨163817,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue999_valid endpointValue1000_valid endpointPass999_4
private theorem n999_0_0j10 : SpanFeatureComponent (atomOwner ⟨999,by decide⟩) 79 (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) (⟨163817,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue999_valid endpointValue1000_valid endpointPass999_10
theorem atomReplay999 : Numerics.SpanFeatureBounds (atomOwner ⟨999,by decide⟩) (atomSpan ⟨999,by decide⟩) (atomLeft ⟨999,by decide⟩) (atomRight ⟨999,by decide⟩) := by
  have hs : atomSpan ⟨999,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨999,by decide⟩ = (⟨18116744977,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨999,by decide⟩ = (⟨163817,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n999_0_0j0
  · exact n999_0_0j1
  · exact n999_0_0j2
  · exact n999_0_0j3
  · exact n999_0_0j4
  · exact n999_0_0j5
  · exact n999_0_0j6
  · exact n999_0_0j7
  · exact n999_0_0j8
  · exact n999_0_0j9
  · exact n999_0_0j10
private theorem n1000_0_0j0 : SpanFeatureComponent (atomOwner ⟨1000,by decide⟩) 79 (⟨163817,409600,by decide,by decide⟩ : ℚ) (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1000_0_0v (by simp) n1000_0_0t0
private theorem n1000_0_0j1 : SpanFeatureComponent (atomOwner ⟨1000,by decide⟩) 79 (⟨163817,409600,by decide,by decide⟩ : ℚ) (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1000_0_0v (by simp) n1000_0_0t1
private theorem n1000_0_0j2 : SpanFeatureComponent (atomOwner ⟨1000,by decide⟩) 79 (⟨163817,409600,by decide,by decide⟩ : ℚ) (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1000_0_0v (by simp) n1000_0_0t2
private theorem n1000_0_0j3 : SpanFeatureComponent (atomOwner ⟨1000,by decide⟩) 79 (⟨163817,409600,by decide,by decide⟩ : ℚ) (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1000_0_0v (by simp) n1000_0_0t3
private theorem n1000_0_0j5 : SpanFeatureComponent (atomOwner ⟨1000,by decide⟩) 79 (⟨163817,409600,by decide,by decide⟩ : ℚ) (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1000_0_0v (by simp) n1000_0_0t5
private theorem n1000_0_0j6 : SpanFeatureComponent (atomOwner ⟨1000,by decide⟩) 79 (⟨163817,409600,by decide,by decide⟩ : ℚ) (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1000_0_0v (fun _ => activeSpan79) n1000_0_0t6
private theorem n1000_0_0j7 : SpanFeatureComponent (atomOwner ⟨1000,by decide⟩) 79 (⟨163817,409600,by decide,by decide⟩ : ℚ) (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1000_0_0v (by simp) n1000_0_0t7
private theorem n1000_0_0j8 : SpanFeatureComponent (atomOwner ⟨1000,by decide⟩) 79 (⟨163817,409600,by decide,by decide⟩ : ℚ) (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1000_0_0v (by simp) n1000_0_0t8
private theorem n1000_0_0j9 : SpanFeatureComponent (atomOwner ⟨1000,by decide⟩) 79 (⟨163817,409600,by decide,by decide⟩ : ℚ) (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1000_0_0v (by simp) n1000_0_0t9
private theorem n1000_0_0j4 : SpanFeatureComponent (atomOwner ⟨1000,by decide⟩) 79 (⟨163817,409600,by decide,by decide⟩ : ℚ) (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1000_valid endpointValue1001_valid endpointPass1000_4
private theorem n1000_0_0j10 : SpanFeatureComponent (atomOwner ⟨1000,by decide⟩) 79 (⟨163817,409600,by decide,by decide⟩ : ℚ) (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1000_valid endpointValue1001_valid endpointPass1000_10
theorem atomReplay1000 : Numerics.SpanFeatureBounds (atomOwner ⟨1000,by decide⟩) (atomSpan ⟨1000,by decide⟩) (atomLeft ⟨1000,by decide⟩) (atomRight ⟨1000,by decide⟩) := by
  have hs : atomSpan ⟨1000,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1000,by decide⟩ = (⟨163817,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1000,by decide⟩ = (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1000_0_0j0
  · exact n1000_0_0j1
  · exact n1000_0_0j2
  · exact n1000_0_0j3
  · exact n1000_0_0j4
  · exact n1000_0_0j5
  · exact n1000_0_0j6
  · exact n1000_0_0j7
  · exact n1000_0_0j8
  · exact n1000_0_0j9
  · exact n1000_0_0j10
private theorem n1001_0_0j0 : SpanFeatureComponent (atomOwner ⟨1001,by decide⟩) 79 (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1001_0_0v (by simp) n1001_0_0t0
private theorem n1001_0_0j1 : SpanFeatureComponent (atomOwner ⟨1001,by decide⟩) 79 (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1001_0_0v (by simp) n1001_0_0t1
private theorem n1001_0_0j2 : SpanFeatureComponent (atomOwner ⟨1001,by decide⟩) 79 (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1001_0_0v (by simp) n1001_0_0t2
private theorem n1001_0_0j3 : SpanFeatureComponent (atomOwner ⟨1001,by decide⟩) 79 (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1001_0_0v (by simp) n1001_0_0t3
private theorem n1001_0_0j5 : SpanFeatureComponent (atomOwner ⟨1001,by decide⟩) 79 (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1001_0_0v (by simp) n1001_0_0t5
private theorem n1001_0_0j6 : SpanFeatureComponent (atomOwner ⟨1001,by decide⟩) 79 (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1001_0_0v (fun _ => activeSpan79) n1001_0_0t6
private theorem n1001_0_0j7 : SpanFeatureComponent (atomOwner ⟨1001,by decide⟩) 79 (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1001_0_0v (by simp) n1001_0_0t7
private theorem n1001_0_0j8 : SpanFeatureComponent (atomOwner ⟨1001,by decide⟩) 79 (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1001_0_0v (by simp) n1001_0_0t8
private theorem n1001_0_0j9 : SpanFeatureComponent (atomOwner ⟨1001,by decide⟩) 79 (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1001_0_0v (by simp) n1001_0_0t9
private theorem n1001_0_0j4 : SpanFeatureComponent (atomOwner ⟨1001,by decide⟩) 79 (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1001_valid endpointValue1002_valid endpointPass1001_4
private theorem n1001_0_0j10 : SpanFeatureComponent (atomOwner ⟨1001,by decide⟩) 79 (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1001_valid endpointValue1002_valid endpointPass1001_10
theorem atomReplay1001 : Numerics.SpanFeatureBounds (atomOwner ⟨1001,by decide⟩) (atomSpan ⟨1001,by decide⟩) (atomLeft ⟨1001,by decide⟩) (atomRight ⟨1001,by decide⟩) := by
  have hs : atomSpan ⟨1001,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1001,by decide⟩ = (⟨3623390467,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1001,by decide⟩ = (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1001_0_0j0
  · exact n1001_0_0j1
  · exact n1001_0_0j2
  · exact n1001_0_0j3
  · exact n1001_0_0j4
  · exact n1001_0_0j5
  · exact n1001_0_0j6
  · exact n1001_0_0j7
  · exact n1001_0_0j8
  · exact n1001_0_0j9
  · exact n1001_0_0j10
private theorem n1002_0_0j0 : SpanFeatureComponent (atomOwner ⟨1002,by decide⟩) 79 (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) (⟨134201123,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1002_0_0v (by simp) n1002_0_0t0
private theorem n1002_0_0j1 : SpanFeatureComponent (atomOwner ⟨1002,by decide⟩) 79 (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) (⟨134201123,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1002_0_0v (by simp) n1002_0_0t1
private theorem n1002_0_0j2 : SpanFeatureComponent (atomOwner ⟨1002,by decide⟩) 79 (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) (⟨134201123,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1002_0_0v (by simp) n1002_0_0t2
private theorem n1002_0_0j3 : SpanFeatureComponent (atomOwner ⟨1002,by decide⟩) 79 (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) (⟨134201123,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1002_0_0v (by simp) n1002_0_0t3
private theorem n1002_0_0j5 : SpanFeatureComponent (atomOwner ⟨1002,by decide⟩) 79 (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) (⟨134201123,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1002_0_0v (by simp) n1002_0_0t5
private theorem n1002_0_0j6 : SpanFeatureComponent (atomOwner ⟨1002,by decide⟩) 79 (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) (⟨134201123,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1002_0_0v (fun _ => activeSpan79) n1002_0_0t6
private theorem n1002_0_0j7 : SpanFeatureComponent (atomOwner ⟨1002,by decide⟩) 79 (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) (⟨134201123,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1002_0_0v (by simp) n1002_0_0t7
private theorem n1002_0_0j8 : SpanFeatureComponent (atomOwner ⟨1002,by decide⟩) 79 (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) (⟨134201123,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1002_0_0v (by simp) n1002_0_0t8
private theorem n1002_0_0j9 : SpanFeatureComponent (atomOwner ⟨1002,by decide⟩) 79 (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) (⟨134201123,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1002_0_0v (by simp) n1002_0_0t9
private theorem n1002_0_0j4 : SpanFeatureComponent (atomOwner ⟨1002,by decide⟩) 79 (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) (⟨134201123,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1002_valid endpointValue1003_valid endpointPass1002_4
private theorem n1002_0_0j10 : SpanFeatureComponent (atomOwner ⟨1002,by decide⟩) 79 (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) (⟨134201123,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1002_valid endpointValue1003_valid endpointPass1002_10
theorem atomReplay1002 : Numerics.SpanFeatureBounds (atomOwner ⟨1002,by decide⟩) (atomSpan ⟨1002,by decide⟩) (atomLeft ⟨1002,by decide⟩) (atomRight ⟨1002,by decide⟩) := by
  have hs : atomSpan ⟨1002,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1002,by decide⟩ = (⟨2264631623,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1002,by decide⟩ = (⟨134201123,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1002_0_0j0
  · exact n1002_0_0j1
  · exact n1002_0_0j2
  · exact n1002_0_0j3
  · exact n1002_0_0j4
  · exact n1002_0_0j5
  · exact n1002_0_0j6
  · exact n1002_0_0j7
  · exact n1002_0_0j8
  · exact n1002_0_0j9
  · exact n1002_0_0j10
private theorem n1003_0_0j0 : SpanFeatureComponent (atomOwner ⟨1003,by decide⟩) 79 (⟨134201123,335544320,by decide,by decide⟩ : ℚ) (⟨283082003,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1003_0_0v (by simp) n1003_0_0t0
private theorem n1003_0_0j1 : SpanFeatureComponent (atomOwner ⟨1003,by decide⟩) 79 (⟨134201123,335544320,by decide,by decide⟩ : ℚ) (⟨283082003,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1003_0_0v (by simp) n1003_0_0t1
private theorem n1003_0_0j2 : SpanFeatureComponent (atomOwner ⟨1003,by decide⟩) 79 (⟨134201123,335544320,by decide,by decide⟩ : ℚ) (⟨283082003,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1003_0_0v (by simp) n1003_0_0t2
private theorem n1003_0_0j3 : SpanFeatureComponent (atomOwner ⟨1003,by decide⟩) 79 (⟨134201123,335544320,by decide,by decide⟩ : ℚ) (⟨283082003,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1003_0_0v (by simp) n1003_0_0t3
private theorem n1003_0_0j5 : SpanFeatureComponent (atomOwner ⟨1003,by decide⟩) 79 (⟨134201123,335544320,by decide,by decide⟩ : ℚ) (⟨283082003,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1003_0_0v (by simp) n1003_0_0t5
private theorem n1003_0_0j6 : SpanFeatureComponent (atomOwner ⟨1003,by decide⟩) 79 (⟨134201123,335544320,by decide,by decide⟩ : ℚ) (⟨283082003,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1003_0_0v (fun _ => activeSpan79) n1003_0_0t6
private theorem n1003_0_0j7 : SpanFeatureComponent (atomOwner ⟨1003,by decide⟩) 79 (⟨134201123,335544320,by decide,by decide⟩ : ℚ) (⟨283082003,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1003_0_0v (by simp) n1003_0_0t7
private theorem n1003_0_0j8 : SpanFeatureComponent (atomOwner ⟨1003,by decide⟩) 79 (⟨134201123,335544320,by decide,by decide⟩ : ℚ) (⟨283082003,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1003_0_0v (by simp) n1003_0_0t8
private theorem n1003_0_0j9 : SpanFeatureComponent (atomOwner ⟨1003,by decide⟩) 79 (⟨134201123,335544320,by decide,by decide⟩ : ℚ) (⟨283082003,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1003_0_0v (by simp) n1003_0_0t9
private theorem n1003_0_0j4 : SpanFeatureComponent (atomOwner ⟨1003,by decide⟩) 79 (⟨134201123,335544320,by decide,by decide⟩ : ℚ) (⟨283082003,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1003_valid endpointValue1004_valid endpointPass1003_4
private theorem n1003_0_0j10 : SpanFeatureComponent (atomOwner ⟨1003,by decide⟩) 79 (⟨134201123,335544320,by decide,by decide⟩ : ℚ) (⟨283082003,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1003_valid endpointValue1004_valid endpointPass1003_10
theorem atomReplay1003 : Numerics.SpanFeatureBounds (atomOwner ⟨1003,by decide⟩) (atomSpan ⟨1003,by decide⟩) (atomLeft ⟨1003,by decide⟩) (atomRight ⟨1003,by decide⟩) := by
  have hs : atomSpan ⟨1003,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1003,by decide⟩ = (⟨134201123,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1003,by decide⟩ = (⟨283082003,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1003_0_0j0
  · exact n1003_0_0j1
  · exact n1003_0_0j2
  · exact n1003_0_0j3
  · exact n1003_0_0j4
  · exact n1003_0_0j5
  · exact n1003_0_0j6
  · exact n1003_0_0j7
  · exact n1003_0_0j8
  · exact n1003_0_0j9
  · exact n1003_0_0j10
private theorem n1004_0_0j0 : SpanFeatureComponent (atomOwner ⟨1004,by decide⟩) 79 (⟨283082003,707788800,by decide,by decide⟩ : ℚ) (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1004_0_0v (by simp) n1004_0_0t0
private theorem n1004_0_0j1 : SpanFeatureComponent (atomOwner ⟨1004,by decide⟩) 79 (⟨283082003,707788800,by decide,by decide⟩ : ℚ) (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1004_0_0v (by simp) n1004_0_0t1
private theorem n1004_0_0j2 : SpanFeatureComponent (atomOwner ⟨1004,by decide⟩) 79 (⟨283082003,707788800,by decide,by decide⟩ : ℚ) (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1004_0_0v (by simp) n1004_0_0t2
private theorem n1004_0_0j3 : SpanFeatureComponent (atomOwner ⟨1004,by decide⟩) 79 (⟨283082003,707788800,by decide,by decide⟩ : ℚ) (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1004_0_0v (by simp) n1004_0_0t3
private theorem n1004_0_0j5 : SpanFeatureComponent (atomOwner ⟨1004,by decide⟩) 79 (⟨283082003,707788800,by decide,by decide⟩ : ℚ) (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1004_0_0v (by simp) n1004_0_0t5
private theorem n1004_0_0j6 : SpanFeatureComponent (atomOwner ⟨1004,by decide⟩) 79 (⟨283082003,707788800,by decide,by decide⟩ : ℚ) (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1004_0_0v (fun _ => activeSpan79) n1004_0_0t6
private theorem n1004_0_0j7 : SpanFeatureComponent (atomOwner ⟨1004,by decide⟩) 79 (⟨283082003,707788800,by decide,by decide⟩ : ℚ) (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1004_0_0v (by simp) n1004_0_0t7
private theorem n1004_0_0j8 : SpanFeatureComponent (atomOwner ⟨1004,by decide⟩) 79 (⟨283082003,707788800,by decide,by decide⟩ : ℚ) (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1004_0_0v (by simp) n1004_0_0t8
private theorem n1004_0_0j9 : SpanFeatureComponent (atomOwner ⟨1004,by decide⟩) 79 (⟨283082003,707788800,by decide,by decide⟩ : ℚ) (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1004_0_0v (by simp) n1004_0_0t9
private theorem n1004_0_0j4 : SpanFeatureComponent (atomOwner ⟨1004,by decide⟩) 79 (⟨283082003,707788800,by decide,by decide⟩ : ℚ) (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1004_valid endpointValue1005_valid endpointPass1004_4
private theorem n1004_0_0j10 : SpanFeatureComponent (atomOwner ⟨1004,by decide⟩) 79 (⟨283082003,707788800,by decide,by decide⟩ : ℚ) (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1004_valid endpointValue1005_valid endpointPass1004_10
theorem atomReplay1004 : Numerics.SpanFeatureBounds (atomOwner ⟨1004,by decide⟩) (atomSpan ⟨1004,by decide⟩) (atomLeft ⟨1004,by decide⟩) (atomRight ⟨1004,by decide⟩) := by
  have hs : atomSpan ⟨1004,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1004,by decide⟩ = (⟨283082003,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1004,by decide⟩ = (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1004_0_0j0
  · exact n1004_0_0j1
  · exact n1004_0_0j2
  · exact n1004_0_0j3
  · exact n1004_0_0j4
  · exact n1004_0_0j5
  · exact n1004_0_0j6
  · exact n1004_0_0j7
  · exact n1004_0_0j8
  · exact n1004_0_0j9
  · exact n1004_0_0j10
private theorem n1005_0_0j0 : SpanFeatureComponent (atomOwner ⟨1005,by decide⟩) 79 (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) (⟨16775403,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1005_0_0v (by simp) n1005_0_0t0
private theorem n1005_0_0j1 : SpanFeatureComponent (atomOwner ⟨1005,by decide⟩) 79 (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) (⟨16775403,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1005_0_0v (by simp) n1005_0_0t1
private theorem n1005_0_0j2 : SpanFeatureComponent (atomOwner ⟨1005,by decide⟩) 79 (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) (⟨16775403,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1005_0_0v (by simp) n1005_0_0t2
private theorem n1005_0_0j3 : SpanFeatureComponent (atomOwner ⟨1005,by decide⟩) 79 (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) (⟨16775403,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1005_0_0v (by simp) n1005_0_0t3
private theorem n1005_0_0j5 : SpanFeatureComponent (atomOwner ⟨1005,by decide⟩) 79 (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) (⟨16775403,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1005_0_0v (by simp) n1005_0_0t5
private theorem n1005_0_0j6 : SpanFeatureComponent (atomOwner ⟨1005,by decide⟩) 79 (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) (⟨16775403,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1005_0_0v (fun _ => activeSpan79) n1005_0_0t6
private theorem n1005_0_0j7 : SpanFeatureComponent (atomOwner ⟨1005,by decide⟩) 79 (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) (⟨16775403,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1005_0_0v (by simp) n1005_0_0t7
private theorem n1005_0_0j8 : SpanFeatureComponent (atomOwner ⟨1005,by decide⟩) 79 (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) (⟨16775403,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1005_0_0v (by simp) n1005_0_0t8
private theorem n1005_0_0j9 : SpanFeatureComponent (atomOwner ⟨1005,by decide⟩) 79 (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) (⟨16775403,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1005_0_0v (by simp) n1005_0_0t9
private theorem n1005_0_0j4 : SpanFeatureComponent (atomOwner ⟨1005,by decide⟩) 79 (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) (⟨16775403,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1005_valid endpointValue1006_valid endpointPass1005_4
private theorem n1005_0_0j10 : SpanFeatureComponent (atomOwner ⟨1005,by decide⟩) 79 (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) (⟨16775403,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1005_valid endpointValue1006_valid endpointPass1005_10
theorem atomReplay1005 : Numerics.SpanFeatureBounds (atomOwner ⟨1005,by decide⟩) (atomSpan ⟨1005,by decide⟩) (atomLeft ⟨1005,by decide⟩) (atomRight ⟨1005,by decide⟩) := by
  have hs : atomSpan ⟨1005,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1005,by decide⟩ = (⟨18117342739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1005,by decide⟩ = (⟨16775403,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1005_0_0j0
  · exact n1005_0_0j1
  · exact n1005_0_0j2
  · exact n1005_0_0j3
  · exact n1005_0_0j4
  · exact n1005_0_0j5
  · exact n1005_0_0j6
  · exact n1005_0_0j7
  · exact n1005_0_0j8
  · exact n1005_0_0j9
  · exact n1005_0_0j10
private theorem n1006_0_0j0 : SpanFeatureComponent (atomOwner ⟨1006,by decide⟩) 79 (⟨16775403,41943040,by decide,by decide⟩ : ℚ) (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1006_0_0v (by simp) n1006_0_0t0
private theorem n1006_0_0j1 : SpanFeatureComponent (atomOwner ⟨1006,by decide⟩) 79 (⟨16775403,41943040,by decide,by decide⟩ : ℚ) (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1006_0_0v (by simp) n1006_0_0t1
private theorem n1006_0_0j2 : SpanFeatureComponent (atomOwner ⟨1006,by decide⟩) 79 (⟨16775403,41943040,by decide,by decide⟩ : ℚ) (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1006_0_0v (by simp) n1006_0_0t2
private theorem n1006_0_0j3 : SpanFeatureComponent (atomOwner ⟨1006,by decide⟩) 79 (⟨16775403,41943040,by decide,by decide⟩ : ℚ) (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1006_0_0v (by simp) n1006_0_0t3
private theorem n1006_0_0j5 : SpanFeatureComponent (atomOwner ⟨1006,by decide⟩) 79 (⟨16775403,41943040,by decide,by decide⟩ : ℚ) (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1006_0_0v (by simp) n1006_0_0t5
private theorem n1006_0_0j6 : SpanFeatureComponent (atomOwner ⟨1006,by decide⟩) 79 (⟨16775403,41943040,by decide,by decide⟩ : ℚ) (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1006_0_0v (fun _ => activeSpan79) n1006_0_0t6
private theorem n1006_0_0j7 : SpanFeatureComponent (atomOwner ⟨1006,by decide⟩) 79 (⟨16775403,41943040,by decide,by decide⟩ : ℚ) (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1006_0_0v (by simp) n1006_0_0t7
private theorem n1006_0_0j8 : SpanFeatureComponent (atomOwner ⟨1006,by decide⟩) 79 (⟨16775403,41943040,by decide,by decide⟩ : ℚ) (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1006_0_0v (by simp) n1006_0_0t8
private theorem n1006_0_0j9 : SpanFeatureComponent (atomOwner ⟨1006,by decide⟩) 79 (⟨16775403,41943040,by decide,by decide⟩ : ℚ) (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1006_0_0v (by simp) n1006_0_0t9
private theorem n1006_0_0j4 : SpanFeatureComponent (atomOwner ⟨1006,by decide⟩) 79 (⟨16775403,41943040,by decide,by decide⟩ : ℚ) (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1006_valid endpointValue1007_valid endpointPass1006_4
private theorem n1006_0_0j10 : SpanFeatureComponent (atomOwner ⟨1006,by decide⟩) 79 (⟨16775403,41943040,by decide,by decide⟩ : ℚ) (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1006_valid endpointValue1007_valid endpointPass1006_10
theorem atomReplay1006 : Numerics.SpanFeatureBounds (atomOwner ⟨1006,by decide⟩) (atomSpan ⟨1006,by decide⟩) (atomLeft ⟨1006,by decide⟩) (atomRight ⟨1006,by decide⟩) := by
  have hs : atomSpan ⟨1006,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1006,by decide⟩ = (⟨16775403,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1006,by decide⟩ = (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1006_0_0j0
  · exact n1006_0_0j1
  · exact n1006_0_0j2
  · exact n1006_0_0j3
  · exact n1006_0_0j4
  · exact n1006_0_0j5
  · exact n1006_0_0j6
  · exact n1006_0_0j7
  · exact n1006_0_0j8
  · exact n1006_0_0j9
  · exact n1006_0_0j10
private theorem n1007_0_0j0 : SpanFeatureComponent (atomOwner ⟨1007,by decide⟩) 79 (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) (⟨7077193,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1007_0_0v (by simp) n1007_0_0t0
private theorem n1007_0_0j1 : SpanFeatureComponent (atomOwner ⟨1007,by decide⟩) 79 (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) (⟨7077193,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1007_0_0v (by simp) n1007_0_0t1
private theorem n1007_0_0j2 : SpanFeatureComponent (atomOwner ⟨1007,by decide⟩) 79 (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) (⟨7077193,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1007_0_0v (by simp) n1007_0_0t2
private theorem n1007_0_0j3 : SpanFeatureComponent (atomOwner ⟨1007,by decide⟩) 79 (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) (⟨7077193,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1007_0_0v (by simp) n1007_0_0t3
private theorem n1007_0_0j5 : SpanFeatureComponent (atomOwner ⟨1007,by decide⟩) 79 (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) (⟨7077193,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1007_0_0v (by simp) n1007_0_0t5
private theorem n1007_0_0j6 : SpanFeatureComponent (atomOwner ⟨1007,by decide⟩) 79 (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) (⟨7077193,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1007_0_0v (fun _ => activeSpan79) n1007_0_0t6
private theorem n1007_0_0j7 : SpanFeatureComponent (atomOwner ⟨1007,by decide⟩) 79 (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) (⟨7077193,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1007_0_0v (by simp) n1007_0_0t7
private theorem n1007_0_0j8 : SpanFeatureComponent (atomOwner ⟨1007,by decide⟩) 79 (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) (⟨7077193,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1007_0_0v (by simp) n1007_0_0t8
private theorem n1007_0_0j9 : SpanFeatureComponent (atomOwner ⟨1007,by decide⟩) 79 (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) (⟨7077193,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1007_0_0v (by simp) n1007_0_0t9
private theorem n1007_0_0j4 : SpanFeatureComponent (atomOwner ⟨1007,by decide⟩) 79 (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) (⟨7077193,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1007_valid endpointValue1008_valid endpointPass1007_4
private theorem n1007_0_0j10 : SpanFeatureComponent (atomOwner ⟨1007,by decide⟩) 79 (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) (⟨7077193,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1007_valid endpointValue1008_valid endpointPass1007_10
theorem atomReplay1007 : Numerics.SpanFeatureBounds (atomOwner ⟨1007,by decide⟩) (atomSpan ⟨1007,by decide⟩) (atomLeft ⟨1007,by decide⟩) (atomRight ⟨1007,by decide⟩) := by
  have hs : atomSpan ⟨1007,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1007,by decide⟩ = (⟨18117525689,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1007,by decide⟩ = (⟨7077193,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1007_0_0j0
  · exact n1007_0_0j1
  · exact n1007_0_0j2
  · exact n1007_0_0j3
  · exact n1007_0_0j4
  · exact n1007_0_0j5
  · exact n1007_0_0j6
  · exact n1007_0_0j7
  · exact n1007_0_0j8
  · exact n1007_0_0j9
  · exact n1007_0_0j10
private theorem n1008_0_0j0 : SpanFeatureComponent (atomOwner ⟨1008,by decide⟩) 79 (⟨7077193,17694720,by decide,by decide⟩ : ℚ) (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1008_0_0v (by simp) n1008_0_0t0
private theorem n1008_0_0j1 : SpanFeatureComponent (atomOwner ⟨1008,by decide⟩) 79 (⟨7077193,17694720,by decide,by decide⟩ : ℚ) (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1008_0_0v (by simp) n1008_0_0t1
private theorem n1008_0_0j2 : SpanFeatureComponent (atomOwner ⟨1008,by decide⟩) 79 (⟨7077193,17694720,by decide,by decide⟩ : ℚ) (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1008_0_0v (by simp) n1008_0_0t2
private theorem n1008_0_0j3 : SpanFeatureComponent (atomOwner ⟨1008,by decide⟩) 79 (⟨7077193,17694720,by decide,by decide⟩ : ℚ) (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1008_0_0v (by simp) n1008_0_0t3
private theorem n1008_0_0j5 : SpanFeatureComponent (atomOwner ⟨1008,by decide⟩) 79 (⟨7077193,17694720,by decide,by decide⟩ : ℚ) (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1008_0_0v (by simp) n1008_0_0t5
private theorem n1008_0_0j6 : SpanFeatureComponent (atomOwner ⟨1008,by decide⟩) 79 (⟨7077193,17694720,by decide,by decide⟩ : ℚ) (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1008_0_0v (fun _ => activeSpan79) n1008_0_0t6
private theorem n1008_0_0j7 : SpanFeatureComponent (atomOwner ⟨1008,by decide⟩) 79 (⟨7077193,17694720,by decide,by decide⟩ : ℚ) (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1008_0_0v (by simp) n1008_0_0t7
private theorem n1008_0_0j8 : SpanFeatureComponent (atomOwner ⟨1008,by decide⟩) 79 (⟨7077193,17694720,by decide,by decide⟩ : ℚ) (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1008_0_0v (by simp) n1008_0_0t8
private theorem n1008_0_0j9 : SpanFeatureComponent (atomOwner ⟨1008,by decide⟩) 79 (⟨7077193,17694720,by decide,by decide⟩ : ℚ) (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1008_0_0v (by simp) n1008_0_0t9
private theorem n1008_0_0j4 : SpanFeatureComponent (atomOwner ⟨1008,by decide⟩) 79 (⟨7077193,17694720,by decide,by decide⟩ : ℚ) (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1008_valid endpointValue1009_valid endpointPass1008_4
private theorem n1008_0_0j10 : SpanFeatureComponent (atomOwner ⟨1008,by decide⟩) 79 (⟨7077193,17694720,by decide,by decide⟩ : ℚ) (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1008_valid endpointValue1009_valid endpointPass1008_10
theorem atomReplay1008 : Numerics.SpanFeatureBounds (atomOwner ⟨1008,by decide⟩) (atomSpan ⟨1008,by decide⟩) (atomLeft ⟨1008,by decide⟩) (atomRight ⟨1008,by decide⟩) := by
  have hs : atomSpan ⟨1008,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1008,by decide⟩ = (⟨7077193,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1008,by decide⟩ = (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1008_0_0j0
  · exact n1008_0_0j1
  · exact n1008_0_0j2
  · exact n1008_0_0j3
  · exact n1008_0_0j4
  · exact n1008_0_0j5
  · exact n1008_0_0j6
  · exact n1008_0_0j7
  · exact n1008_0_0j8
  · exact n1008_0_0j9
  · exact n1008_0_0j10
private theorem n1009_0_0j0 : SpanFeatureComponent (atomOwner ⟨1009,by decide⟩) 79 (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1009_0_0v (by simp) n1009_0_0t0
private theorem n1009_0_0j1 : SpanFeatureComponent (atomOwner ⟨1009,by decide⟩) 79 (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1009_0_0v (by simp) n1009_0_0t1
private theorem n1009_0_0j2 : SpanFeatureComponent (atomOwner ⟨1009,by decide⟩) 79 (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1009_0_0v (by simp) n1009_0_0t2
private theorem n1009_0_0j3 : SpanFeatureComponent (atomOwner ⟨1009,by decide⟩) 79 (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1009_0_0v (by simp) n1009_0_0t3
private theorem n1009_0_0j5 : SpanFeatureComponent (atomOwner ⟨1009,by decide⟩) 79 (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1009_0_0v (by simp) n1009_0_0t5
private theorem n1009_0_0j6 : SpanFeatureComponent (atomOwner ⟨1009,by decide⟩) 79 (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1009_0_0v (fun _ => activeSpan79) n1009_0_0t6
private theorem n1009_0_0j7 : SpanFeatureComponent (atomOwner ⟨1009,by decide⟩) 79 (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1009_0_0v (by simp) n1009_0_0t7
private theorem n1009_0_0j8 : SpanFeatureComponent (atomOwner ⟨1009,by decide⟩) 79 (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1009_0_0v (by simp) n1009_0_0t8
private theorem n1009_0_0j9 : SpanFeatureComponent (atomOwner ⟨1009,by decide⟩) 79 (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1009_0_0v (by simp) n1009_0_0t9
private theorem n1009_0_0j4 : SpanFeatureComponent (atomOwner ⟨1009,by decide⟩) 79 (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1009_valid endpointValue1010_valid endpointPass1009_4
private theorem n1009_0_0j10 : SpanFeatureComponent (atomOwner ⟨1009,by decide⟩) 79 (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1009_valid endpointValue1010_valid endpointPass1009_10
theorem atomReplay1009 : Numerics.SpanFeatureBounds (atomOwner ⟨1009,by decide⟩) (atomSpan ⟨1009,by decide⟩) (atomLeft ⟨1009,by decide⟩) (atomRight ⟨1009,by decide⟩) := by
  have hs : atomSpan ⟨1009,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1009,by decide⟩ = (⟨671025941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1009,by decide⟩ = (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1009_0_0j0
  · exact n1009_0_0j1
  · exact n1009_0_0j2
  · exact n1009_0_0j3
  · exact n1009_0_0j4
  · exact n1009_0_0j5
  · exact n1009_0_0j6
  · exact n1009_0_0j7
  · exact n1009_0_0j8
  · exact n1009_0_0j9
  · exact n1009_0_0j10
private theorem n1010_0_0j0 : SpanFeatureComponent (atomOwner ⟨1010,by decide⟩) 79 (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1010_0_0v (by simp) n1010_0_0t0
private theorem n1010_0_0j1 : SpanFeatureComponent (atomOwner ⟨1010,by decide⟩) 79 (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1010_0_0v (by simp) n1010_0_0t1
private theorem n1010_0_0j2 : SpanFeatureComponent (atomOwner ⟨1010,by decide⟩) 79 (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1010_0_0v (by simp) n1010_0_0t2
private theorem n1010_0_0j3 : SpanFeatureComponent (atomOwner ⟨1010,by decide⟩) 79 (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1010_0_0v (by simp) n1010_0_0t3
private theorem n1010_0_0j5 : SpanFeatureComponent (atomOwner ⟨1010,by decide⟩) 79 (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1010_0_0v (by simp) n1010_0_0t5
private theorem n1010_0_0j6 : SpanFeatureComponent (atomOwner ⟨1010,by decide⟩) 79 (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1010_0_0v (fun _ => activeSpan79) n1010_0_0t6
private theorem n1010_0_0j7 : SpanFeatureComponent (atomOwner ⟨1010,by decide⟩) 79 (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1010_0_0v (by simp) n1010_0_0t7
private theorem n1010_0_0j8 : SpanFeatureComponent (atomOwner ⟨1010,by decide⟩) 79 (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1010_0_0v (by simp) n1010_0_0t8
private theorem n1010_0_0j9 : SpanFeatureComponent (atomOwner ⟨1010,by decide⟩) 79 (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1010_0_0v (by simp) n1010_0_0t9
private theorem n1010_0_0j4 : SpanFeatureComponent (atomOwner ⟨1010,by decide⟩) 79 (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1010_valid endpointValue1011_valid endpointPass1010_4
private theorem n1010_0_0j10 : SpanFeatureComponent (atomOwner ⟨1010,by decide⟩) 79 (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1010_valid endpointValue1011_valid endpointPass1010_10
theorem atomReplay1010 : Numerics.SpanFeatureBounds (atomOwner ⟨1010,by decide⟩) (atomSpan ⟨1010,by decide⟩) (atomLeft ⟨1010,by decide⟩) (atomRight ⟨1010,by decide⟩) := by
  have hs : atomSpan ⟨1010,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1010,by decide⟩ = (⟨2264723083,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1010,by decide⟩ = (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1010_0_0j0
  · exact n1010_0_0j1
  · exact n1010_0_0j2
  · exact n1010_0_0j3
  · exact n1010_0_0j4
  · exact n1010_0_0j5
  · exact n1010_0_0j6
  · exact n1010_0_0j7
  · exact n1010_0_0j8
  · exact n1010_0_0j9
  · exact n1010_0_0j10
private theorem n1011_0_0j0 : SpanFeatureComponent (atomOwner ⟨1011,by decide⟩) 79 (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) (⟨10484923,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1011_0_0v (by simp) n1011_0_0t0
private theorem n1011_0_0j1 : SpanFeatureComponent (atomOwner ⟨1011,by decide⟩) 79 (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) (⟨10484923,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1011_0_0v (by simp) n1011_0_0t1
private theorem n1011_0_0j2 : SpanFeatureComponent (atomOwner ⟨1011,by decide⟩) 79 (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) (⟨10484923,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1011_0_0v (by simp) n1011_0_0t2
private theorem n1011_0_0j3 : SpanFeatureComponent (atomOwner ⟨1011,by decide⟩) 79 (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) (⟨10484923,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1011_0_0v (by simp) n1011_0_0t3
private theorem n1011_0_0j5 : SpanFeatureComponent (atomOwner ⟨1011,by decide⟩) 79 (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) (⟨10484923,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1011_0_0v (by simp) n1011_0_0t5
private theorem n1011_0_0j6 : SpanFeatureComponent (atomOwner ⟨1011,by decide⟩) 79 (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) (⟨10484923,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1011_0_0v (fun _ => activeSpan79) n1011_0_0t6
private theorem n1011_0_0j7 : SpanFeatureComponent (atomOwner ⟨1011,by decide⟩) 79 (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) (⟨10484923,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1011_0_0v (by simp) n1011_0_0t7
private theorem n1011_0_0j8 : SpanFeatureComponent (atomOwner ⟨1011,by decide⟩) 79 (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) (⟨10484923,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1011_0_0v (by simp) n1011_0_0t8
private theorem n1011_0_0j9 : SpanFeatureComponent (atomOwner ⟨1011,by decide⟩) 79 (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) (⟨10484923,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1011_0_0v (by simp) n1011_0_0t9
private theorem n1011_0_0j4 : SpanFeatureComponent (atomOwner ⟨1011,by decide⟩) 79 (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) (⟨10484923,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1011_valid endpointValue1012_valid endpointPass1011_4
private theorem n1011_0_0j10 : SpanFeatureComponent (atomOwner ⟨1011,by decide⟩) 79 (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) (⟨10484923,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1011_valid endpointValue1012_valid endpointPass1011_10
theorem atomReplay1011 : Numerics.SpanFeatureBounds (atomOwner ⟨1011,by decide⟩) (atomSpan ⟨1011,by decide⟩) (atomLeft ⟨1011,by decide⟩) (atomRight ⟨1011,by decide⟩) := by
  have hs : atomSpan ⟨1011,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1011,by decide⟩ = (⟨3623573369,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1011,by decide⟩ = (⟨10484923,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1011_0_0j0
  · exact n1011_0_0j1
  · exact n1011_0_0j2
  · exact n1011_0_0j3
  · exact n1011_0_0j4
  · exact n1011_0_0j5
  · exact n1011_0_0j6
  · exact n1011_0_0j7
  · exact n1011_0_0j8
  · exact n1011_0_0j9
  · exact n1011_0_0j10
private theorem n1012_0_0j0 : SpanFeatureComponent (atomOwner ⟨1012,by decide⟩) 79 (⟨10484923,26214400,by decide,by decide⟩ : ℚ) (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1012_0_0v (by simp) n1012_0_0t0
private theorem n1012_0_0j1 : SpanFeatureComponent (atomOwner ⟨1012,by decide⟩) 79 (⟨10484923,26214400,by decide,by decide⟩ : ℚ) (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1012_0_0v (by simp) n1012_0_0t1
private theorem n1012_0_0j2 : SpanFeatureComponent (atomOwner ⟨1012,by decide⟩) 79 (⟨10484923,26214400,by decide,by decide⟩ : ℚ) (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1012_0_0v (by simp) n1012_0_0t2
private theorem n1012_0_0j3 : SpanFeatureComponent (atomOwner ⟨1012,by decide⟩) 79 (⟨10484923,26214400,by decide,by decide⟩ : ℚ) (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1012_0_0v (by simp) n1012_0_0t3
private theorem n1012_0_0j5 : SpanFeatureComponent (atomOwner ⟨1012,by decide⟩) 79 (⟨10484923,26214400,by decide,by decide⟩ : ℚ) (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1012_0_0v (by simp) n1012_0_0t5
private theorem n1012_0_0j6 : SpanFeatureComponent (atomOwner ⟨1012,by decide⟩) 79 (⟨10484923,26214400,by decide,by decide⟩ : ℚ) (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1012_0_0v (fun _ => activeSpan79) n1012_0_0t6
private theorem n1012_0_0j7 : SpanFeatureComponent (atomOwner ⟨1012,by decide⟩) 79 (⟨10484923,26214400,by decide,by decide⟩ : ℚ) (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1012_0_0v (by simp) n1012_0_0t7
private theorem n1012_0_0j8 : SpanFeatureComponent (atomOwner ⟨1012,by decide⟩) 79 (⟨10484923,26214400,by decide,by decide⟩ : ℚ) (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1012_0_0v (by simp) n1012_0_0t8
private theorem n1012_0_0j9 : SpanFeatureComponent (atomOwner ⟨1012,by decide⟩) 79 (⟨10484923,26214400,by decide,by decide⟩ : ℚ) (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1012_0_0v (by simp) n1012_0_0t9
private theorem n1012_0_0j4 : SpanFeatureComponent (atomOwner ⟨1012,by decide⟩) 79 (⟨10484923,26214400,by decide,by decide⟩ : ℚ) (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1012_valid endpointValue1013_valid endpointPass1012_4
private theorem n1012_0_0j10 : SpanFeatureComponent (atomOwner ⟨1012,by decide⟩) 79 (⟨10484923,26214400,by decide,by decide⟩ : ℚ) (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1012_valid endpointValue1013_valid endpointPass1012_10
theorem atomReplay1012 : Numerics.SpanFeatureBounds (atomOwner ⟨1012,by decide⟩) (atomSpan ⟨1012,by decide⟩) (atomLeft ⟨1012,by decide⟩) (atomRight ⟨1012,by decide⟩) := by
  have hs : atomSpan ⟨1012,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1012,by decide⟩ = (⟨10484923,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1012,by decide⟩ = (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1012_0_0j0
  · exact n1012_0_0j1
  · exact n1012_0_0j2
  · exact n1012_0_0j3
  · exact n1012_0_0j4
  · exact n1012_0_0j5
  · exact n1012_0_0j6
  · exact n1012_0_0j7
  · exact n1012_0_0j8
  · exact n1012_0_0j9
  · exact n1012_0_0j10
private theorem n1013_0_0j0 : SpanFeatureComponent (atomOwner ⟨1013,by decide⟩) 79 (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1013_0_0v (by simp) n1013_0_0t0
private theorem n1013_0_0j1 : SpanFeatureComponent (atomOwner ⟨1013,by decide⟩) 79 (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1013_0_0v (by simp) n1013_0_0t1
private theorem n1013_0_0j2 : SpanFeatureComponent (atomOwner ⟨1013,by decide⟩) 79 (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1013_0_0v (by simp) n1013_0_0t2
private theorem n1013_0_0j3 : SpanFeatureComponent (atomOwner ⟨1013,by decide⟩) 79 (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1013_0_0v (by simp) n1013_0_0t3
private theorem n1013_0_0j5 : SpanFeatureComponent (atomOwner ⟨1013,by decide⟩) 79 (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1013_0_0v (by simp) n1013_0_0t5
private theorem n1013_0_0j6 : SpanFeatureComponent (atomOwner ⟨1013,by decide⟩) 79 (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1013_0_0v (fun _ => activeSpan79) n1013_0_0t6
private theorem n1013_0_0j7 : SpanFeatureComponent (atomOwner ⟨1013,by decide⟩) 79 (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1013_0_0v (by simp) n1013_0_0t7
private theorem n1013_0_0j8 : SpanFeatureComponent (atomOwner ⟨1013,by decide⟩) 79 (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1013_0_0v (by simp) n1013_0_0t8
private theorem n1013_0_0j9 : SpanFeatureComponent (atomOwner ⟨1013,by decide⟩) 79 (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1013_0_0v (by simp) n1013_0_0t9
private theorem n1013_0_0j4 : SpanFeatureComponent (atomOwner ⟨1013,by decide⟩) 79 (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1013_valid endpointValue1014_valid endpointPass1013_4
private theorem n1013_0_0j10 : SpanFeatureComponent (atomOwner ⟨1013,by decide⟩) 79 (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1013_valid endpointValue1014_valid endpointPass1013_10
theorem atomReplay1013 : Numerics.SpanFeatureBounds (atomOwner ⟨1013,by decide⟩) (atomSpan ⟨1013,by decide⟩) (atomLeft ⟨1013,by decide⟩) (atomRight ⟨1013,by decide⟩) := by
  have hs : atomSpan ⟨1013,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1013,by decide⟩ = (⟨3623604991,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1013,by decide⟩ = (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1013_0_0j0
  · exact n1013_0_0j1
  · exact n1013_0_0j2
  · exact n1013_0_0j3
  · exact n1013_0_0j4
  · exact n1013_0_0j5
  · exact n1013_0_0j6
  · exact n1013_0_0j7
  · exact n1013_0_0j8
  · exact n1013_0_0j9
  · exact n1013_0_0j10
private theorem n1014_0_0j0 : SpanFeatureComponent (atomOwner ⟨1014,by decide⟩) 79 (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1014_0_0v (by simp) n1014_0_0t0
private theorem n1014_0_0j1 : SpanFeatureComponent (atomOwner ⟨1014,by decide⟩) 79 (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1014_0_0v (by simp) n1014_0_0t1
private theorem n1014_0_0j2 : SpanFeatureComponent (atomOwner ⟨1014,by decide⟩) 79 (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1014_0_0v (by simp) n1014_0_0t2
private theorem n1014_0_0j3 : SpanFeatureComponent (atomOwner ⟨1014,by decide⟩) 79 (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1014_0_0v (by simp) n1014_0_0t3
private theorem n1014_0_0j5 : SpanFeatureComponent (atomOwner ⟨1014,by decide⟩) 79 (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1014_0_0v (by simp) n1014_0_0t5
private theorem n1014_0_0j6 : SpanFeatureComponent (atomOwner ⟨1014,by decide⟩) 79 (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1014_0_0v (fun _ => activeSpan79) n1014_0_0t6
private theorem n1014_0_0j7 : SpanFeatureComponent (atomOwner ⟨1014,by decide⟩) 79 (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1014_0_0v (by simp) n1014_0_0t7
private theorem n1014_0_0j8 : SpanFeatureComponent (atomOwner ⟨1014,by decide⟩) 79 (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1014_0_0v (by simp) n1014_0_0t8
private theorem n1014_0_0j9 : SpanFeatureComponent (atomOwner ⟨1014,by decide⟩) 79 (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1014_0_0v (by simp) n1014_0_0t9
private theorem n1014_0_0j4 : SpanFeatureComponent (atomOwner ⟨1014,by decide⟩) 79 (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1014_valid endpointValue1015_valid endpointPass1014_4
private theorem n1014_0_0j10 : SpanFeatureComponent (atomOwner ⟨1014,by decide⟩) 79 (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1014_valid endpointValue1015_valid endpointPass1014_10
theorem atomReplay1014 : Numerics.SpanFeatureBounds (atomOwner ⟨1014,by decide⟩) (atomSpan ⟨1014,by decide⟩) (atomLeft ⟨1014,by decide⟩) (atomRight ⟨1014,by decide⟩) := by
  have hs : atomSpan ⟨1014,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1014,by decide⟩ = (⟨2264762609,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1014,by decide⟩ = (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1014_0_0j0
  · exact n1014_0_0j1
  · exact n1014_0_0j2
  · exact n1014_0_0j3
  · exact n1014_0_0j4
  · exact n1014_0_0j5
  · exact n1014_0_0j6
  · exact n1014_0_0j7
  · exact n1014_0_0j8
  · exact n1014_0_0j9
  · exact n1014_0_0j10
private theorem n1015_0_0j0 : SpanFeatureComponent (atomOwner ⟨1015,by decide⟩) 79 (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) (⟨22117,55296,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1015_0_0v (by simp) n1015_0_0t0
private theorem n1015_0_0j1 : SpanFeatureComponent (atomOwner ⟨1015,by decide⟩) 79 (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) (⟨22117,55296,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1015_0_0v (by simp) n1015_0_0t1
private theorem n1015_0_0j2 : SpanFeatureComponent (atomOwner ⟨1015,by decide⟩) 79 (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) (⟨22117,55296,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1015_0_0v (by simp) n1015_0_0t2
private theorem n1015_0_0j3 : SpanFeatureComponent (atomOwner ⟨1015,by decide⟩) 79 (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) (⟨22117,55296,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1015_0_0v (by simp) n1015_0_0t3
private theorem n1015_0_0j5 : SpanFeatureComponent (atomOwner ⟨1015,by decide⟩) 79 (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) (⟨22117,55296,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1015_0_0v (by simp) n1015_0_0t5
private theorem n1015_0_0j6 : SpanFeatureComponent (atomOwner ⟨1015,by decide⟩) 79 (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) (⟨22117,55296,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1015_0_0v (fun _ => activeSpan79) n1015_0_0t6
private theorem n1015_0_0j7 : SpanFeatureComponent (atomOwner ⟨1015,by decide⟩) 79 (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) (⟨22117,55296,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1015_0_0v (by simp) n1015_0_0t7
private theorem n1015_0_0j8 : SpanFeatureComponent (atomOwner ⟨1015,by decide⟩) 79 (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) (⟨22117,55296,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1015_0_0v (by simp) n1015_0_0t8
private theorem n1015_0_0j9 : SpanFeatureComponent (atomOwner ⟨1015,by decide⟩) 79 (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) (⟨22117,55296,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1015_0_0v (by simp) n1015_0_0t9
private theorem n1015_0_0j4 : SpanFeatureComponent (atomOwner ⟨1015,by decide⟩) 79 (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) (⟨22117,55296,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1015_valid endpointValue1016_valid endpointPass1015_4
private theorem n1015_0_0j10 : SpanFeatureComponent (atomOwner ⟨1015,by decide⟩) 79 (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) (⟨22117,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1015_valid endpointValue1016_valid endpointPass1015_10
theorem atomReplay1015 : Numerics.SpanFeatureBounds (atomOwner ⟨1015,by decide⟩) (atomSpan ⟨1015,by decide⟩) (atomLeft ⟨1015,by decide⟩) (atomRight ⟨1015,by decide⟩) := by
  have hs : atomSpan ⟨1015,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1015,by decide⟩ = (⟨671043507,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1015,by decide⟩ = (⟨22117,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1015_0_0j0
  · exact n1015_0_0j1
  · exact n1015_0_0j2
  · exact n1015_0_0j3
  · exact n1015_0_0j4
  · exact n1015_0_0j5
  · exact n1015_0_0j6
  · exact n1015_0_0j7
  · exact n1015_0_0j8
  · exact n1015_0_0j9
  · exact n1015_0_0j10
private theorem n1016_0_0j0 : SpanFeatureComponent (atomOwner ⟨1016,by decide⟩) 79 (⟨22117,55296,by decide,by decide⟩ : ℚ) (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1016_0_0v (by simp) n1016_0_0t0
private theorem n1016_0_0j1 : SpanFeatureComponent (atomOwner ⟨1016,by decide⟩) 79 (⟨22117,55296,by decide,by decide⟩ : ℚ) (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1016_0_0v (by simp) n1016_0_0t1
private theorem n1016_0_0j2 : SpanFeatureComponent (atomOwner ⟨1016,by decide⟩) 79 (⟨22117,55296,by decide,by decide⟩ : ℚ) (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1016_0_0v (by simp) n1016_0_0t2
private theorem n1016_0_0j3 : SpanFeatureComponent (atomOwner ⟨1016,by decide⟩) 79 (⟨22117,55296,by decide,by decide⟩ : ℚ) (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1016_0_0v (by simp) n1016_0_0t3
private theorem n1016_0_0j5 : SpanFeatureComponent (atomOwner ⟨1016,by decide⟩) 79 (⟨22117,55296,by decide,by decide⟩ : ℚ) (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1016_0_0v (by simp) n1016_0_0t5
private theorem n1016_0_0j6 : SpanFeatureComponent (atomOwner ⟨1016,by decide⟩) 79 (⟨22117,55296,by decide,by decide⟩ : ℚ) (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1016_0_0v (fun _ => activeSpan79) n1016_0_0t6
private theorem n1016_0_0j7 : SpanFeatureComponent (atomOwner ⟨1016,by decide⟩) 79 (⟨22117,55296,by decide,by decide⟩ : ℚ) (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1016_0_0v (by simp) n1016_0_0t7
private theorem n1016_0_0j8 : SpanFeatureComponent (atomOwner ⟨1016,by decide⟩) 79 (⟨22117,55296,by decide,by decide⟩ : ℚ) (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1016_0_0v (by simp) n1016_0_0t8
private theorem n1016_0_0j9 : SpanFeatureComponent (atomOwner ⟨1016,by decide⟩) 79 (⟨22117,55296,by decide,by decide⟩ : ℚ) (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1016_0_0v (by simp) n1016_0_0t9
private theorem n1016_0_0j4 : SpanFeatureComponent (atomOwner ⟨1016,by decide⟩) 79 (⟨22117,55296,by decide,by decide⟩ : ℚ) (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1016_valid endpointValue1017_valid endpointPass1016_4
private theorem n1016_0_0j10 : SpanFeatureComponent (atomOwner ⟨1016,by decide⟩) 79 (⟨22117,55296,by decide,by decide⟩ : ℚ) (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1016_valid endpointValue1017_valid endpointPass1016_10
theorem atomReplay1016 : Numerics.SpanFeatureBounds (atomOwner ⟨1016,by decide⟩) (atomSpan ⟨1016,by decide⟩) (atomLeft ⟨1016,by decide⟩) (atomRight ⟨1016,by decide⟩) := by
  have hs : atomSpan ⟨1016,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1016,by decide⟩ = (⟨22117,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1016,by decide⟩ = (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1016_0_0j0
  · exact n1016_0_0j1
  · exact n1016_0_0j2
  · exact n1016_0_0j3
  · exact n1016_0_0j4
  · exact n1016_0_0j5
  · exact n1016_0_0j6
  · exact n1016_0_0j7
  · exact n1016_0_0j8
  · exact n1016_0_0j9
  · exact n1016_0_0j10
private theorem n1017_0_0j0 : SpanFeatureComponent (atomOwner ⟨1017,by decide⟩) 79 (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) (⟨16776281,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1017_0_0v (by simp) n1017_0_0t0
private theorem n1017_0_0j1 : SpanFeatureComponent (atomOwner ⟨1017,by decide⟩) 79 (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) (⟨16776281,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1017_0_0v (by simp) n1017_0_0t1
private theorem n1017_0_0j2 : SpanFeatureComponent (atomOwner ⟨1017,by decide⟩) 79 (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) (⟨16776281,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1017_0_0v (by simp) n1017_0_0t2
private theorem n1017_0_0j3 : SpanFeatureComponent (atomOwner ⟨1017,by decide⟩) 79 (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) (⟨16776281,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1017_0_0v (by simp) n1017_0_0t3
private theorem n1017_0_0j5 : SpanFeatureComponent (atomOwner ⟨1017,by decide⟩) 79 (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) (⟨16776281,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1017_0_0v (by simp) n1017_0_0t5
private theorem n1017_0_0j6 : SpanFeatureComponent (atomOwner ⟨1017,by decide⟩) 79 (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) (⟨16776281,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1017_0_0v (fun _ => activeSpan79) n1017_0_0t6
private theorem n1017_0_0j7 : SpanFeatureComponent (atomOwner ⟨1017,by decide⟩) 79 (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) (⟨16776281,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1017_0_0v (by simp) n1017_0_0t7
private theorem n1017_0_0j8 : SpanFeatureComponent (atomOwner ⟨1017,by decide⟩) 79 (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) (⟨16776281,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1017_0_0v (by simp) n1017_0_0t8
private theorem n1017_0_0j9 : SpanFeatureComponent (atomOwner ⟨1017,by decide⟩) 79 (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) (⟨16776281,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1017_0_0v (by simp) n1017_0_0t9
private theorem n1017_0_0j4 : SpanFeatureComponent (atomOwner ⟨1017,by decide⟩) 79 (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) (⟨16776281,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1017_valid endpointValue1018_valid endpointPass1017_4
private theorem n1017_0_0j10 : SpanFeatureComponent (atomOwner ⟨1017,by decide⟩) 79 (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) (⟨16776281,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1017_valid endpointValue1018_valid endpointPass1017_10
theorem atomReplay1017 : Numerics.SpanFeatureBounds (atomOwner ⟨1017,by decide⟩) (atomSpan ⟨1017,by decide⟩) (atomLeft ⟨1017,by decide⟩) (atomRight ⟨1017,by decide⟩) := by
  have hs : atomSpan ⟨1017,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1017,by decide⟩ = (⟨18118315999,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1017,by decide⟩ = (⟨16776281,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1017_0_0j0
  · exact n1017_0_0j1
  · exact n1017_0_0j2
  · exact n1017_0_0j3
  · exact n1017_0_0j4
  · exact n1017_0_0j5
  · exact n1017_0_0j6
  · exact n1017_0_0j7
  · exact n1017_0_0j8
  · exact n1017_0_0j9
  · exact n1017_0_0j10
private theorem n1018_0_0j0 : SpanFeatureComponent (atomOwner ⟨1018,by decide⟩) 79 (⟨16776281,41943040,by decide,by decide⟩ : ℚ) (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1018_0_0v (by simp) n1018_0_0t0
private theorem n1018_0_0j1 : SpanFeatureComponent (atomOwner ⟨1018,by decide⟩) 79 (⟨16776281,41943040,by decide,by decide⟩ : ℚ) (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1018_0_0v (by simp) n1018_0_0t1
private theorem n1018_0_0j2 : SpanFeatureComponent (atomOwner ⟨1018,by decide⟩) 79 (⟨16776281,41943040,by decide,by decide⟩ : ℚ) (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1018_0_0v (by simp) n1018_0_0t2
private theorem n1018_0_0j3 : SpanFeatureComponent (atomOwner ⟨1018,by decide⟩) 79 (⟨16776281,41943040,by decide,by decide⟩ : ℚ) (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1018_0_0v (by simp) n1018_0_0t3
private theorem n1018_0_0j5 : SpanFeatureComponent (atomOwner ⟨1018,by decide⟩) 79 (⟨16776281,41943040,by decide,by decide⟩ : ℚ) (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1018_0_0v (by simp) n1018_0_0t5
private theorem n1018_0_0j6 : SpanFeatureComponent (atomOwner ⟨1018,by decide⟩) 79 (⟨16776281,41943040,by decide,by decide⟩ : ℚ) (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1018_0_0v (fun _ => activeSpan79) n1018_0_0t6
private theorem n1018_0_0j7 : SpanFeatureComponent (atomOwner ⟨1018,by decide⟩) 79 (⟨16776281,41943040,by decide,by decide⟩ : ℚ) (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1018_0_0v (by simp) n1018_0_0t7
private theorem n1018_0_0j8 : SpanFeatureComponent (atomOwner ⟨1018,by decide⟩) 79 (⟨16776281,41943040,by decide,by decide⟩ : ℚ) (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1018_0_0v (by simp) n1018_0_0t8
private theorem n1018_0_0j9 : SpanFeatureComponent (atomOwner ⟨1018,by decide⟩) 79 (⟨16776281,41943040,by decide,by decide⟩ : ℚ) (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1018_0_0v (by simp) n1018_0_0t9
private theorem n1018_0_0j4 : SpanFeatureComponent (atomOwner ⟨1018,by decide⟩) 79 (⟨16776281,41943040,by decide,by decide⟩ : ℚ) (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1018_valid endpointValue1019_valid endpointPass1018_4
private theorem n1018_0_0j10 : SpanFeatureComponent (atomOwner ⟨1018,by decide⟩) 79 (⟨16776281,41943040,by decide,by decide⟩ : ℚ) (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1018_valid endpointValue1019_valid endpointPass1018_10
theorem atomReplay1018 : Numerics.SpanFeatureBounds (atomOwner ⟨1018,by decide⟩) (atomSpan ⟨1018,by decide⟩) (atomLeft ⟨1018,by decide⟩) (atomRight ⟨1018,by decide⟩) := by
  have hs : atomSpan ⟨1018,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1018,by decide⟩ = (⟨16776281,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1018,by decide⟩ = (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1018_0_0j0
  · exact n1018_0_0j1
  · exact n1018_0_0j2
  · exact n1018_0_0j3
  · exact n1018_0_0j4
  · exact n1018_0_0j5
  · exact n1018_0_0j6
  · exact n1018_0_0j7
  · exact n1018_0_0j8
  · exact n1018_0_0j9
  · exact n1018_0_0j10
private theorem n1019_0_0j0 : SpanFeatureComponent (atomOwner ⟨1019,by decide⟩) 79 (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) (⟨283101751,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1019_0_0v (by simp) n1019_0_0t0
private theorem n1019_0_0j1 : SpanFeatureComponent (atomOwner ⟨1019,by decide⟩) 79 (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) (⟨283101751,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1019_0_0v (by simp) n1019_0_0t1
private theorem n1019_0_0j2 : SpanFeatureComponent (atomOwner ⟨1019,by decide⟩) 79 (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) (⟨283101751,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1019_0_0v (by simp) n1019_0_0t2
private theorem n1019_0_0j3 : SpanFeatureComponent (atomOwner ⟨1019,by decide⟩) 79 (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) (⟨283101751,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1019_0_0v (by simp) n1019_0_0t3
private theorem n1019_0_0j5 : SpanFeatureComponent (atomOwner ⟨1019,by decide⟩) 79 (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) (⟨283101751,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1019_0_0v (by simp) n1019_0_0t5
private theorem n1019_0_0j6 : SpanFeatureComponent (atomOwner ⟨1019,by decide⟩) 79 (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) (⟨283101751,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1019_0_0v (fun _ => activeSpan79) n1019_0_0t6
private theorem n1019_0_0j7 : SpanFeatureComponent (atomOwner ⟨1019,by decide⟩) 79 (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) (⟨283101751,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1019_0_0v (by simp) n1019_0_0t7
private theorem n1019_0_0j8 : SpanFeatureComponent (atomOwner ⟨1019,by decide⟩) 79 (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) (⟨283101751,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1019_0_0v (by simp) n1019_0_0t8
private theorem n1019_0_0j9 : SpanFeatureComponent (atomOwner ⟨1019,by decide⟩) 79 (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) (⟨283101751,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1019_0_0v (by simp) n1019_0_0t9
private theorem n1019_0_0j4 : SpanFeatureComponent (atomOwner ⟨1019,by decide⟩) 79 (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) (⟨283101751,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1019_valid endpointValue1020_valid endpointPass1019_4
private theorem n1019_0_0j10 : SpanFeatureComponent (atomOwner ⟨1019,by decide⟩) 79 (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) (⟨283101751,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1019_valid endpointValue1020_valid endpointPass1019_10
theorem atomReplay1019 : Numerics.SpanFeatureBounds (atomOwner ⟨1019,by decide⟩) (atomSpan ⟨1019,by decide⟩) (atomLeft ⟨1019,by decide⟩) (atomRight ⟨1019,by decide⟩) := by
  have hs : atomSpan ⟨1019,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1019,by decide⟩ = (⟨18118448837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1019,by decide⟩ = (⟨283101751,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1019_0_0j0
  · exact n1019_0_0j1
  · exact n1019_0_0j2
  · exact n1019_0_0j3
  · exact n1019_0_0j4
  · exact n1019_0_0j5
  · exact n1019_0_0j6
  · exact n1019_0_0j7
  · exact n1019_0_0j8
  · exact n1019_0_0j9
  · exact n1019_0_0j10
private theorem n1020_0_0j0 : SpanFeatureComponent (atomOwner ⟨1020,by decide⟩) 79 (⟨283101751,707788800,by decide,by decide⟩ : ℚ) (⟨134211653,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1020_0_0v (by simp) n1020_0_0t0
private theorem n1020_0_0j1 : SpanFeatureComponent (atomOwner ⟨1020,by decide⟩) 79 (⟨283101751,707788800,by decide,by decide⟩ : ℚ) (⟨134211653,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1020_0_0v (by simp) n1020_0_0t1
private theorem n1020_0_0j2 : SpanFeatureComponent (atomOwner ⟨1020,by decide⟩) 79 (⟨283101751,707788800,by decide,by decide⟩ : ℚ) (⟨134211653,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1020_0_0v (by simp) n1020_0_0t2
private theorem n1020_0_0j3 : SpanFeatureComponent (atomOwner ⟨1020,by decide⟩) 79 (⟨283101751,707788800,by decide,by decide⟩ : ℚ) (⟨134211653,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1020_0_0v (by simp) n1020_0_0t3
private theorem n1020_0_0j5 : SpanFeatureComponent (atomOwner ⟨1020,by decide⟩) 79 (⟨283101751,707788800,by decide,by decide⟩ : ℚ) (⟨134211653,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1020_0_0v (by simp) n1020_0_0t5
private theorem n1020_0_0j6 : SpanFeatureComponent (atomOwner ⟨1020,by decide⟩) 79 (⟨283101751,707788800,by decide,by decide⟩ : ℚ) (⟨134211653,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1020_0_0v (fun _ => activeSpan79) n1020_0_0t6
private theorem n1020_0_0j7 : SpanFeatureComponent (atomOwner ⟨1020,by decide⟩) 79 (⟨283101751,707788800,by decide,by decide⟩ : ℚ) (⟨134211653,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1020_0_0v (by simp) n1020_0_0t7
private theorem n1020_0_0j8 : SpanFeatureComponent (atomOwner ⟨1020,by decide⟩) 79 (⟨283101751,707788800,by decide,by decide⟩ : ℚ) (⟨134211653,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1020_0_0v (by simp) n1020_0_0t8
private theorem n1020_0_0j9 : SpanFeatureComponent (atomOwner ⟨1020,by decide⟩) 79 (⟨283101751,707788800,by decide,by decide⟩ : ℚ) (⟨134211653,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1020_0_0v (by simp) n1020_0_0t9
private theorem n1020_0_0j4 : SpanFeatureComponent (atomOwner ⟨1020,by decide⟩) 79 (⟨283101751,707788800,by decide,by decide⟩ : ℚ) (⟨134211653,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1020_valid endpointValue1021_valid endpointPass1020_4
private theorem n1020_0_0j10 : SpanFeatureComponent (atomOwner ⟨1020,by decide⟩) 79 (⟨283101751,707788800,by decide,by decide⟩ : ℚ) (⟨134211653,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1020_valid endpointValue1021_valid endpointPass1020_10
theorem atomReplay1020 : Numerics.SpanFeatureBounds (atomOwner ⟨1020,by decide⟩) (atomSpan ⟨1020,by decide⟩) (atomLeft ⟨1020,by decide⟩) (atomRight ⟨1020,by decide⟩) := by
  have hs : atomSpan ⟨1020,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1020,by decide⟩ = (⟨283101751,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1020,by decide⟩ = (⟨134211653,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1020_0_0j0
  · exact n1020_0_0j1
  · exact n1020_0_0j2
  · exact n1020_0_0j3
  · exact n1020_0_0j4
  · exact n1020_0_0j5
  · exact n1020_0_0j6
  · exact n1020_0_0j7
  · exact n1020_0_0j8
  · exact n1020_0_0j9
  · exact n1020_0_0j10
private theorem n1021_0_0j0 : SpanFeatureComponent (atomOwner ⟨1021,by decide⟩) 79 (⟨134211653,335544320,by decide,by decide⟩ : ℚ) (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1021_0_0v (by simp) n1021_0_0t0
private theorem n1021_0_0j1 : SpanFeatureComponent (atomOwner ⟨1021,by decide⟩) 79 (⟨134211653,335544320,by decide,by decide⟩ : ℚ) (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1021_0_0v (by simp) n1021_0_0t1
private theorem n1021_0_0j2 : SpanFeatureComponent (atomOwner ⟨1021,by decide⟩) 79 (⟨134211653,335544320,by decide,by decide⟩ : ℚ) (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1021_0_0v (by simp) n1021_0_0t2
private theorem n1021_0_0j3 : SpanFeatureComponent (atomOwner ⟨1021,by decide⟩) 79 (⟨134211653,335544320,by decide,by decide⟩ : ℚ) (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1021_0_0v (by simp) n1021_0_0t3
private theorem n1021_0_0j5 : SpanFeatureComponent (atomOwner ⟨1021,by decide⟩) 79 (⟨134211653,335544320,by decide,by decide⟩ : ℚ) (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1021_0_0v (by simp) n1021_0_0t5
private theorem n1021_0_0j6 : SpanFeatureComponent (atomOwner ⟨1021,by decide⟩) 79 (⟨134211653,335544320,by decide,by decide⟩ : ℚ) (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1021_0_0v (fun _ => activeSpan79) n1021_0_0t6
private theorem n1021_0_0j7 : SpanFeatureComponent (atomOwner ⟨1021,by decide⟩) 79 (⟨134211653,335544320,by decide,by decide⟩ : ℚ) (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1021_0_0v (by simp) n1021_0_0t7
private theorem n1021_0_0j8 : SpanFeatureComponent (atomOwner ⟨1021,by decide⟩) 79 (⟨134211653,335544320,by decide,by decide⟩ : ℚ) (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1021_0_0v (by simp) n1021_0_0t8
private theorem n1021_0_0j9 : SpanFeatureComponent (atomOwner ⟨1021,by decide⟩) 79 (⟨134211653,335544320,by decide,by decide⟩ : ℚ) (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1021_0_0v (by simp) n1021_0_0t9
private theorem n1021_0_0j4 : SpanFeatureComponent (atomOwner ⟨1021,by decide⟩) 79 (⟨134211653,335544320,by decide,by decide⟩ : ℚ) (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1021_valid endpointValue1022_valid endpointPass1021_4
private theorem n1021_0_0j10 : SpanFeatureComponent (atomOwner ⟨1021,by decide⟩) 79 (⟨134211653,335544320,by decide,by decide⟩ : ℚ) (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1021_valid endpointValue1022_valid endpointPass1021_10
theorem atomReplay1021 : Numerics.SpanFeatureBounds (atomOwner ⟨1021,by decide⟩) (atomSpan ⟨1021,by decide⟩) (atomLeft ⟨1021,by decide⟩) (atomRight ⟨1021,by decide⟩) := by
  have hs : atomSpan ⟨1021,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1021,by decide⟩ = (⟨134211653,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1021,by decide⟩ = (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1021_0_0j0
  · exact n1021_0_0j1
  · exact n1021_0_0j2
  · exact n1021_0_0j3
  · exact n1021_0_0j4
  · exact n1021_0_0j5
  · exact n1021_0_0j6
  · exact n1021_0_0j7
  · exact n1021_0_0j8
  · exact n1021_0_0j9
  · exact n1021_0_0j10
private theorem n1022_0_0j0 : SpanFeatureComponent (atomOwner ⟨1022,by decide⟩) 79 (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1022_0_0v (by simp) n1022_0_0t0
private theorem n1022_0_0j1 : SpanFeatureComponent (atomOwner ⟨1022,by decide⟩) 79 (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1022_0_0v (by simp) n1022_0_0t1
private theorem n1022_0_0j2 : SpanFeatureComponent (atomOwner ⟨1022,by decide⟩) 79 (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1022_0_0v (by simp) n1022_0_0t2
private theorem n1022_0_0j3 : SpanFeatureComponent (atomOwner ⟨1022,by decide⟩) 79 (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1022_0_0v (by simp) n1022_0_0t3
private theorem n1022_0_0j5 : SpanFeatureComponent (atomOwner ⟨1022,by decide⟩) 79 (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1022_0_0v (by simp) n1022_0_0t5
private theorem n1022_0_0j6 : SpanFeatureComponent (atomOwner ⟨1022,by decide⟩) 79 (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1022_0_0v (fun _ => activeSpan79) n1022_0_0t6
private theorem n1022_0_0j7 : SpanFeatureComponent (atomOwner ⟨1022,by decide⟩) 79 (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1022_0_0v (by simp) n1022_0_0t7
private theorem n1022_0_0j8 : SpanFeatureComponent (atomOwner ⟨1022,by decide⟩) 79 (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1022_0_0v (by simp) n1022_0_0t8
private theorem n1022_0_0j9 : SpanFeatureComponent (atomOwner ⟨1022,by decide⟩) 79 (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1022_0_0v (by simp) n1022_0_0t9
private theorem n1022_0_0j4 : SpanFeatureComponent (atomOwner ⟨1022,by decide⟩) 79 (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1022_valid endpointValue1023_valid endpointPass1022_4
private theorem n1022_0_0j10 : SpanFeatureComponent (atomOwner ⟨1022,by decide⟩) 79 (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1022_valid endpointValue1023_valid endpointPass1022_10
theorem atomReplay1022 : Numerics.SpanFeatureBounds (atomOwner ⟨1022,by decide⟩) (atomSpan ⟨1022,by decide⟩) (atomLeft ⟨1022,by decide⟩) (atomRight ⟨1022,by decide⟩) := by
  have hs : atomSpan ⟨1022,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1022,by decide⟩ = (⟨2264829013,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1022,by decide⟩ = (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1022_0_0j0
  · exact n1022_0_0j1
  · exact n1022_0_0j2
  · exact n1022_0_0j3
  · exact n1022_0_0j4
  · exact n1022_0_0j5
  · exact n1022_0_0j6
  · exact n1022_0_0j7
  · exact n1022_0_0j8
  · exact n1022_0_0j9
  · exact n1022_0_0j10
private theorem n1023_0_0j0 : SpanFeatureComponent (atomOwner ⟨1023,by decide⟩) 79 (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) (⟨1310673,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1023_0_0v (by simp) n1023_0_0t0
private theorem n1023_0_0j1 : SpanFeatureComponent (atomOwner ⟨1023,by decide⟩) 79 (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) (⟨1310673,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1023_0_0v (by simp) n1023_0_0t1
private theorem n1023_0_0j2 : SpanFeatureComponent (atomOwner ⟨1023,by decide⟩) 79 (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) (⟨1310673,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1023_0_0v (by simp) n1023_0_0t2
private theorem n1023_0_0j3 : SpanFeatureComponent (atomOwner ⟨1023,by decide⟩) 79 (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) (⟨1310673,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1023_0_0v (by simp) n1023_0_0t3
private theorem n1023_0_0j5 : SpanFeatureComponent (atomOwner ⟨1023,by decide⟩) 79 (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) (⟨1310673,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1023_0_0v (by simp) n1023_0_0t5
private theorem n1023_0_0j6 : SpanFeatureComponent (atomOwner ⟨1023,by decide⟩) 79 (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) (⟨1310673,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n1023_0_0v (fun _ => activeSpan79) n1023_0_0t6
private theorem n1023_0_0j7 : SpanFeatureComponent (atomOwner ⟨1023,by decide⟩) 79 (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) (⟨1310673,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1023_0_0v (by simp) n1023_0_0t7
private theorem n1023_0_0j8 : SpanFeatureComponent (atomOwner ⟨1023,by decide⟩) 79 (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) (⟨1310673,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1023_0_0v (by simp) n1023_0_0t8
private theorem n1023_0_0j9 : SpanFeatureComponent (atomOwner ⟨1023,by decide⟩) 79 (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) (⟨1310673,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1023_0_0v (by simp) n1023_0_0t9
private theorem n1023_0_0j4 : SpanFeatureComponent (atomOwner ⟨1023,by decide⟩) 79 (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) (⟨1310673,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1023_valid endpointValue1024_valid endpointPass1023_4
private theorem n1023_0_0j10 : SpanFeatureComponent (atomOwner ⟨1023,by decide⟩) 79 (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) (⟨1310673,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue1023_valid endpointValue1024_valid endpointPass1023_10
theorem atomReplay1023 : Numerics.SpanFeatureBounds (atomOwner ⟨1023,by decide⟩) (atomSpan ⟨1023,by decide⟩) (atomLeft ⟨1023,by decide⟩) (atomRight ⟨1023,by decide⟩) := by
  have hs : atomSpan ⟨1023,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨1023,by decide⟩ = (⟨3623737781,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1023,by decide⟩ = (⟨1310673,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1023_0_0j0
  · exact n1023_0_0j1
  · exact n1023_0_0j2
  · exact n1023_0_0j3
  · exact n1023_0_0j4
  · exact n1023_0_0j5
  · exact n1023_0_0j6
  · exact n1023_0_0j7
  · exact n1023_0_0j8
  · exact n1023_0_0j9
  · exact n1023_0_0j10

theorem replayPart31 : CoversIndices AtomReplayed 992 1024 := by
  refine coversIndices_of_fin (P := AtomReplayed) 992 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay992
  · intro h
    exact atomReplay993
  · intro h
    exact atomReplay994
  · intro h
    exact atomReplay995
  · intro h
    exact atomReplay996
  · intro h
    exact atomReplay997
  · intro h
    exact atomReplay998
  · intro h
    exact atomReplay999
  · intro h
    exact atomReplay1000
  · intro h
    exact atomReplay1001
  · intro h
    exact atomReplay1002
  · intro h
    exact atomReplay1003
  · intro h
    exact atomReplay1004
  · intro h
    exact atomReplay1005
  · intro h
    exact atomReplay1006
  · intro h
    exact atomReplay1007
  · intro h
    exact atomReplay1008
  · intro h
    exact atomReplay1009
  · intro h
    exact atomReplay1010
  · intro h
    exact atomReplay1011
  · intro h
    exact atomReplay1012
  · intro h
    exact atomReplay1013
  · intro h
    exact atomReplay1014
  · intro h
    exact atomReplay1015
  · intro h
    exact atomReplay1016
  · intro h
    exact atomReplay1017
  · intro h
    exact atomReplay1018
  · intro h
    exact atomReplay1019
  · intro h
    exact atomReplay1020
  · intro h
    exact atomReplay1021
  · intro h
    exact atomReplay1022
  · intro h
    exact atomReplay1023
end Frankl.CertificateFeature
