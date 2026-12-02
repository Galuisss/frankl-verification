import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part082
import Frankl.CertificateFeatureReplay.Part080
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2624_0_0j0 : SpanFeatureComponent (atomOwner ⟨2624,by decide⟩) 124 (⟨130462039,209715200,by decide,by decide⟩ : ℚ) (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2624_0_0v (by simp) n2624_0_0t0
private theorem n2624_0_0j1 : SpanFeatureComponent (atomOwner ⟨2624,by decide⟩) 124 (⟨130462039,209715200,by decide,by decide⟩ : ℚ) (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2624_0_0v (by simp) n2624_0_0t1
private theorem n2624_0_0j2 : SpanFeatureComponent (atomOwner ⟨2624,by decide⟩) 124 (⟨130462039,209715200,by decide,by decide⟩ : ℚ) (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2624_0_0v (by simp) n2624_0_0t2
private theorem n2624_0_0j3 : SpanFeatureComponent (atomOwner ⟨2624,by decide⟩) 124 (⟨130462039,209715200,by decide,by decide⟩ : ℚ) (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2624_0_0v (by simp) n2624_0_0t3
private theorem n2624_0_0j5 : SpanFeatureComponent (atomOwner ⟨2624,by decide⟩) 124 (⟨130462039,209715200,by decide,by decide⟩ : ℚ) (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2624_0_0v (by simp) n2624_0_0t5
private theorem n2624_0_0j6 : SpanFeatureComponent (atomOwner ⟨2624,by decide⟩) 124 (⟨130462039,209715200,by decide,by decide⟩ : ℚ) (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2624_0_0v (fun _ => activeSpan124) n2624_0_0t6
private theorem n2624_0_0j7 : SpanFeatureComponent (atomOwner ⟨2624,by decide⟩) 124 (⟨130462039,209715200,by decide,by decide⟩ : ℚ) (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2624_0_0v (by simp) n2624_0_0t7
private theorem n2624_0_0j8 : SpanFeatureComponent (atomOwner ⟨2624,by decide⟩) 124 (⟨130462039,209715200,by decide,by decide⟩ : ℚ) (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2624_0_0v (by simp) n2624_0_0t8
private theorem n2624_0_0j9 : SpanFeatureComponent (atomOwner ⟨2624,by decide⟩) 124 (⟨130462039,209715200,by decide,by decide⟩ : ℚ) (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2624_0_0v (by simp) n2624_0_0t9
private theorem n2624_0_0j4 : SpanFeatureComponent (atomOwner ⟨2624,by decide⟩) 124 (⟨130462039,209715200,by decide,by decide⟩ : ℚ) (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2624_valid endpointValue2625_valid endpointPass2624_4
private theorem n2624_0_0j10 : SpanFeatureComponent (atomOwner ⟨2624,by decide⟩) 124 (⟨130462039,209715200,by decide,by decide⟩ : ℚ) (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2624_valid endpointValue2625_valid endpointPass2624_10
theorem atomReplay2624 : Numerics.SpanFeatureBounds (atomOwner ⟨2624,by decide⟩) (atomSpan ⟨2624,by decide⟩) (atomLeft ⟨2624,by decide⟩) (atomRight ⟨2624,by decide⟩) := by
  have hs : atomSpan ⟨2624,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2624,by decide⟩ = (⟨130462039,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2624,by decide⟩ = (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2624_0_0j0
  · exact n2624_0_0j1
  · exact n2624_0_0j2
  · exact n2624_0_0j3
  · exact n2624_0_0j4
  · exact n2624_0_0j5
  · exact n2624_0_0j6
  · exact n2624_0_0j7
  · exact n2624_0_0j8
  · exact n2624_0_0j9
  · exact n2624_0_0j10
private theorem n2625_0_0j0 : SpanFeatureComponent (atomOwner ⟨2625,by decide⟩) 124 (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) (⟨55040381,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2625_0_0v (by simp) n2625_0_0t0
private theorem n2625_0_0j1 : SpanFeatureComponent (atomOwner ⟨2625,by decide⟩) 124 (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) (⟨55040381,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2625_0_0v (by simp) n2625_0_0t1
private theorem n2625_0_0j2 : SpanFeatureComponent (atomOwner ⟨2625,by decide⟩) 124 (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) (⟨55040381,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2625_0_0v (by simp) n2625_0_0t2
private theorem n2625_0_0j3 : SpanFeatureComponent (atomOwner ⟨2625,by decide⟩) 124 (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) (⟨55040381,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2625_0_0v (by simp) n2625_0_0t3
private theorem n2625_0_0j5 : SpanFeatureComponent (atomOwner ⟨2625,by decide⟩) 124 (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) (⟨55040381,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2625_0_0v (by simp) n2625_0_0t5
private theorem n2625_0_0j6 : SpanFeatureComponent (atomOwner ⟨2625,by decide⟩) 124 (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) (⟨55040381,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2625_0_0v (fun _ => activeSpan124) n2625_0_0t6
private theorem n2625_0_0j7 : SpanFeatureComponent (atomOwner ⟨2625,by decide⟩) 124 (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) (⟨55040381,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2625_0_0v (by simp) n2625_0_0t7
private theorem n2625_0_0j8 : SpanFeatureComponent (atomOwner ⟨2625,by decide⟩) 124 (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) (⟨55040381,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2625_0_0v (by simp) n2625_0_0t8
private theorem n2625_0_0j9 : SpanFeatureComponent (atomOwner ⟨2625,by decide⟩) 124 (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) (⟨55040381,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2625_0_0v (by simp) n2625_0_0t9
private theorem n2625_0_0j4 : SpanFeatureComponent (atomOwner ⟨2625,by decide⟩) 124 (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) (⟨55040381,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2625_valid endpointValue2626_valid endpointPass2625_4
private theorem n2625_0_0j10 : SpanFeatureComponent (atomOwner ⟨2625,by decide⟩) 124 (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) (⟨55040381,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2625_valid endpointValue2626_valid endpointPass2625_10
theorem atomReplay2625 : Numerics.SpanFeatureBounds (atomOwner ⟨2625,by decide⟩) (atomSpan ⟨2625,by decide⟩) (atomLeft ⟨2625,by decide⟩) (atomRight ⟨2625,by decide⟩) := by
  have hs : atomSpan ⟨2625,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2625,by decide⟩ = (⟨1127209505,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2625,by decide⟩ = (⟨55040381,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2625_0_0j0
  · exact n2625_0_0j1
  · exact n2625_0_0j2
  · exact n2625_0_0j3
  · exact n2625_0_0j4
  · exact n2625_0_0j5
  · exact n2625_0_0j6
  · exact n2625_0_0j7
  · exact n2625_0_0j8
  · exact n2625_0_0j9
  · exact n2625_0_0j10
private theorem n2626_0_0j0 : SpanFeatureComponent (atomOwner ⟨2626,by decide⟩) 124 (⟨55040381,88473600,by decide,by decide⟩ : ℚ) (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2626_0_0v (by simp) n2626_0_0t0
private theorem n2626_0_0j1 : SpanFeatureComponent (atomOwner ⟨2626,by decide⟩) 124 (⟨55040381,88473600,by decide,by decide⟩ : ℚ) (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2626_0_0v (by simp) n2626_0_0t1
private theorem n2626_0_0j2 : SpanFeatureComponent (atomOwner ⟨2626,by decide⟩) 124 (⟨55040381,88473600,by decide,by decide⟩ : ℚ) (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2626_0_0v (by simp) n2626_0_0t2
private theorem n2626_0_0j3 : SpanFeatureComponent (atomOwner ⟨2626,by decide⟩) 124 (⟨55040381,88473600,by decide,by decide⟩ : ℚ) (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2626_0_0v (by simp) n2626_0_0t3
private theorem n2626_0_0j5 : SpanFeatureComponent (atomOwner ⟨2626,by decide⟩) 124 (⟨55040381,88473600,by decide,by decide⟩ : ℚ) (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2626_0_0v (by simp) n2626_0_0t5
private theorem n2626_0_0j6 : SpanFeatureComponent (atomOwner ⟨2626,by decide⟩) 124 (⟨55040381,88473600,by decide,by decide⟩ : ℚ) (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2626_0_0v (fun _ => activeSpan124) n2626_0_0t6
private theorem n2626_0_0j7 : SpanFeatureComponent (atomOwner ⟨2626,by decide⟩) 124 (⟨55040381,88473600,by decide,by decide⟩ : ℚ) (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2626_0_0v (by simp) n2626_0_0t7
private theorem n2626_0_0j8 : SpanFeatureComponent (atomOwner ⟨2626,by decide⟩) 124 (⟨55040381,88473600,by decide,by decide⟩ : ℚ) (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2626_0_0v (by simp) n2626_0_0t8
private theorem n2626_0_0j9 : SpanFeatureComponent (atomOwner ⟨2626,by decide⟩) 124 (⟨55040381,88473600,by decide,by decide⟩ : ℚ) (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2626_0_0v (by simp) n2626_0_0t9
private theorem n2626_0_0j4 : SpanFeatureComponent (atomOwner ⟨2626,by decide⟩) 124 (⟨55040381,88473600,by decide,by decide⟩ : ℚ) (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2626_valid endpointValue2627_valid endpointPass2626_4
private theorem n2626_0_0j10 : SpanFeatureComponent (atomOwner ⟨2626,by decide⟩) 124 (⟨55040381,88473600,by decide,by decide⟩ : ℚ) (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2626_valid endpointValue2627_valid endpointPass2626_10
theorem atomReplay2626 : Numerics.SpanFeatureBounds (atomOwner ⟨2626,by decide⟩) (atomSpan ⟨2626,by decide⟩) (atomLeft ⟨2626,by decide⟩) (atomRight ⟨2626,by decide⟩) := by
  have hs : atomSpan ⟨2626,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2626,by decide⟩ = (⟨55040381,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2626,by decide⟩ = (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2626_0_0j0
  · exact n2626_0_0j1
  · exact n2626_0_0j2
  · exact n2626_0_0j3
  · exact n2626_0_0j4
  · exact n2626_0_0j5
  · exact n2626_0_0j6
  · exact n2626_0_0j7
  · exact n2626_0_0j8
  · exact n2626_0_0j9
  · exact n2626_0_0j10
private theorem n2627_0_0j0 : SpanFeatureComponent (atomOwner ⟨2627,by decide⟩) 124 (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2627_0_0v (by simp) n2627_0_0t0
private theorem n2627_0_0j1 : SpanFeatureComponent (atomOwner ⟨2627,by decide⟩) 124 (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2627_0_0v (by simp) n2627_0_0t1
private theorem n2627_0_0j2 : SpanFeatureComponent (atomOwner ⟨2627,by decide⟩) 124 (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2627_0_0v (by simp) n2627_0_0t2
private theorem n2627_0_0j3 : SpanFeatureComponent (atomOwner ⟨2627,by decide⟩) 124 (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2627_0_0v (by simp) n2627_0_0t3
private theorem n2627_0_0j5 : SpanFeatureComponent (atomOwner ⟨2627,by decide⟩) 124 (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2627_0_0v (by simp) n2627_0_0t5
private theorem n2627_0_0j6 : SpanFeatureComponent (atomOwner ⟨2627,by decide⟩) 124 (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2627_0_0v (fun _ => activeSpan124) n2627_0_0t6
private theorem n2627_0_0j7 : SpanFeatureComponent (atomOwner ⟨2627,by decide⟩) 124 (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2627_0_0v (by simp) n2627_0_0t7
private theorem n2627_0_0j8 : SpanFeatureComponent (atomOwner ⟨2627,by decide⟩) 124 (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2627_0_0v (by simp) n2627_0_0t8
private theorem n2627_0_0j9 : SpanFeatureComponent (atomOwner ⟨2627,by decide⟩) 124 (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2627_0_0v (by simp) n2627_0_0t9
private theorem n2627_0_0j4 : SpanFeatureComponent (atomOwner ⟨2627,by decide⟩) 124 (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2627_valid endpointValue2628_valid endpointPass2627_4
private theorem n2627_0_0j10 : SpanFeatureComponent (atomOwner ⟨2627,by decide⟩) 124 (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2627_valid endpointValue2628_valid endpointPass2627_10
theorem atomReplay2627 : Numerics.SpanFeatureBounds (atomOwner ⟨2627,by decide⟩) (atomSpan ⟨2627,by decide⟩) (atomLeft ⟨2627,by decide⟩) (atomRight ⟨2627,by decide⟩) := by
  have hs : atomSpan ⟨2627,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2627,by decide⟩ = (⟨1043744917,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2627,by decide⟩ = (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2627_0_0j0
  · exact n2627_0_0j1
  · exact n2627_0_0j2
  · exact n2627_0_0j3
  · exact n2627_0_0j4
  · exact n2627_0_0j5
  · exact n2627_0_0j6
  · exact n2627_0_0j7
  · exact n2627_0_0j8
  · exact n2627_0_0j9
  · exact n2627_0_0j10
private theorem n2628_0_0j0 : SpanFeatureComponent (atomOwner ⟨2628,by decide⟩) 124 (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2628_0_0v (by simp) n2628_0_0t0
private theorem n2628_0_0j1 : SpanFeatureComponent (atomOwner ⟨2628,by decide⟩) 124 (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2628_0_0v (by simp) n2628_0_0t1
private theorem n2628_0_0j2 : SpanFeatureComponent (atomOwner ⟨2628,by decide⟩) 124 (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2628_0_0v (by simp) n2628_0_0t2
private theorem n2628_0_0j3 : SpanFeatureComponent (atomOwner ⟨2628,by decide⟩) 124 (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2628_0_0v (by simp) n2628_0_0t3
private theorem n2628_0_0j5 : SpanFeatureComponent (atomOwner ⟨2628,by decide⟩) 124 (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2628_0_0v (by simp) n2628_0_0t5
private theorem n2628_0_0j6 : SpanFeatureComponent (atomOwner ⟨2628,by decide⟩) 124 (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2628_0_0v (fun _ => activeSpan124) n2628_0_0t6
private theorem n2628_0_0j7 : SpanFeatureComponent (atomOwner ⟨2628,by decide⟩) 124 (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2628_0_0v (by simp) n2628_0_0t7
private theorem n2628_0_0j8 : SpanFeatureComponent (atomOwner ⟨2628,by decide⟩) 124 (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2628_0_0v (by simp) n2628_0_0t8
private theorem n2628_0_0j9 : SpanFeatureComponent (atomOwner ⟨2628,by decide⟩) 124 (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2628_0_0v (by simp) n2628_0_0t9
private theorem n2628_0_0j4 : SpanFeatureComponent (atomOwner ⟨2628,by decide⟩) 124 (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2628_valid endpointValue2629_valid endpointPass2628_4
private theorem n2628_0_0j10 : SpanFeatureComponent (atomOwner ⟨2628,by decide⟩) 124 (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2628_valid endpointValue2629_valid endpointPass2628_10
theorem atomReplay2628 : Numerics.SpanFeatureBounds (atomOwner ⟨2628,by decide⟩) (atomSpan ⟨2628,by decide⟩) (atomLeft ⟨2628,by decide⟩) (atomRight ⟨2628,by decide⟩) := by
  have hs : atomSpan ⟨2628,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2628,by decide⟩ = (⟨704538767,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2628,by decide⟩ = (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2628_0_0j0
  · exact n2628_0_0j1
  · exact n2628_0_0j2
  · exact n2628_0_0j3
  · exact n2628_0_0j4
  · exact n2628_0_0j5
  · exact n2628_0_0j6
  · exact n2628_0_0j7
  · exact n2628_0_0j8
  · exact n2628_0_0j9
  · exact n2628_0_0j10
private theorem n2629_0_0j0 : SpanFeatureComponent (atomOwner ⟨2629,by decide⟩) 124 (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) (⟨652371,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2629_0_0v (by simp) n2629_0_0t0
private theorem n2629_0_0j1 : SpanFeatureComponent (atomOwner ⟨2629,by decide⟩) 124 (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) (⟨652371,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2629_0_0v (by simp) n2629_0_0t1
private theorem n2629_0_0j2 : SpanFeatureComponent (atomOwner ⟨2629,by decide⟩) 124 (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) (⟨652371,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2629_0_0v (by simp) n2629_0_0t2
private theorem n2629_0_0j3 : SpanFeatureComponent (atomOwner ⟨2629,by decide⟩) 124 (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) (⟨652371,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2629_0_0v (by simp) n2629_0_0t3
private theorem n2629_0_0j5 : SpanFeatureComponent (atomOwner ⟨2629,by decide⟩) 124 (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) (⟨652371,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2629_0_0v (by simp) n2629_0_0t5
private theorem n2629_0_0j6 : SpanFeatureComponent (atomOwner ⟨2629,by decide⟩) 124 (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) (⟨652371,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2629_0_0v (fun _ => activeSpan124) n2629_0_0t6
private theorem n2629_0_0j7 : SpanFeatureComponent (atomOwner ⟨2629,by decide⟩) 124 (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) (⟨652371,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2629_0_0v (by simp) n2629_0_0t7
private theorem n2629_0_0j8 : SpanFeatureComponent (atomOwner ⟨2629,by decide⟩) 124 (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) (⟨652371,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2629_0_0v (by simp) n2629_0_0t8
private theorem n2629_0_0j9 : SpanFeatureComponent (atomOwner ⟨2629,by decide⟩) 124 (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) (⟨652371,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2629_0_0v (by simp) n2629_0_0t9
private theorem n2629_0_0j4 : SpanFeatureComponent (atomOwner ⟨2629,by decide⟩) 124 (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) (⟨652371,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2629_valid endpointValue2630_valid endpointPass2629_4
private theorem n2629_0_0j10 : SpanFeatureComponent (atomOwner ⟨2629,by decide⟩) 124 (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) (⟨652371,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2629_valid endpointValue2630_valid endpointPass2629_10
theorem atomReplay2629 : Numerics.SpanFeatureBounds (atomOwner ⟨2629,by decide⟩) (atomSpan ⟨2629,by decide⟩) (atomLeft ⟨2629,by decide⟩) (atomRight ⟨2629,by decide⟩) := by
  have hs : atomSpan ⟨2629,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2629,by decide⟩ = (⟨28181988829,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2629,by decide⟩ = (⟨652371,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2629_0_0j0
  · exact n2629_0_0j1
  · exact n2629_0_0j2
  · exact n2629_0_0j3
  · exact n2629_0_0j4
  · exact n2629_0_0j5
  · exact n2629_0_0j6
  · exact n2629_0_0j7
  · exact n2629_0_0j8
  · exact n2629_0_0j9
  · exact n2629_0_0j10
private theorem n2630_0_0j0 : SpanFeatureComponent (atomOwner ⟨2630,by decide⟩) 124 (⟨652371,1048576,by decide,by decide⟩ : ℚ) (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2630_0_0v (by simp) n2630_0_0t0
private theorem n2630_0_0j1 : SpanFeatureComponent (atomOwner ⟨2630,by decide⟩) 124 (⟨652371,1048576,by decide,by decide⟩ : ℚ) (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2630_0_0v (by simp) n2630_0_0t1
private theorem n2630_0_0j2 : SpanFeatureComponent (atomOwner ⟨2630,by decide⟩) 124 (⟨652371,1048576,by decide,by decide⟩ : ℚ) (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2630_0_0v (by simp) n2630_0_0t2
private theorem n2630_0_0j3 : SpanFeatureComponent (atomOwner ⟨2630,by decide⟩) 124 (⟨652371,1048576,by decide,by decide⟩ : ℚ) (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2630_0_0v (by simp) n2630_0_0t3
private theorem n2630_0_0j5 : SpanFeatureComponent (atomOwner ⟨2630,by decide⟩) 124 (⟨652371,1048576,by decide,by decide⟩ : ℚ) (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2630_0_0v (by simp) n2630_0_0t5
private theorem n2630_0_0j6 : SpanFeatureComponent (atomOwner ⟨2630,by decide⟩) 124 (⟨652371,1048576,by decide,by decide⟩ : ℚ) (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2630_0_0v (fun _ => activeSpan124) n2630_0_0t6
private theorem n2630_0_0j7 : SpanFeatureComponent (atomOwner ⟨2630,by decide⟩) 124 (⟨652371,1048576,by decide,by decide⟩ : ℚ) (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2630_0_0v (by simp) n2630_0_0t7
private theorem n2630_0_0j8 : SpanFeatureComponent (atomOwner ⟨2630,by decide⟩) 124 (⟨652371,1048576,by decide,by decide⟩ : ℚ) (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2630_0_0v (by simp) n2630_0_0t8
private theorem n2630_0_0j9 : SpanFeatureComponent (atomOwner ⟨2630,by decide⟩) 124 (⟨652371,1048576,by decide,by decide⟩ : ℚ) (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2630_0_0v (by simp) n2630_0_0t9
private theorem n2630_0_0j4 : SpanFeatureComponent (atomOwner ⟨2630,by decide⟩) 124 (⟨652371,1048576,by decide,by decide⟩ : ℚ) (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2630_valid endpointValue2631_valid endpointPass2630_4
private theorem n2630_0_0j10 : SpanFeatureComponent (atomOwner ⟨2630,by decide⟩) 124 (⟨652371,1048576,by decide,by decide⟩ : ℚ) (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2630_valid endpointValue2631_valid endpointPass2630_10
theorem atomReplay2630 : Numerics.SpanFeatureBounds (atomOwner ⟨2630,by decide⟩) (atomSpan ⟨2630,by decide⟩) (atomLeft ⟨2630,by decide⟩) (atomRight ⟨2630,by decide⟩) := by
  have hs : atomSpan ⟨2630,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2630,by decide⟩ = (⟨652371,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2630,by decide⟩ = (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2630_0_0j0
  · exact n2630_0_0j1
  · exact n2630_0_0j2
  · exact n2630_0_0j3
  · exact n2630_0_0j4
  · exact n2630_0_0j5
  · exact n2630_0_0j6
  · exact n2630_0_0j7
  · exact n2630_0_0j8
  · exact n2630_0_0j9
  · exact n2630_0_0j10
private theorem n2631_0_0j0 : SpanFeatureComponent (atomOwner ⟨2631,by decide⟩) 124 (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2631_0_0v (by simp) n2631_0_0t0
private theorem n2631_0_0j1 : SpanFeatureComponent (atomOwner ⟨2631,by decide⟩) 124 (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2631_0_0v (by simp) n2631_0_0t1
private theorem n2631_0_0j2 : SpanFeatureComponent (atomOwner ⟨2631,by decide⟩) 124 (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2631_0_0v (by simp) n2631_0_0t2
private theorem n2631_0_0j3 : SpanFeatureComponent (atomOwner ⟨2631,by decide⟩) 124 (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2631_0_0v (by simp) n2631_0_0t3
private theorem n2631_0_0j5 : SpanFeatureComponent (atomOwner ⟨2631,by decide⟩) 124 (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2631_0_0v (by simp) n2631_0_0t5
private theorem n2631_0_0j6 : SpanFeatureComponent (atomOwner ⟨2631,by decide⟩) 124 (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2631_0_0v (fun _ => activeSpan124) n2631_0_0t6
private theorem n2631_0_0j7 : SpanFeatureComponent (atomOwner ⟨2631,by decide⟩) 124 (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2631_0_0v (by simp) n2631_0_0t7
private theorem n2631_0_0j8 : SpanFeatureComponent (atomOwner ⟨2631,by decide⟩) 124 (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2631_0_0v (by simp) n2631_0_0t8
private theorem n2631_0_0j9 : SpanFeatureComponent (atomOwner ⟨2631,by decide⟩) 124 (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2631_0_0v (by simp) n2631_0_0t9
private theorem n2631_0_0j4 : SpanFeatureComponent (atomOwner ⟨2631,by decide⟩) 124 (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2631_valid endpointValue2632_valid endpointPass2631_4
private theorem n2631_0_0j10 : SpanFeatureComponent (atomOwner ⟨2631,by decide⟩) 124 (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2631_valid endpointValue2632_valid endpointPass2631_10
theorem atomReplay2631 : Numerics.SpanFeatureBounds (atomOwner ⟨2631,by decide⟩) (atomSpan ⟨2631,by decide⟩) (atomLeft ⟨2631,by decide⟩) (atomRight ⟨2631,by decide⟩) := by
  have hs : atomSpan ⟨2631,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2631,by decide⟩ = (⟨28182865787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2631,by decide⟩ = (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2631_0_0j0
  · exact n2631_0_0j1
  · exact n2631_0_0j2
  · exact n2631_0_0j3
  · exact n2631_0_0j4
  · exact n2631_0_0j5
  · exact n2631_0_0j6
  · exact n2631_0_0j7
  · exact n2631_0_0j8
  · exact n2631_0_0j9
  · exact n2631_0_0j10
private theorem n2632_0_0j0 : SpanFeatureComponent (atomOwner ⟨2632,by decide⟩) 124 (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) (⟨208768471,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2632_0_0v (by simp) n2632_0_0t0
private theorem n2632_0_0j1 : SpanFeatureComponent (atomOwner ⟨2632,by decide⟩) 124 (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) (⟨208768471,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2632_0_0v (by simp) n2632_0_0t1
private theorem n2632_0_0j2 : SpanFeatureComponent (atomOwner ⟨2632,by decide⟩) 124 (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) (⟨208768471,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2632_0_0v (by simp) n2632_0_0t2
private theorem n2632_0_0j3 : SpanFeatureComponent (atomOwner ⟨2632,by decide⟩) 124 (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) (⟨208768471,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2632_0_0v (by simp) n2632_0_0t3
private theorem n2632_0_0j5 : SpanFeatureComponent (atomOwner ⟨2632,by decide⟩) 124 (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) (⟨208768471,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2632_0_0v (by simp) n2632_0_0t5
private theorem n2632_0_0j6 : SpanFeatureComponent (atomOwner ⟨2632,by decide⟩) 124 (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) (⟨208768471,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2632_0_0v (fun _ => activeSpan124) n2632_0_0t6
private theorem n2632_0_0j7 : SpanFeatureComponent (atomOwner ⟨2632,by decide⟩) 124 (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) (⟨208768471,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2632_0_0v (by simp) n2632_0_0t7
private theorem n2632_0_0j8 : SpanFeatureComponent (atomOwner ⟨2632,by decide⟩) 124 (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) (⟨208768471,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2632_0_0v (by simp) n2632_0_0t8
private theorem n2632_0_0j9 : SpanFeatureComponent (atomOwner ⟨2632,by decide⟩) 124 (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) (⟨208768471,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2632_0_0v (by simp) n2632_0_0t9
private theorem n2632_0_0j4 : SpanFeatureComponent (atomOwner ⟨2632,by decide⟩) 124 (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) (⟨208768471,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2632_valid endpointValue2633_valid endpointPass2632_4
private theorem n2632_0_0j10 : SpanFeatureComponent (atomOwner ⟨2632,by decide⟩) 124 (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) (⟨208768471,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2632_valid endpointValue2633_valid endpointPass2632_10
theorem atomReplay2632 : Numerics.SpanFeatureBounds (atomOwner ⟨2632,by decide⟩) (atomSpan ⟨2632,by decide⟩) (atomLeft ⟨2632,by decide⟩) (atomRight ⟨2632,by decide⟩) := by
  have hs : atomSpan ⟨2632,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2632,by decide⟩ = (⟨3522913073,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2632,by decide⟩ = (⟨208768471,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2632_0_0j0
  · exact n2632_0_0j1
  · exact n2632_0_0j2
  · exact n2632_0_0j3
  · exact n2632_0_0j4
  · exact n2632_0_0j5
  · exact n2632_0_0j6
  · exact n2632_0_0j7
  · exact n2632_0_0j8
  · exact n2632_0_0j9
  · exact n2632_0_0j10
private theorem n2633_0_0j0 : SpanFeatureComponent (atomOwner ⟨2633,by decide⟩) 124 (⟨208768471,335544320,by decide,by decide⟩ : ℚ) (⟨860113,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2633_0_0v (by simp) n2633_0_0t0
private theorem n2633_0_0j1 : SpanFeatureComponent (atomOwner ⟨2633,by decide⟩) 124 (⟨208768471,335544320,by decide,by decide⟩ : ℚ) (⟨860113,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2633_0_0v (by simp) n2633_0_0t1
private theorem n2633_0_0j2 : SpanFeatureComponent (atomOwner ⟨2633,by decide⟩) 124 (⟨208768471,335544320,by decide,by decide⟩ : ℚ) (⟨860113,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2633_0_0v (by simp) n2633_0_0t2
private theorem n2633_0_0j3 : SpanFeatureComponent (atomOwner ⟨2633,by decide⟩) 124 (⟨208768471,335544320,by decide,by decide⟩ : ℚ) (⟨860113,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2633_0_0v (by simp) n2633_0_0t3
private theorem n2633_0_0j5 : SpanFeatureComponent (atomOwner ⟨2633,by decide⟩) 124 (⟨208768471,335544320,by decide,by decide⟩ : ℚ) (⟨860113,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2633_0_0v (by simp) n2633_0_0t5
private theorem n2633_0_0j6 : SpanFeatureComponent (atomOwner ⟨2633,by decide⟩) 124 (⟨208768471,335544320,by decide,by decide⟩ : ℚ) (⟨860113,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2633_0_0v (fun _ => activeSpan124) n2633_0_0t6
private theorem n2633_0_0j7 : SpanFeatureComponent (atomOwner ⟨2633,by decide⟩) 124 (⟨208768471,335544320,by decide,by decide⟩ : ℚ) (⟨860113,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2633_0_0v (by simp) n2633_0_0t7
private theorem n2633_0_0j8 : SpanFeatureComponent (atomOwner ⟨2633,by decide⟩) 124 (⟨208768471,335544320,by decide,by decide⟩ : ℚ) (⟨860113,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2633_0_0v (by simp) n2633_0_0t8
private theorem n2633_0_0j9 : SpanFeatureComponent (atomOwner ⟨2633,by decide⟩) 124 (⟨208768471,335544320,by decide,by decide⟩ : ℚ) (⟨860113,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2633_0_0v (by simp) n2633_0_0t9
private theorem n2633_0_0j4 : SpanFeatureComponent (atomOwner ⟨2633,by decide⟩) 124 (⟨208768471,335544320,by decide,by decide⟩ : ℚ) (⟨860113,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2633_valid endpointValue2634_valid endpointPass2633_4
private theorem n2633_0_0j10 : SpanFeatureComponent (atomOwner ⟨2633,by decide⟩) 124 (⟨208768471,335544320,by decide,by decide⟩ : ℚ) (⟨860113,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2633_valid endpointValue2634_valid endpointPass2633_10
theorem atomReplay2633 : Numerics.SpanFeatureBounds (atomOwner ⟨2633,by decide⟩) (atomSpan ⟨2633,by decide⟩) (atomLeft ⟨2633,by decide⟩) (atomRight ⟨2633,by decide⟩) := by
  have hs : atomSpan ⟨2633,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2633,by decide⟩ = (⟨208768471,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2633,by decide⟩ = (⟨860113,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2633_0_0j0
  · exact n2633_0_0j1
  · exact n2633_0_0j2
  · exact n2633_0_0j3
  · exact n2633_0_0j4
  · exact n2633_0_0j5
  · exact n2633_0_0j6
  · exact n2633_0_0j7
  · exact n2633_0_0j8
  · exact n2633_0_0j9
  · exact n2633_0_0j10
private theorem n2634_0_0j0 : SpanFeatureComponent (atomOwner ⟨2634,by decide⟩) 124 (⟨860113,1382400,by decide,by decide⟩ : ℚ) (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2634_0_0v (by simp) n2634_0_0t0
private theorem n2634_0_0j1 : SpanFeatureComponent (atomOwner ⟨2634,by decide⟩) 124 (⟨860113,1382400,by decide,by decide⟩ : ℚ) (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2634_0_0v (by simp) n2634_0_0t1
private theorem n2634_0_0j2 : SpanFeatureComponent (atomOwner ⟨2634,by decide⟩) 124 (⟨860113,1382400,by decide,by decide⟩ : ℚ) (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2634_0_0v (by simp) n2634_0_0t2
private theorem n2634_0_0j3 : SpanFeatureComponent (atomOwner ⟨2634,by decide⟩) 124 (⟨860113,1382400,by decide,by decide⟩ : ℚ) (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2634_0_0v (by simp) n2634_0_0t3
private theorem n2634_0_0j5 : SpanFeatureComponent (atomOwner ⟨2634,by decide⟩) 124 (⟨860113,1382400,by decide,by decide⟩ : ℚ) (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2634_0_0v (by simp) n2634_0_0t5
private theorem n2634_0_0j6 : SpanFeatureComponent (atomOwner ⟨2634,by decide⟩) 124 (⟨860113,1382400,by decide,by decide⟩ : ℚ) (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2634_0_0v (fun _ => activeSpan124) n2634_0_0t6
private theorem n2634_0_0j7 : SpanFeatureComponent (atomOwner ⟨2634,by decide⟩) 124 (⟨860113,1382400,by decide,by decide⟩ : ℚ) (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2634_0_0v (by simp) n2634_0_0t7
private theorem n2634_0_0j8 : SpanFeatureComponent (atomOwner ⟨2634,by decide⟩) 124 (⟨860113,1382400,by decide,by decide⟩ : ℚ) (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2634_0_0v (by simp) n2634_0_0t8
private theorem n2634_0_0j9 : SpanFeatureComponent (atomOwner ⟨2634,by decide⟩) 124 (⟨860113,1382400,by decide,by decide⟩ : ℚ) (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2634_0_0v (by simp) n2634_0_0t9
private theorem n2634_0_0j4 : SpanFeatureComponent (atomOwner ⟨2634,by decide⟩) 124 (⟨860113,1382400,by decide,by decide⟩ : ℚ) (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2634_valid endpointValue2635_valid endpointPass2634_4
private theorem n2634_0_0j10 : SpanFeatureComponent (atomOwner ⟨2634,by decide⟩) 124 (⟨860113,1382400,by decide,by decide⟩ : ℚ) (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2634_valid endpointValue2635_valid endpointPass2634_10
theorem atomReplay2634 : Numerics.SpanFeatureBounds (atomOwner ⟨2634,by decide⟩) (atomSpan ⟨2634,by decide⟩) (atomLeft ⟨2634,by decide⟩) (atomRight ⟨2634,by decide⟩) := by
  have hs : atomSpan ⟨2634,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2634,by decide⟩ = (⟨860113,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2634,by decide⟩ = (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2634_0_0j0
  · exact n2634_0_0j1
  · exact n2634_0_0j2
  · exact n2634_0_0j3
  · exact n2634_0_0j4
  · exact n2634_0_0j5
  · exact n2634_0_0j6
  · exact n2634_0_0j7
  · exact n2634_0_0j8
  · exact n2634_0_0j9
  · exact n2634_0_0j10
private theorem n2635_0_0j0 : SpanFeatureComponent (atomOwner ⟨2635,by decide⟩) 124 (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) (⟨130486397,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2635_0_0v (by simp) n2635_0_0t0
private theorem n2635_0_0j1 : SpanFeatureComponent (atomOwner ⟨2635,by decide⟩) 124 (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) (⟨130486397,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2635_0_0v (by simp) n2635_0_0t1
private theorem n2635_0_0j2 : SpanFeatureComponent (atomOwner ⟨2635,by decide⟩) 124 (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) (⟨130486397,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2635_0_0v (by simp) n2635_0_0t2
private theorem n2635_0_0j3 : SpanFeatureComponent (atomOwner ⟨2635,by decide⟩) 124 (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) (⟨130486397,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2635_0_0v (by simp) n2635_0_0t3
private theorem n2635_0_0j5 : SpanFeatureComponent (atomOwner ⟨2635,by decide⟩) 124 (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) (⟨130486397,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2635_0_0v (by simp) n2635_0_0t5
private theorem n2635_0_0j6 : SpanFeatureComponent (atomOwner ⟨2635,by decide⟩) 124 (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) (⟨130486397,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2635_0_0v (fun _ => activeSpan124) n2635_0_0t6
private theorem n2635_0_0j7 : SpanFeatureComponent (atomOwner ⟨2635,by decide⟩) 124 (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) (⟨130486397,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2635_0_0v (by simp) n2635_0_0t7
private theorem n2635_0_0j8 : SpanFeatureComponent (atomOwner ⟨2635,by decide⟩) 124 (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) (⟨130486397,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2635_0_0v (by simp) n2635_0_0t8
private theorem n2635_0_0j9 : SpanFeatureComponent (atomOwner ⟨2635,by decide⟩) 124 (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) (⟨130486397,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2635_0_0v (by simp) n2635_0_0t9
private theorem n2635_0_0j4 : SpanFeatureComponent (atomOwner ⟨2635,by decide⟩) 124 (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) (⟨130486397,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2635_valid endpointValue2636_valid endpointPass2635_4
private theorem n2635_0_0j10 : SpanFeatureComponent (atomOwner ⟨2635,by decide⟩) 124 (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) (⟨130486397,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2635_valid endpointValue2636_valid endpointPass2635_10
theorem atomReplay2635 : Numerics.SpanFeatureBounds (atomOwner ⟨2635,by decide⟩) (atomSpan ⟨2635,by decide⟩) (atomLeft ⟨2635,by decide⟩) (atomRight ⟨2635,by decide⟩) := by
  have hs : atomSpan ⟨2635,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2635,by decide⟩ = (⟨1127384887,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2635,by decide⟩ = (⟨130486397,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2635_0_0j0
  · exact n2635_0_0j1
  · exact n2635_0_0j2
  · exact n2635_0_0j3
  · exact n2635_0_0j4
  · exact n2635_0_0j5
  · exact n2635_0_0j6
  · exact n2635_0_0j7
  · exact n2635_0_0j8
  · exact n2635_0_0j9
  · exact n2635_0_0j10
private theorem n2636_0_0j0 : SpanFeatureComponent (atomOwner ⟨2636,by decide⟩) 124 (⟨130486397,209715200,by decide,by decide⟩ : ℚ) (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2636_0_0v (by simp) n2636_0_0t0
private theorem n2636_0_0j1 : SpanFeatureComponent (atomOwner ⟨2636,by decide⟩) 124 (⟨130486397,209715200,by decide,by decide⟩ : ℚ) (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2636_0_0v (by simp) n2636_0_0t1
private theorem n2636_0_0j2 : SpanFeatureComponent (atomOwner ⟨2636,by decide⟩) 124 (⟨130486397,209715200,by decide,by decide⟩ : ℚ) (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2636_0_0v (by simp) n2636_0_0t2
private theorem n2636_0_0j3 : SpanFeatureComponent (atomOwner ⟨2636,by decide⟩) 124 (⟨130486397,209715200,by decide,by decide⟩ : ℚ) (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2636_0_0v (by simp) n2636_0_0t3
private theorem n2636_0_0j5 : SpanFeatureComponent (atomOwner ⟨2636,by decide⟩) 124 (⟨130486397,209715200,by decide,by decide⟩ : ℚ) (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2636_0_0v (by simp) n2636_0_0t5
private theorem n2636_0_0j6 : SpanFeatureComponent (atomOwner ⟨2636,by decide⟩) 124 (⟨130486397,209715200,by decide,by decide⟩ : ℚ) (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2636_0_0v (fun _ => activeSpan124) n2636_0_0t6
private theorem n2636_0_0j7 : SpanFeatureComponent (atomOwner ⟨2636,by decide⟩) 124 (⟨130486397,209715200,by decide,by decide⟩ : ℚ) (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2636_0_0v (by simp) n2636_0_0t7
private theorem n2636_0_0j8 : SpanFeatureComponent (atomOwner ⟨2636,by decide⟩) 124 (⟨130486397,209715200,by decide,by decide⟩ : ℚ) (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2636_0_0v (by simp) n2636_0_0t8
private theorem n2636_0_0j9 : SpanFeatureComponent (atomOwner ⟨2636,by decide⟩) 124 (⟨130486397,209715200,by decide,by decide⟩ : ℚ) (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2636_0_0v (by simp) n2636_0_0t9
private theorem n2636_0_0j4 : SpanFeatureComponent (atomOwner ⟨2636,by decide⟩) 124 (⟨130486397,209715200,by decide,by decide⟩ : ℚ) (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2636_valid endpointValue2637_valid endpointPass2636_4
private theorem n2636_0_0j10 : SpanFeatureComponent (atomOwner ⟨2636,by decide⟩) 124 (⟨130486397,209715200,by decide,by decide⟩ : ℚ) (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2636_valid endpointValue2637_valid endpointPass2636_10
theorem atomReplay2636 : Numerics.SpanFeatureBounds (atomOwner ⟨2636,by decide⟩) (atomSpan ⟨2636,by decide⟩) (atomLeft ⟨2636,by decide⟩) (atomRight ⟨2636,by decide⟩) := by
  have hs : atomSpan ⟨2636,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2636,by decide⟩ = (⟨130486397,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2636,by decide⟩ = (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2636_0_0j0
  · exact n2636_0_0j1
  · exact n2636_0_0j2
  · exact n2636_0_0j3
  · exact n2636_0_0j4
  · exact n2636_0_0j5
  · exact n2636_0_0j6
  · exact n2636_0_0j7
  · exact n2636_0_0j8
  · exact n2636_0_0j9
  · exact n2636_0_0j10
private theorem n2637_0_0j0 : SpanFeatureComponent (atomOwner ⟨2637,by decide⟩) 124 (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) (⟨88081067,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2637_0_0v (by simp) n2637_0_0t0
private theorem n2637_0_0j1 : SpanFeatureComponent (atomOwner ⟨2637,by decide⟩) 124 (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) (⟨88081067,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2637_0_0v (by simp) n2637_0_0t1
private theorem n2637_0_0j2 : SpanFeatureComponent (atomOwner ⟨2637,by decide⟩) 124 (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) (⟨88081067,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2637_0_0v (by simp) n2637_0_0t2
private theorem n2637_0_0j3 : SpanFeatureComponent (atomOwner ⟨2637,by decide⟩) 124 (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) (⟨88081067,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2637_0_0v (by simp) n2637_0_0t3
private theorem n2637_0_0j5 : SpanFeatureComponent (atomOwner ⟨2637,by decide⟩) 124 (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) (⟨88081067,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2637_0_0v (by simp) n2637_0_0t5
private theorem n2637_0_0j6 : SpanFeatureComponent (atomOwner ⟨2637,by decide⟩) 124 (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) (⟨88081067,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2637_0_0v (fun _ => activeSpan124) n2637_0_0t6
private theorem n2637_0_0j7 : SpanFeatureComponent (atomOwner ⟨2637,by decide⟩) 124 (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) (⟨88081067,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2637_0_0v (by simp) n2637_0_0t7
private theorem n2637_0_0j8 : SpanFeatureComponent (atomOwner ⟨2637,by decide⟩) 124 (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) (⟨88081067,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2637_0_0v (by simp) n2637_0_0t8
private theorem n2637_0_0j9 : SpanFeatureComponent (atomOwner ⟨2637,by decide⟩) 124 (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) (⟨88081067,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2637_0_0v (by simp) n2637_0_0t9
private theorem n2637_0_0j4 : SpanFeatureComponent (atomOwner ⟨2637,by decide⟩) 124 (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) (⟨88081067,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2637_valid endpointValue2638_valid endpointPass2637_4
private theorem n2637_0_0j10 : SpanFeatureComponent (atomOwner ⟨2637,by decide⟩) 124 (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) (⟨88081067,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2637_valid endpointValue2638_valid endpointPass2637_10
theorem atomReplay2637 : Numerics.SpanFeatureBounds (atomOwner ⟨2637,by decide⟩) (atomSpan ⟨2637,by decide⟩) (atomLeft ⟨2637,by decide⟩) (atomRight ⟨2637,by decide⟩) := by
  have hs : atomSpan ⟨2637,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2637,by decide⟩ = (⟨28185501509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2637,by decide⟩ = (⟨88081067,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2637_0_0j0
  · exact n2637_0_0j1
  · exact n2637_0_0j2
  · exact n2637_0_0j3
  · exact n2637_0_0j4
  · exact n2637_0_0j5
  · exact n2637_0_0j6
  · exact n2637_0_0j7
  · exact n2637_0_0j8
  · exact n2637_0_0j9
  · exact n2637_0_0j10
private theorem n2638_0_0j0 : SpanFeatureComponent (atomOwner ⟨2638,by decide⟩) 124 (⟨88081067,141557760,by decide,by decide⟩ : ℚ) (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2638_0_0v (by simp) n2638_0_0t0
private theorem n2638_0_0j1 : SpanFeatureComponent (atomOwner ⟨2638,by decide⟩) 124 (⟨88081067,141557760,by decide,by decide⟩ : ℚ) (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2638_0_0v (by simp) n2638_0_0t1
private theorem n2638_0_0j2 : SpanFeatureComponent (atomOwner ⟨2638,by decide⟩) 124 (⟨88081067,141557760,by decide,by decide⟩ : ℚ) (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2638_0_0v (by simp) n2638_0_0t2
private theorem n2638_0_0j3 : SpanFeatureComponent (atomOwner ⟨2638,by decide⟩) 124 (⟨88081067,141557760,by decide,by decide⟩ : ℚ) (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2638_0_0v (by simp) n2638_0_0t3
private theorem n2638_0_0j5 : SpanFeatureComponent (atomOwner ⟨2638,by decide⟩) 124 (⟨88081067,141557760,by decide,by decide⟩ : ℚ) (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2638_0_0v (by simp) n2638_0_0t5
private theorem n2638_0_0j6 : SpanFeatureComponent (atomOwner ⟨2638,by decide⟩) 124 (⟨88081067,141557760,by decide,by decide⟩ : ℚ) (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2638_0_0v (fun _ => activeSpan124) n2638_0_0t6
private theorem n2638_0_0j7 : SpanFeatureComponent (atomOwner ⟨2638,by decide⟩) 124 (⟨88081067,141557760,by decide,by decide⟩ : ℚ) (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2638_0_0v (by simp) n2638_0_0t7
private theorem n2638_0_0j8 : SpanFeatureComponent (atomOwner ⟨2638,by decide⟩) 124 (⟨88081067,141557760,by decide,by decide⟩ : ℚ) (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2638_0_0v (by simp) n2638_0_0t8
private theorem n2638_0_0j9 : SpanFeatureComponent (atomOwner ⟨2638,by decide⟩) 124 (⟨88081067,141557760,by decide,by decide⟩ : ℚ) (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2638_0_0v (by simp) n2638_0_0t9
private theorem n2638_0_0j4 : SpanFeatureComponent (atomOwner ⟨2638,by decide⟩) 124 (⟨88081067,141557760,by decide,by decide⟩ : ℚ) (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2638_valid endpointValue2639_valid endpointPass2638_4
private theorem n2638_0_0j10 : SpanFeatureComponent (atomOwner ⟨2638,by decide⟩) 124 (⟨88081067,141557760,by decide,by decide⟩ : ℚ) (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2638_valid endpointValue2639_valid endpointPass2638_10
theorem atomReplay2638 : Numerics.SpanFeatureBounds (atomOwner ⟨2638,by decide⟩) (atomSpan ⟨2638,by decide⟩) (atomLeft ⟨2638,by decide⟩) (atomRight ⟨2638,by decide⟩) := by
  have hs : atomSpan ⟨2638,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2638,by decide⟩ = (⟨88081067,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2638,by decide⟩ = (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2638_0_0j0
  · exact n2638_0_0j1
  · exact n2638_0_0j2
  · exact n2638_0_0j3
  · exact n2638_0_0j4
  · exact n2638_0_0j5
  · exact n2638_0_0j6
  · exact n2638_0_0j7
  · exact n2638_0_0j8
  · exact n2638_0_0j9
  · exact n2638_0_0j10
private theorem n2639_0_0j0 : SpanFeatureComponent (atomOwner ⟨2639,by decide⟩) 124 (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) (⟨140934109,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2639_0_0v (by simp) n2639_0_0t0
private theorem n2639_0_0j1 : SpanFeatureComponent (atomOwner ⟨2639,by decide⟩) 124 (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) (⟨140934109,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2639_0_0v (by simp) n2639_0_0t1
private theorem n2639_0_0j2 : SpanFeatureComponent (atomOwner ⟨2639,by decide⟩) 124 (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) (⟨140934109,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2639_0_0v (by simp) n2639_0_0t2
private theorem n2639_0_0j3 : SpanFeatureComponent (atomOwner ⟨2639,by decide⟩) 124 (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) (⟨140934109,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2639_0_0v (by simp) n2639_0_0t3
private theorem n2639_0_0j5 : SpanFeatureComponent (atomOwner ⟨2639,by decide⟩) 124 (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) (⟨140934109,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2639_0_0v (by simp) n2639_0_0t5
private theorem n2639_0_0j6 : SpanFeatureComponent (atomOwner ⟨2639,by decide⟩) 124 (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) (⟨140934109,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2639_0_0v (fun _ => activeSpan124) n2639_0_0t6
private theorem n2639_0_0j7 : SpanFeatureComponent (atomOwner ⟨2639,by decide⟩) 124 (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) (⟨140934109,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2639_0_0v (by simp) n2639_0_0t7
private theorem n2639_0_0j8 : SpanFeatureComponent (atomOwner ⟨2639,by decide⟩) 124 (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) (⟨140934109,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2639_0_0v (by simp) n2639_0_0t8
private theorem n2639_0_0j9 : SpanFeatureComponent (atomOwner ⟨2639,by decide⟩) 124 (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) (⟨140934109,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2639_0_0v (by simp) n2639_0_0t9
private theorem n2639_0_0j4 : SpanFeatureComponent (atomOwner ⟨2639,by decide⟩) 124 (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) (⟨140934109,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2639_valid endpointValue2640_valid endpointPass2639_4
private theorem n2639_0_0j10 : SpanFeatureComponent (atomOwner ⟨2639,by decide⟩) 124 (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) (⟨140934109,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2639_valid endpointValue2640_valid endpointPass2639_10
theorem atomReplay2639 : Numerics.SpanFeatureBounds (atomOwner ⟨2639,by decide⟩) (atomSpan ⟨2639,by decide⟩) (atomLeft ⟨2639,by decide⟩) (atomRight ⟨2639,by decide⟩) := by
  have hs : atomSpan ⟨2639,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2639,by decide⟩ = (⟨1043940057,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2639,by decide⟩ = (⟨140934109,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2639_0_0j0
  · exact n2639_0_0j1
  · exact n2639_0_0j2
  · exact n2639_0_0j3
  · exact n2639_0_0j4
  · exact n2639_0_0j5
  · exact n2639_0_0j6
  · exact n2639_0_0j7
  · exact n2639_0_0j8
  · exact n2639_0_0j9
  · exact n2639_0_0j10
private theorem n2640_0_0j0 : SpanFeatureComponent (atomOwner ⟨2640,by decide⟩) 124 (⟨140934109,226492416,by decide,by decide⟩ : ℚ) (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2640_0_0v (by simp) n2640_0_0t0
private theorem n2640_0_0j1 : SpanFeatureComponent (atomOwner ⟨2640,by decide⟩) 124 (⟨140934109,226492416,by decide,by decide⟩ : ℚ) (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2640_0_0v (by simp) n2640_0_0t1
private theorem n2640_0_0j2 : SpanFeatureComponent (atomOwner ⟨2640,by decide⟩) 124 (⟨140934109,226492416,by decide,by decide⟩ : ℚ) (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2640_0_0v (by simp) n2640_0_0t2
private theorem n2640_0_0j3 : SpanFeatureComponent (atomOwner ⟨2640,by decide⟩) 124 (⟨140934109,226492416,by decide,by decide⟩ : ℚ) (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2640_0_0v (by simp) n2640_0_0t3
private theorem n2640_0_0j5 : SpanFeatureComponent (atomOwner ⟨2640,by decide⟩) 124 (⟨140934109,226492416,by decide,by decide⟩ : ℚ) (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2640_0_0v (by simp) n2640_0_0t5
private theorem n2640_0_0j6 : SpanFeatureComponent (atomOwner ⟨2640,by decide⟩) 124 (⟨140934109,226492416,by decide,by decide⟩ : ℚ) (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2640_0_0v (fun _ => activeSpan124) n2640_0_0t6
private theorem n2640_0_0j7 : SpanFeatureComponent (atomOwner ⟨2640,by decide⟩) 124 (⟨140934109,226492416,by decide,by decide⟩ : ℚ) (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2640_0_0v (by simp) n2640_0_0t7
private theorem n2640_0_0j8 : SpanFeatureComponent (atomOwner ⟨2640,by decide⟩) 124 (⟨140934109,226492416,by decide,by decide⟩ : ℚ) (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2640_0_0v (by simp) n2640_0_0t8
private theorem n2640_0_0j9 : SpanFeatureComponent (atomOwner ⟨2640,by decide⟩) 124 (⟨140934109,226492416,by decide,by decide⟩ : ℚ) (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2640_0_0v (by simp) n2640_0_0t9
private theorem n2640_0_0j4 : SpanFeatureComponent (atomOwner ⟨2640,by decide⟩) 124 (⟨140934109,226492416,by decide,by decide⟩ : ℚ) (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2640_valid endpointValue2641_valid endpointPass2640_4
private theorem n2640_0_0j10 : SpanFeatureComponent (atomOwner ⟨2640,by decide⟩) 124 (⟨140934109,226492416,by decide,by decide⟩ : ℚ) (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2640_valid endpointValue2641_valid endpointPass2640_10
theorem atomReplay2640 : Numerics.SpanFeatureBounds (atomOwner ⟨2640,by decide⟩) (atomSpan ⟨2640,by decide⟩) (atomLeft ⟨2640,by decide⟩) (atomRight ⟨2640,by decide⟩) := by
  have hs : atomSpan ⟨2640,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2640,by decide⟩ = (⟨140934109,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2640,by decide⟩ = (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2640_0_0j0
  · exact n2640_0_0j1
  · exact n2640_0_0j2
  · exact n2640_0_0j3
  · exact n2640_0_0j4
  · exact n2640_0_0j5
  · exact n2640_0_0j6
  · exact n2640_0_0j7
  · exact n2640_0_0j8
  · exact n2640_0_0j9
  · exact n2640_0_0j10
private theorem n2641_0_0j0 : SpanFeatureComponent (atomOwner ⟨2641,by decide⟩) 124 (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) (⟨2039041,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2641_0_0v (by simp) n2641_0_0t0
private theorem n2641_0_0j1 : SpanFeatureComponent (atomOwner ⟨2641,by decide⟩) 124 (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) (⟨2039041,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2641_0_0v (by simp) n2641_0_0t1
private theorem n2641_0_0j2 : SpanFeatureComponent (atomOwner ⟨2641,by decide⟩) 124 (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) (⟨2039041,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2641_0_0v (by simp) n2641_0_0t2
private theorem n2641_0_0j3 : SpanFeatureComponent (atomOwner ⟨2641,by decide⟩) 124 (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) (⟨2039041,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2641_0_0v (by simp) n2641_0_0t3
private theorem n2641_0_0j5 : SpanFeatureComponent (atomOwner ⟨2641,by decide⟩) 124 (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) (⟨2039041,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2641_0_0v (by simp) n2641_0_0t5
private theorem n2641_0_0j6 : SpanFeatureComponent (atomOwner ⟨2641,by decide⟩) 124 (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) (⟨2039041,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2641_0_0v (fun _ => activeSpan124) n2641_0_0t6
private theorem n2641_0_0j7 : SpanFeatureComponent (atomOwner ⟨2641,by decide⟩) 124 (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) (⟨2039041,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2641_0_0v (by simp) n2641_0_0t7
private theorem n2641_0_0j8 : SpanFeatureComponent (atomOwner ⟨2641,by decide⟩) 124 (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) (⟨2039041,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2641_0_0v (by simp) n2641_0_0t8
private theorem n2641_0_0j9 : SpanFeatureComponent (atomOwner ⟨2641,by decide⟩) 124 (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) (⟨2039041,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2641_0_0v (by simp) n2641_0_0t9
private theorem n2641_0_0j4 : SpanFeatureComponent (atomOwner ⟨2641,by decide⟩) 124 (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) (⟨2039041,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2641_valid endpointValue2642_valid endpointPass2641_4
private theorem n2641_0_0j10 : SpanFeatureComponent (atomOwner ⟨2641,by decide⟩) 124 (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) (⟨2039041,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2641_valid endpointValue2642_valid endpointPass2641_10
theorem atomReplay2641 : Numerics.SpanFeatureBounds (atomOwner ⟨2641,by decide⟩) (atomSpan ⟨2641,by decide⟩) (atomLeft ⟨2641,by decide⟩) (atomRight ⟨2641,by decide⟩) := by
  have hs : atomSpan ⟨2641,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2641,by decide⟩ = (⟨28187262217,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2641,by decide⟩ = (⟨2039041,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2641_0_0j0
  · exact n2641_0_0j1
  · exact n2641_0_0j2
  · exact n2641_0_0j3
  · exact n2641_0_0j4
  · exact n2641_0_0j5
  · exact n2641_0_0j6
  · exact n2641_0_0j7
  · exact n2641_0_0j8
  · exact n2641_0_0j9
  · exact n2641_0_0j10
private theorem n2642_0_0j0 : SpanFeatureComponent (atomOwner ⟨2642,by decide⟩) 124 (⟨2039041,3276800,by decide,by decide⟩ : ℚ) (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2642_0_0v (by simp) n2642_0_0t0
private theorem n2642_0_0j1 : SpanFeatureComponent (atomOwner ⟨2642,by decide⟩) 124 (⟨2039041,3276800,by decide,by decide⟩ : ℚ) (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2642_0_0v (by simp) n2642_0_0t1
private theorem n2642_0_0j2 : SpanFeatureComponent (atomOwner ⟨2642,by decide⟩) 124 (⟨2039041,3276800,by decide,by decide⟩ : ℚ) (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2642_0_0v (by simp) n2642_0_0t2
private theorem n2642_0_0j3 : SpanFeatureComponent (atomOwner ⟨2642,by decide⟩) 124 (⟨2039041,3276800,by decide,by decide⟩ : ℚ) (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2642_0_0v (by simp) n2642_0_0t3
private theorem n2642_0_0j5 : SpanFeatureComponent (atomOwner ⟨2642,by decide⟩) 124 (⟨2039041,3276800,by decide,by decide⟩ : ℚ) (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2642_0_0v (by simp) n2642_0_0t5
private theorem n2642_0_0j6 : SpanFeatureComponent (atomOwner ⟨2642,by decide⟩) 124 (⟨2039041,3276800,by decide,by decide⟩ : ℚ) (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2642_0_0v (fun _ => activeSpan124) n2642_0_0t6
private theorem n2642_0_0j7 : SpanFeatureComponent (atomOwner ⟨2642,by decide⟩) 124 (⟨2039041,3276800,by decide,by decide⟩ : ℚ) (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2642_0_0v (by simp) n2642_0_0t7
private theorem n2642_0_0j8 : SpanFeatureComponent (atomOwner ⟨2642,by decide⟩) 124 (⟨2039041,3276800,by decide,by decide⟩ : ℚ) (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2642_0_0v (by simp) n2642_0_0t8
private theorem n2642_0_0j9 : SpanFeatureComponent (atomOwner ⟨2642,by decide⟩) 124 (⟨2039041,3276800,by decide,by decide⟩ : ℚ) (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2642_0_0v (by simp) n2642_0_0t9
private theorem n2642_0_0j4 : SpanFeatureComponent (atomOwner ⟨2642,by decide⟩) 124 (⟨2039041,3276800,by decide,by decide⟩ : ℚ) (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2642_valid endpointValue2643_valid endpointPass2642_4
private theorem n2642_0_0j10 : SpanFeatureComponent (atomOwner ⟨2642,by decide⟩) 124 (⟨2039041,3276800,by decide,by decide⟩ : ℚ) (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2642_valid endpointValue2643_valid endpointPass2642_10
theorem atomReplay2642 : Numerics.SpanFeatureBounds (atomOwner ⟨2642,by decide⟩) (atomSpan ⟨2642,by decide⟩) (atomLeft ⟨2642,by decide⟩) (atomRight ⟨2642,by decide⟩) := by
  have hs : atomSpan ⟨2642,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2642,by decide⟩ = (⟨2039041,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2642,by decide⟩ = (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2642_0_0j0
  · exact n2642_0_0j1
  · exact n2642_0_0j2
  · exact n2642_0_0j3
  · exact n2642_0_0j4
  · exact n2642_0_0j5
  · exact n2642_0_0j6
  · exact n2642_0_0j7
  · exact n2642_0_0j8
  · exact n2642_0_0j9
  · exact n2642_0_0j10
private theorem n2643_0_0j0 : SpanFeatureComponent (atomOwner ⟨2643,by decide⟩) 124 (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2643_0_0v (by simp) n2643_0_0t0
private theorem n2643_0_0j1 : SpanFeatureComponent (atomOwner ⟨2643,by decide⟩) 124 (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2643_0_0v (by simp) n2643_0_0t1
private theorem n2643_0_0j2 : SpanFeatureComponent (atomOwner ⟨2643,by decide⟩) 124 (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2643_0_0v (by simp) n2643_0_0t2
private theorem n2643_0_0j3 : SpanFeatureComponent (atomOwner ⟨2643,by decide⟩) 124 (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2643_0_0v (by simp) n2643_0_0t3
private theorem n2643_0_0j5 : SpanFeatureComponent (atomOwner ⟨2643,by decide⟩) 124 (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2643_0_0v (by simp) n2643_0_0t5
private theorem n2643_0_0j6 : SpanFeatureComponent (atomOwner ⟨2643,by decide⟩) 124 (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2643_0_0v (fun _ => activeSpan124) n2643_0_0t6
private theorem n2643_0_0j7 : SpanFeatureComponent (atomOwner ⟨2643,by decide⟩) 124 (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2643_0_0v (by simp) n2643_0_0t7
private theorem n2643_0_0j8 : SpanFeatureComponent (atomOwner ⟨2643,by decide⟩) 124 (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2643_0_0v (by simp) n2643_0_0t8
private theorem n2643_0_0j9 : SpanFeatureComponent (atomOwner ⟨2643,by decide⟩) 124 (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2643_0_0v (by simp) n2643_0_0t9
private theorem n2643_0_0j4 : SpanFeatureComponent (atomOwner ⟨2643,by decide⟩) 124 (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2643_valid endpointValue2644_valid endpointPass2643_4
private theorem n2643_0_0j10 : SpanFeatureComponent (atomOwner ⟨2643,by decide⟩) 124 (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2643_valid endpointValue2644_valid endpointPass2643_10
theorem atomReplay2643 : Numerics.SpanFeatureBounds (atomOwner ⟨2643,by decide⟩) (atomSpan ⟨2643,by decide⟩) (atomLeft ⟨2643,by decide⟩) (atomRight ⟨2643,by decide⟩) := by
  have hs : atomSpan ⟨2643,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2643,by decide⟩ = (⟨5637628699,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2643,by decide⟩ = (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2643_0_0j0
  · exact n2643_0_0j1
  · exact n2643_0_0j2
  · exact n2643_0_0j3
  · exact n2643_0_0j4
  · exact n2643_0_0j5
  · exact n2643_0_0j6
  · exact n2643_0_0j7
  · exact n2643_0_0j8
  · exact n2643_0_0j9
  · exact n2643_0_0j10
private theorem n2644_0_0j0 : SpanFeatureComponent (atomOwner ⟨2644,by decide⟩) 124 (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) (⟨41761519,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2644_0_0v (by simp) n2644_0_0t0
private theorem n2644_0_0j1 : SpanFeatureComponent (atomOwner ⟨2644,by decide⟩) 124 (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) (⟨41761519,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2644_0_0v (by simp) n2644_0_0t1
private theorem n2644_0_0j2 : SpanFeatureComponent (atomOwner ⟨2644,by decide⟩) 124 (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) (⟨41761519,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2644_0_0v (by simp) n2644_0_0t2
private theorem n2644_0_0j3 : SpanFeatureComponent (atomOwner ⟨2644,by decide⟩) 124 (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) (⟨41761519,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2644_0_0v (by simp) n2644_0_0t3
private theorem n2644_0_0j5 : SpanFeatureComponent (atomOwner ⟨2644,by decide⟩) 124 (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) (⟨41761519,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2644_0_0v (by simp) n2644_0_0t5
private theorem n2644_0_0j6 : SpanFeatureComponent (atomOwner ⟨2644,by decide⟩) 124 (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) (⟨41761519,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2644_0_0v (fun _ => activeSpan124) n2644_0_0t6
private theorem n2644_0_0j7 : SpanFeatureComponent (atomOwner ⟨2644,by decide⟩) 124 (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) (⟨41761519,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2644_0_0v (by simp) n2644_0_0t7
private theorem n2644_0_0j8 : SpanFeatureComponent (atomOwner ⟨2644,by decide⟩) 124 (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) (⟨41761519,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2644_0_0v (by simp) n2644_0_0t8
private theorem n2644_0_0j9 : SpanFeatureComponent (atomOwner ⟨2644,by decide⟩) 124 (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) (⟨41761519,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2644_0_0v (by simp) n2644_0_0t9
private theorem n2644_0_0j4 : SpanFeatureComponent (atomOwner ⟨2644,by decide⟩) 124 (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) (⟨41761519,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2644_valid endpointValue2645_valid endpointPass2644_4
private theorem n2644_0_0j10 : SpanFeatureComponent (atomOwner ⟨2644,by decide⟩) 124 (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) (⟨41761519,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2644_valid endpointValue2645_valid endpointPass2644_10
theorem atomReplay2644 : Numerics.SpanFeatureBounds (atomOwner ⟨2644,by decide⟩) (atomSpan ⟨2644,by decide⟩) (atomLeft ⟨2644,by decide⟩) (atomRight ⟨2644,by decide⟩) := by
  have hs : atomSpan ⟨2644,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2644,by decide⟩ = (⟨3523573043,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2644,by decide⟩ = (⟨41761519,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2644_0_0j0
  · exact n2644_0_0j1
  · exact n2644_0_0j2
  · exact n2644_0_0j3
  · exact n2644_0_0j4
  · exact n2644_0_0j5
  · exact n2644_0_0j6
  · exact n2644_0_0j7
  · exact n2644_0_0j8
  · exact n2644_0_0j9
  · exact n2644_0_0j10
private theorem n2645_0_0j0 : SpanFeatureComponent (atomOwner ⟨2645,by decide⟩) 124 (⟨41761519,67108864,by decide,by decide⟩ : ℚ) (⟨440460413,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2645_0_0v (by simp) n2645_0_0t0
private theorem n2645_0_0j1 : SpanFeatureComponent (atomOwner ⟨2645,by decide⟩) 124 (⟨41761519,67108864,by decide,by decide⟩ : ℚ) (⟨440460413,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2645_0_0v (by simp) n2645_0_0t1
private theorem n2645_0_0j2 : SpanFeatureComponent (atomOwner ⟨2645,by decide⟩) 124 (⟨41761519,67108864,by decide,by decide⟩ : ℚ) (⟨440460413,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2645_0_0v (by simp) n2645_0_0t2
private theorem n2645_0_0j3 : SpanFeatureComponent (atomOwner ⟨2645,by decide⟩) 124 (⟨41761519,67108864,by decide,by decide⟩ : ℚ) (⟨440460413,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2645_0_0v (by simp) n2645_0_0t3
private theorem n2645_0_0j5 : SpanFeatureComponent (atomOwner ⟨2645,by decide⟩) 124 (⟨41761519,67108864,by decide,by decide⟩ : ℚ) (⟨440460413,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2645_0_0v (by simp) n2645_0_0t5
private theorem n2645_0_0j6 : SpanFeatureComponent (atomOwner ⟨2645,by decide⟩) 124 (⟨41761519,67108864,by decide,by decide⟩ : ℚ) (⟨440460413,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2645_0_0v (fun _ => activeSpan124) n2645_0_0t6
private theorem n2645_0_0j7 : SpanFeatureComponent (atomOwner ⟨2645,by decide⟩) 124 (⟨41761519,67108864,by decide,by decide⟩ : ℚ) (⟨440460413,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2645_0_0v (by simp) n2645_0_0t7
private theorem n2645_0_0j8 : SpanFeatureComponent (atomOwner ⟨2645,by decide⟩) 124 (⟨41761519,67108864,by decide,by decide⟩ : ℚ) (⟨440460413,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2645_0_0v (by simp) n2645_0_0t8
private theorem n2645_0_0j9 : SpanFeatureComponent (atomOwner ⟨2645,by decide⟩) 124 (⟨41761519,67108864,by decide,by decide⟩ : ℚ) (⟨440460413,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2645_0_0v (by simp) n2645_0_0t9
private theorem n2645_0_0j4 : SpanFeatureComponent (atomOwner ⟨2645,by decide⟩) 124 (⟨41761519,67108864,by decide,by decide⟩ : ℚ) (⟨440460413,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2645_valid endpointValue2646_valid endpointPass2645_4
private theorem n2645_0_0j10 : SpanFeatureComponent (atomOwner ⟨2645,by decide⟩) 124 (⟨41761519,67108864,by decide,by decide⟩ : ℚ) (⟨440460413,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2645_valid endpointValue2646_valid endpointPass2645_10
theorem atomReplay2645 : Numerics.SpanFeatureBounds (atomOwner ⟨2645,by decide⟩) (atomSpan ⟨2645,by decide⟩) (atomLeft ⟨2645,by decide⟩) (atomRight ⟨2645,by decide⟩) := by
  have hs : atomSpan ⟨2645,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2645,by decide⟩ = (⟨41761519,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2645,by decide⟩ = (⟨440460413,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2645_0_0j0
  · exact n2645_0_0j1
  · exact n2645_0_0j2
  · exact n2645_0_0j3
  · exact n2645_0_0j4
  · exact n2645_0_0j5
  · exact n2645_0_0j6
  · exact n2645_0_0j7
  · exact n2645_0_0j8
  · exact n2645_0_0j9
  · exact n2645_0_0j10
private theorem n2646_0_0j0 : SpanFeatureComponent (atomOwner ⟨2646,by decide⟩) 124 (⟨440460413,707788800,by decide,by decide⟩ : ℚ) (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2646_0_0v (by simp) n2646_0_0t0
private theorem n2646_0_0j1 : SpanFeatureComponent (atomOwner ⟨2646,by decide⟩) 124 (⟨440460413,707788800,by decide,by decide⟩ : ℚ) (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2646_0_0v (by simp) n2646_0_0t1
private theorem n2646_0_0j2 : SpanFeatureComponent (atomOwner ⟨2646,by decide⟩) 124 (⟨440460413,707788800,by decide,by decide⟩ : ℚ) (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2646_0_0v (by simp) n2646_0_0t2
private theorem n2646_0_0j3 : SpanFeatureComponent (atomOwner ⟨2646,by decide⟩) 124 (⟨440460413,707788800,by decide,by decide⟩ : ℚ) (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2646_0_0v (by simp) n2646_0_0t3
private theorem n2646_0_0j5 : SpanFeatureComponent (atomOwner ⟨2646,by decide⟩) 124 (⟨440460413,707788800,by decide,by decide⟩ : ℚ) (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2646_0_0v (by simp) n2646_0_0t5
private theorem n2646_0_0j6 : SpanFeatureComponent (atomOwner ⟨2646,by decide⟩) 124 (⟨440460413,707788800,by decide,by decide⟩ : ℚ) (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2646_0_0v (fun _ => activeSpan124) n2646_0_0t6
private theorem n2646_0_0j7 : SpanFeatureComponent (atomOwner ⟨2646,by decide⟩) 124 (⟨440460413,707788800,by decide,by decide⟩ : ℚ) (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2646_0_0v (by simp) n2646_0_0t7
private theorem n2646_0_0j8 : SpanFeatureComponent (atomOwner ⟨2646,by decide⟩) 124 (⟨440460413,707788800,by decide,by decide⟩ : ℚ) (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2646_0_0v (by simp) n2646_0_0t8
private theorem n2646_0_0j9 : SpanFeatureComponent (atomOwner ⟨2646,by decide⟩) 124 (⟨440460413,707788800,by decide,by decide⟩ : ℚ) (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2646_0_0v (by simp) n2646_0_0t9
private theorem n2646_0_0j4 : SpanFeatureComponent (atomOwner ⟨2646,by decide⟩) 124 (⟨440460413,707788800,by decide,by decide⟩ : ℚ) (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2646_valid endpointValue2647_valid endpointPass2646_4
private theorem n2646_0_0j10 : SpanFeatureComponent (atomOwner ⟨2646,by decide⟩) 124 (⟨440460413,707788800,by decide,by decide⟩ : ℚ) (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2646_valid endpointValue2647_valid endpointPass2646_10
theorem atomReplay2646 : Numerics.SpanFeatureBounds (atomOwner ⟨2646,by decide⟩) (atomSpan ⟨2646,by decide⟩) (atomLeft ⟨2646,by decide⟩) (atomRight ⟨2646,by decide⟩) := by
  have hs : atomSpan ⟨2646,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2646,by decide⟩ = (⟨440460413,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2646,by decide⟩ = (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2646_0_0j0
  · exact n2646_0_0j1
  · exact n2646_0_0j2
  · exact n2646_0_0j3
  · exact n2646_0_0j4
  · exact n2646_0_0j5
  · exact n2646_0_0j6
  · exact n2646_0_0j7
  · exact n2646_0_0j8
  · exact n2646_0_0j9
  · exact n2646_0_0j10
private theorem n2647_0_0j0 : SpanFeatureComponent (atomOwner ⟨2647,by decide⟩) 124 (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) (⟨5220435,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2647_0_0v (by simp) n2647_0_0t0
private theorem n2647_0_0j1 : SpanFeatureComponent (atomOwner ⟨2647,by decide⟩) 124 (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) (⟨5220435,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2647_0_0v (by simp) n2647_0_0t1
private theorem n2647_0_0j2 : SpanFeatureComponent (atomOwner ⟨2647,by decide⟩) 124 (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) (⟨5220435,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2647_0_0v (by simp) n2647_0_0t2
private theorem n2647_0_0j3 : SpanFeatureComponent (atomOwner ⟨2647,by decide⟩) 124 (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) (⟨5220435,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2647_0_0v (by simp) n2647_0_0t3
private theorem n2647_0_0j5 : SpanFeatureComponent (atomOwner ⟨2647,by decide⟩) 124 (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) (⟨5220435,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2647_0_0v (by simp) n2647_0_0t5
private theorem n2647_0_0j6 : SpanFeatureComponent (atomOwner ⟨2647,by decide⟩) 124 (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) (⟨5220435,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2647_0_0v (fun _ => activeSpan124) n2647_0_0t6
private theorem n2647_0_0j7 : SpanFeatureComponent (atomOwner ⟨2647,by decide⟩) 124 (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) (⟨5220435,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2647_0_0v (by simp) n2647_0_0t7
private theorem n2647_0_0j8 : SpanFeatureComponent (atomOwner ⟨2647,by decide⟩) 124 (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) (⟨5220435,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2647_0_0v (by simp) n2647_0_0t8
private theorem n2647_0_0j9 : SpanFeatureComponent (atomOwner ⟨2647,by decide⟩) 124 (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) (⟨5220435,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2647_0_0v (by simp) n2647_0_0t9
private theorem n2647_0_0j4 : SpanFeatureComponent (atomOwner ⟨2647,by decide⟩) 124 (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) (⟨5220435,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2647_valid endpointValue2648_valid endpointPass2647_4
private theorem n2647_0_0j10 : SpanFeatureComponent (atomOwner ⟨2647,by decide⟩) 124 (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) (⟨5220435,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2647_valid endpointValue2648_valid endpointPass2647_10
theorem atomReplay2647 : Numerics.SpanFeatureBounds (atomOwner ⟨2647,by decide⟩) (atomSpan ⟨2647,by decide⟩) (atomLeft ⟨2647,by decide⟩) (atomRight ⟨2647,by decide⟩) := by
  have hs : atomSpan ⟨2647,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2647,by decide⟩ = (⟨28189907659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2647,by decide⟩ = (⟨5220435,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2647_0_0j0
  · exact n2647_0_0j1
  · exact n2647_0_0j2
  · exact n2647_0_0j3
  · exact n2647_0_0j4
  · exact n2647_0_0j5
  · exact n2647_0_0j6
  · exact n2647_0_0j7
  · exact n2647_0_0j8
  · exact n2647_0_0j9
  · exact n2647_0_0j10
private theorem n2648_0_0j0 : SpanFeatureComponent (atomOwner ⟨2648,by decide⟩) 124 (⟨5220435,8388608,by decide,by decide⟩ : ℚ) (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2648_0_0v (by simp) n2648_0_0t0
private theorem n2648_0_0j1 : SpanFeatureComponent (atomOwner ⟨2648,by decide⟩) 124 (⟨5220435,8388608,by decide,by decide⟩ : ℚ) (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2648_0_0v (by simp) n2648_0_0t1
private theorem n2648_0_0j2 : SpanFeatureComponent (atomOwner ⟨2648,by decide⟩) 124 (⟨5220435,8388608,by decide,by decide⟩ : ℚ) (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2648_0_0v (by simp) n2648_0_0t2
private theorem n2648_0_0j3 : SpanFeatureComponent (atomOwner ⟨2648,by decide⟩) 124 (⟨5220435,8388608,by decide,by decide⟩ : ℚ) (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2648_0_0v (by simp) n2648_0_0t3
private theorem n2648_0_0j5 : SpanFeatureComponent (atomOwner ⟨2648,by decide⟩) 124 (⟨5220435,8388608,by decide,by decide⟩ : ℚ) (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2648_0_0v (by simp) n2648_0_0t5
private theorem n2648_0_0j6 : SpanFeatureComponent (atomOwner ⟨2648,by decide⟩) 124 (⟨5220435,8388608,by decide,by decide⟩ : ℚ) (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2648_0_0v (fun _ => activeSpan124) n2648_0_0t6
private theorem n2648_0_0j7 : SpanFeatureComponent (atomOwner ⟨2648,by decide⟩) 124 (⟨5220435,8388608,by decide,by decide⟩ : ℚ) (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2648_0_0v (by simp) n2648_0_0t7
private theorem n2648_0_0j8 : SpanFeatureComponent (atomOwner ⟨2648,by decide⟩) 124 (⟨5220435,8388608,by decide,by decide⟩ : ℚ) (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2648_0_0v (by simp) n2648_0_0t8
private theorem n2648_0_0j9 : SpanFeatureComponent (atomOwner ⟨2648,by decide⟩) 124 (⟨5220435,8388608,by decide,by decide⟩ : ℚ) (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2648_0_0v (by simp) n2648_0_0t9
private theorem n2648_0_0j4 : SpanFeatureComponent (atomOwner ⟨2648,by decide⟩) 124 (⟨5220435,8388608,by decide,by decide⟩ : ℚ) (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2648_valid endpointValue2649_valid endpointPass2648_4
private theorem n2648_0_0j10 : SpanFeatureComponent (atomOwner ⟨2648,by decide⟩) 124 (⟨5220435,8388608,by decide,by decide⟩ : ℚ) (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2648_valid endpointValue2649_valid endpointPass2648_10
theorem atomReplay2648 : Numerics.SpanFeatureBounds (atomOwner ⟨2648,by decide⟩) (atomSpan ⟨2648,by decide⟩) (atomLeft ⟨2648,by decide⟩) (atomRight ⟨2648,by decide⟩) := by
  have hs : atomSpan ⟨2648,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2648,by decide⟩ = (⟨5220435,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2648,by decide⟩ = (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2648_0_0j0
  · exact n2648_0_0j1
  · exact n2648_0_0j2
  · exact n2648_0_0j3
  · exact n2648_0_0j4
  · exact n2648_0_0j5
  · exact n2648_0_0j6
  · exact n2648_0_0j7
  · exact n2648_0_0j8
  · exact n2648_0_0j9
  · exact n2648_0_0j10
private theorem n2649_0_0j0 : SpanFeatureComponent (atomOwner ⟨2649,by decide⟩) 124 (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) (⟨275305,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2649_0_0v (by simp) n2649_0_0t0
private theorem n2649_0_0j1 : SpanFeatureComponent (atomOwner ⟨2649,by decide⟩) 124 (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) (⟨275305,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2649_0_0v (by simp) n2649_0_0t1
private theorem n2649_0_0j2 : SpanFeatureComponent (atomOwner ⟨2649,by decide⟩) 124 (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) (⟨275305,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2649_0_0v (by simp) n2649_0_0t2
private theorem n2649_0_0j3 : SpanFeatureComponent (atomOwner ⟨2649,by decide⟩) 124 (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) (⟨275305,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2649_0_0v (by simp) n2649_0_0t3
private theorem n2649_0_0j5 : SpanFeatureComponent (atomOwner ⟨2649,by decide⟩) 124 (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) (⟨275305,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2649_0_0v (by simp) n2649_0_0t5
private theorem n2649_0_0j6 : SpanFeatureComponent (atomOwner ⟨2649,by decide⟩) 124 (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) (⟨275305,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2649_0_0v (fun _ => activeSpan124) n2649_0_0t6
private theorem n2649_0_0j7 : SpanFeatureComponent (atomOwner ⟨2649,by decide⟩) 124 (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) (⟨275305,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2649_0_0v (by simp) n2649_0_0t7
private theorem n2649_0_0j8 : SpanFeatureComponent (atomOwner ⟨2649,by decide⟩) 124 (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) (⟨275305,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2649_0_0v (by simp) n2649_0_0t8
private theorem n2649_0_0j9 : SpanFeatureComponent (atomOwner ⟨2649,by decide⟩) 124 (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) (⟨275305,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2649_0_0v (by simp) n2649_0_0t9
private theorem n2649_0_0j4 : SpanFeatureComponent (atomOwner ⟨2649,by decide⟩) 124 (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) (⟨275305,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2649_valid endpointValue2650_valid endpointPass2649_4
private theorem n2649_0_0j10 : SpanFeatureComponent (atomOwner ⟨2649,by decide⟩) 124 (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) (⟨275305,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2649_valid endpointValue2650_valid endpointPass2649_10
theorem atomReplay2649 : Numerics.SpanFeatureBounds (atomOwner ⟨2649,by decide⟩) (atomSpan ⟨2649,by decide⟩) (atomLeft ⟨2649,by decide⟩) (atomRight ⟨2649,by decide⟩) := by
  have hs : atomSpan ⟨2649,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2649,by decide⟩ = (⟨28190790449,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2649,by decide⟩ = (⟨275305,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2649_0_0j0
  · exact n2649_0_0j1
  · exact n2649_0_0j2
  · exact n2649_0_0j3
  · exact n2649_0_0j4
  · exact n2649_0_0j5
  · exact n2649_0_0j6
  · exact n2649_0_0j7
  · exact n2649_0_0j8
  · exact n2649_0_0j9
  · exact n2649_0_0j10
private theorem n2650_0_0j0 : SpanFeatureComponent (atomOwner ⟨2650,by decide⟩) 124 (⟨275305,442368,by decide,by decide⟩ : ℚ) (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2650_0_0v (by simp) n2650_0_0t0
private theorem n2650_0_0j1 : SpanFeatureComponent (atomOwner ⟨2650,by decide⟩) 124 (⟨275305,442368,by decide,by decide⟩ : ℚ) (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2650_0_0v (by simp) n2650_0_0t1
private theorem n2650_0_0j2 : SpanFeatureComponent (atomOwner ⟨2650,by decide⟩) 124 (⟨275305,442368,by decide,by decide⟩ : ℚ) (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2650_0_0v (by simp) n2650_0_0t2
private theorem n2650_0_0j3 : SpanFeatureComponent (atomOwner ⟨2650,by decide⟩) 124 (⟨275305,442368,by decide,by decide⟩ : ℚ) (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2650_0_0v (by simp) n2650_0_0t3
private theorem n2650_0_0j5 : SpanFeatureComponent (atomOwner ⟨2650,by decide⟩) 124 (⟨275305,442368,by decide,by decide⟩ : ℚ) (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2650_0_0v (by simp) n2650_0_0t5
private theorem n2650_0_0j6 : SpanFeatureComponent (atomOwner ⟨2650,by decide⟩) 124 (⟨275305,442368,by decide,by decide⟩ : ℚ) (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2650_0_0v (fun _ => activeSpan124) n2650_0_0t6
private theorem n2650_0_0j7 : SpanFeatureComponent (atomOwner ⟨2650,by decide⟩) 124 (⟨275305,442368,by decide,by decide⟩ : ℚ) (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2650_0_0v (by simp) n2650_0_0t7
private theorem n2650_0_0j8 : SpanFeatureComponent (atomOwner ⟨2650,by decide⟩) 124 (⟨275305,442368,by decide,by decide⟩ : ℚ) (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2650_0_0v (by simp) n2650_0_0t8
private theorem n2650_0_0j9 : SpanFeatureComponent (atomOwner ⟨2650,by decide⟩) 124 (⟨275305,442368,by decide,by decide⟩ : ℚ) (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2650_0_0v (by simp) n2650_0_0t9
private theorem n2650_0_0j4 : SpanFeatureComponent (atomOwner ⟨2650,by decide⟩) 124 (⟨275305,442368,by decide,by decide⟩ : ℚ) (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2650_valid endpointValue2651_valid endpointPass2650_4
private theorem n2650_0_0j10 : SpanFeatureComponent (atomOwner ⟨2650,by decide⟩) 124 (⟨275305,442368,by decide,by decide⟩ : ℚ) (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2650_valid endpointValue2651_valid endpointPass2650_10
theorem atomReplay2650 : Numerics.SpanFeatureBounds (atomOwner ⟨2650,by decide⟩) (atomSpan ⟨2650,by decide⟩) (atomLeft ⟨2650,by decide⟩) (atomRight ⟨2650,by decide⟩) := by
  have hs : atomSpan ⟨2650,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2650,by decide⟩ = (⟨275305,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2650,by decide⟩ = (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2650_0_0j0
  · exact n2650_0_0j1
  · exact n2650_0_0j2
  · exact n2650_0_0j3
  · exact n2650_0_0j4
  · exact n2650_0_0j5
  · exact n2650_0_0j6
  · exact n2650_0_0j7
  · exact n2650_0_0j8
  · exact n2650_0_0j9
  · exact n2650_0_0j10
private theorem n2651_0_0j0 : SpanFeatureComponent (atomOwner ⟨2651,by decide⟩) 124 (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2651_0_0v (by simp) n2651_0_0t0
private theorem n2651_0_0j1 : SpanFeatureComponent (atomOwner ⟨2651,by decide⟩) 124 (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2651_0_0v (by simp) n2651_0_0t1
private theorem n2651_0_0j2 : SpanFeatureComponent (atomOwner ⟨2651,by decide⟩) 124 (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2651_0_0v (by simp) n2651_0_0t2
private theorem n2651_0_0j3 : SpanFeatureComponent (atomOwner ⟨2651,by decide⟩) 124 (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2651_0_0v (by simp) n2651_0_0t3
private theorem n2651_0_0j5 : SpanFeatureComponent (atomOwner ⟨2651,by decide⟩) 124 (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2651_0_0v (by simp) n2651_0_0t5
private theorem n2651_0_0j6 : SpanFeatureComponent (atomOwner ⟨2651,by decide⟩) 124 (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2651_0_0v (fun _ => activeSpan124) n2651_0_0t6
private theorem n2651_0_0j7 : SpanFeatureComponent (atomOwner ⟨2651,by decide⟩) 124 (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2651_0_0v (by simp) n2651_0_0t7
private theorem n2651_0_0j8 : SpanFeatureComponent (atomOwner ⟨2651,by decide⟩) 124 (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2651_0_0v (by simp) n2651_0_0t8
private theorem n2651_0_0j9 : SpanFeatureComponent (atomOwner ⟨2651,by decide⟩) 124 (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2651_0_0v (by simp) n2651_0_0t9
private theorem n2651_0_0j4 : SpanFeatureComponent (atomOwner ⟨2651,by decide⟩) 124 (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2651_valid endpointValue2652_valid endpointPass2651_4
private theorem n2651_0_0j10 : SpanFeatureComponent (atomOwner ⟨2651,by decide⟩) 124 (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2651_valid endpointValue2652_valid endpointPass2651_10
theorem atomReplay2651 : Numerics.SpanFeatureBounds (atomOwner ⟨2651,by decide⟩) (atomSpan ⟨2651,by decide⟩) (atomLeft ⟨2651,by decide⟩) (atomRight ⟨2651,by decide⟩) := by
  have hs : atomSpan ⟨2651,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2651,by decide⟩ = (⟨1044136061,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2651,by decide⟩ = (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2651_0_0j0
  · exact n2651_0_0j1
  · exact n2651_0_0j2
  · exact n2651_0_0j3
  · exact n2651_0_0j4
  · exact n2651_0_0j5
  · exact n2651_0_0j6
  · exact n2651_0_0j7
  · exact n2651_0_0j8
  · exact n2651_0_0j9
  · exact n2651_0_0j10
private theorem n2652_0_0j0 : SpanFeatureComponent (atomOwner ⟨2652,by decide⟩) 124 (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2652_0_0v (by simp) n2652_0_0t0
private theorem n2652_0_0j1 : SpanFeatureComponent (atomOwner ⟨2652,by decide⟩) 124 (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2652_0_0v (by simp) n2652_0_0t1
private theorem n2652_0_0j2 : SpanFeatureComponent (atomOwner ⟨2652,by decide⟩) 124 (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2652_0_0v (by simp) n2652_0_0t2
private theorem n2652_0_0j3 : SpanFeatureComponent (atomOwner ⟨2652,by decide⟩) 124 (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2652_0_0v (by simp) n2652_0_0t3
private theorem n2652_0_0j5 : SpanFeatureComponent (atomOwner ⟨2652,by decide⟩) 124 (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2652_0_0v (by simp) n2652_0_0t5
private theorem n2652_0_0j6 : SpanFeatureComponent (atomOwner ⟨2652,by decide⟩) 124 (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2652_0_0v (fun _ => activeSpan124) n2652_0_0t6
private theorem n2652_0_0j7 : SpanFeatureComponent (atomOwner ⟨2652,by decide⟩) 124 (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2652_0_0v (by simp) n2652_0_0t7
private theorem n2652_0_0j8 : SpanFeatureComponent (atomOwner ⟨2652,by decide⟩) 124 (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2652_0_0v (by simp) n2652_0_0t8
private theorem n2652_0_0j9 : SpanFeatureComponent (atomOwner ⟨2652,by decide⟩) 124 (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2652_0_0v (by simp) n2652_0_0t9
private theorem n2652_0_0j4 : SpanFeatureComponent (atomOwner ⟨2652,by decide⟩) 124 (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2652_valid endpointValue2653_valid endpointPass2652_4
private theorem n2652_0_0j10 : SpanFeatureComponent (atomOwner ⟨2652,by decide⟩) 124 (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2652_valid endpointValue2653_valid endpointPass2652_10
theorem atomReplay2652 : Numerics.SpanFeatureBounds (atomOwner ⟨2652,by decide⟩) (atomSpan ⟨2652,by decide⟩) (atomLeft ⟨2652,by decide⟩) (atomRight ⟨2652,by decide⟩) := by
  have hs : atomSpan ⟨2652,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2652,by decide⟩ = (⟨3524014423,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2652,by decide⟩ = (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2652_0_0j0
  · exact n2652_0_0j1
  · exact n2652_0_0j2
  · exact n2652_0_0j3
  · exact n2652_0_0j4
  · exact n2652_0_0j5
  · exact n2652_0_0j6
  · exact n2652_0_0j7
  · exact n2652_0_0j8
  · exact n2652_0_0j9
  · exact n2652_0_0j10
private theorem n2653_0_0j0 : SpanFeatureComponent (atomOwner ⟨2653,by decide⟩) 124 (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) (⟨16315393,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2653_0_0v (by simp) n2653_0_0t0
private theorem n2653_0_0j1 : SpanFeatureComponent (atomOwner ⟨2653,by decide⟩) 124 (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) (⟨16315393,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2653_0_0v (by simp) n2653_0_0t1
private theorem n2653_0_0j2 : SpanFeatureComponent (atomOwner ⟨2653,by decide⟩) 124 (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) (⟨16315393,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2653_0_0v (by simp) n2653_0_0t2
private theorem n2653_0_0j3 : SpanFeatureComponent (atomOwner ⟨2653,by decide⟩) 124 (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) (⟨16315393,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2653_0_0v (by simp) n2653_0_0t3
private theorem n2653_0_0j5 : SpanFeatureComponent (atomOwner ⟨2653,by decide⟩) 124 (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) (⟨16315393,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2653_0_0v (by simp) n2653_0_0t5
private theorem n2653_0_0j6 : SpanFeatureComponent (atomOwner ⟨2653,by decide⟩) 124 (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) (⟨16315393,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2653_0_0v (fun _ => activeSpan124) n2653_0_0t6
private theorem n2653_0_0j7 : SpanFeatureComponent (atomOwner ⟨2653,by decide⟩) 124 (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) (⟨16315393,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2653_0_0v (by simp) n2653_0_0t7
private theorem n2653_0_0j8 : SpanFeatureComponent (atomOwner ⟨2653,by decide⟩) 124 (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) (⟨16315393,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2653_0_0v (by simp) n2653_0_0t8
private theorem n2653_0_0j9 : SpanFeatureComponent (atomOwner ⟨2653,by decide⟩) 124 (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) (⟨16315393,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2653_0_0v (by simp) n2653_0_0t9
private theorem n2653_0_0j4 : SpanFeatureComponent (atomOwner ⟨2653,by decide⟩) 124 (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) (⟨16315393,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2653_valid endpointValue2654_valid endpointPass2653_4
private theorem n2653_0_0j10 : SpanFeatureComponent (atomOwner ⟨2653,by decide⟩) 124 (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) (⟨16315393,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2653_valid endpointValue2654_valid endpointPass2653_10
theorem atomReplay2653 : Numerics.SpanFeatureBounds (atomOwner ⟨2653,by decide⟩) (atomSpan ⟨2653,by decide⟩) (atomLeft ⟨2653,by decide⟩) (atomRight ⟨2653,by decide⟩) := by
  have hs : atomSpan ⟨2653,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2653,by decide⟩ = (⟨5638511441,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2653,by decide⟩ = (⟨16315393,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2653_0_0j0
  · exact n2653_0_0j1
  · exact n2653_0_0j2
  · exact n2653_0_0j3
  · exact n2653_0_0j4
  · exact n2653_0_0j5
  · exact n2653_0_0j6
  · exact n2653_0_0j7
  · exact n2653_0_0j8
  · exact n2653_0_0j9
  · exact n2653_0_0j10
private theorem n2654_0_0j0 : SpanFeatureComponent (atomOwner ⟨2654,by decide⟩) 124 (⟨16315393,26214400,by decide,by decide⟩ : ℚ) (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2654_0_0v (by simp) n2654_0_0t0
private theorem n2654_0_0j1 : SpanFeatureComponent (atomOwner ⟨2654,by decide⟩) 124 (⟨16315393,26214400,by decide,by decide⟩ : ℚ) (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2654_0_0v (by simp) n2654_0_0t1
private theorem n2654_0_0j2 : SpanFeatureComponent (atomOwner ⟨2654,by decide⟩) 124 (⟨16315393,26214400,by decide,by decide⟩ : ℚ) (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2654_0_0v (by simp) n2654_0_0t2
private theorem n2654_0_0j3 : SpanFeatureComponent (atomOwner ⟨2654,by decide⟩) 124 (⟨16315393,26214400,by decide,by decide⟩ : ℚ) (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2654_0_0v (by simp) n2654_0_0t3
private theorem n2654_0_0j5 : SpanFeatureComponent (atomOwner ⟨2654,by decide⟩) 124 (⟨16315393,26214400,by decide,by decide⟩ : ℚ) (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2654_0_0v (by simp) n2654_0_0t5
private theorem n2654_0_0j6 : SpanFeatureComponent (atomOwner ⟨2654,by decide⟩) 124 (⟨16315393,26214400,by decide,by decide⟩ : ℚ) (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2654_0_0v (fun _ => activeSpan124) n2654_0_0t6
private theorem n2654_0_0j7 : SpanFeatureComponent (atomOwner ⟨2654,by decide⟩) 124 (⟨16315393,26214400,by decide,by decide⟩ : ℚ) (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2654_0_0v (by simp) n2654_0_0t7
private theorem n2654_0_0j8 : SpanFeatureComponent (atomOwner ⟨2654,by decide⟩) 124 (⟨16315393,26214400,by decide,by decide⟩ : ℚ) (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2654_0_0v (by simp) n2654_0_0t8
private theorem n2654_0_0j9 : SpanFeatureComponent (atomOwner ⟨2654,by decide⟩) 124 (⟨16315393,26214400,by decide,by decide⟩ : ℚ) (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2654_0_0v (by simp) n2654_0_0t9
private theorem n2654_0_0j4 : SpanFeatureComponent (atomOwner ⟨2654,by decide⟩) 124 (⟨16315393,26214400,by decide,by decide⟩ : ℚ) (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2654_valid endpointValue2655_valid endpointPass2654_4
private theorem n2654_0_0j10 : SpanFeatureComponent (atomOwner ⟨2654,by decide⟩) 124 (⟨16315393,26214400,by decide,by decide⟩ : ℚ) (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2654_valid endpointValue2655_valid endpointPass2654_10
theorem atomReplay2654 : Numerics.SpanFeatureBounds (atomOwner ⟨2654,by decide⟩) (atomSpan ⟨2654,by decide⟩) (atomLeft ⟨2654,by decide⟩) (atomRight ⟨2654,by decide⟩) := by
  have hs : atomSpan ⟨2654,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2654,by decide⟩ = (⟨16315393,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2654,by decide⟩ = (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2654_0_0j0
  · exact n2654_0_0j1
  · exact n2654_0_0j2
  · exact n2654_0_0j3
  · exact n2654_0_0j4
  · exact n2654_0_0j5
  · exact n2654_0_0j6
  · exact n2654_0_0j7
  · exact n2654_0_0j8
  · exact n2654_0_0j9
  · exact n2654_0_0j10
private theorem n2655_0_0j0 : SpanFeatureComponent (atomOwner ⟨2655,by decide⟩) 124 (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2655_0_0v (by simp) n2655_0_0t0
private theorem n2655_0_0j1 : SpanFeatureComponent (atomOwner ⟨2655,by decide⟩) 124 (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2655_0_0v (by simp) n2655_0_0t1
private theorem n2655_0_0j2 : SpanFeatureComponent (atomOwner ⟨2655,by decide⟩) 124 (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2655_0_0v (by simp) n2655_0_0t2
private theorem n2655_0_0j3 : SpanFeatureComponent (atomOwner ⟨2655,by decide⟩) 124 (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2655_0_0v (by simp) n2655_0_0t3
private theorem n2655_0_0j5 : SpanFeatureComponent (atomOwner ⟨2655,by decide⟩) 124 (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2655_0_0v (by simp) n2655_0_0t5
private theorem n2655_0_0j6 : SpanFeatureComponent (atomOwner ⟨2655,by decide⟩) 124 (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2655_0_0v (fun _ => activeSpan124) n2655_0_0t6
private theorem n2655_0_0j7 : SpanFeatureComponent (atomOwner ⟨2655,by decide⟩) 124 (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2655_0_0v (by simp) n2655_0_0t7
private theorem n2655_0_0j8 : SpanFeatureComponent (atomOwner ⟨2655,by decide⟩) 124 (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2655_0_0v (by simp) n2655_0_0t8
private theorem n2655_0_0j9 : SpanFeatureComponent (atomOwner ⟨2655,by decide⟩) 124 (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2655_0_0v (by simp) n2655_0_0t9
private theorem n2655_0_0j4 : SpanFeatureComponent (atomOwner ⟨2655,by decide⟩) 124 (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2655_valid endpointValue2656_valid endpointPass2655_4
private theorem n2655_0_0j10 : SpanFeatureComponent (atomOwner ⟨2655,by decide⟩) 124 (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2655_valid endpointValue2656_valid endpointPass2655_10
theorem atomReplay2655 : Numerics.SpanFeatureBounds (atomOwner ⟨2655,by decide⟩) (atomSpan ⟨2655,by decide⟩) (atomLeft ⟨2655,by decide⟩) (atomRight ⟨2655,by decide⟩) := by
  have hs : atomSpan ⟨2655,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2655,by decide⟩ = (⟨1127737643,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2655,by decide⟩ = (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2655_0_0j0
  · exact n2655_0_0j1
  · exact n2655_0_0j2
  · exact n2655_0_0j3
  · exact n2655_0_0j4
  · exact n2655_0_0j5
  · exact n2655_0_0j6
  · exact n2655_0_0j7
  · exact n2655_0_0j8
  · exact n2655_0_0j9
  · exact n2655_0_0j10

theorem replayPart82 : CoversIndices AtomReplayed 2624 2656 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2624 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2624
  · intro h
    exact atomReplay2625
  · intro h
    exact atomReplay2626
  · intro h
    exact atomReplay2627
  · intro h
    exact atomReplay2628
  · intro h
    exact atomReplay2629
  · intro h
    exact atomReplay2630
  · intro h
    exact atomReplay2631
  · intro h
    exact atomReplay2632
  · intro h
    exact atomReplay2633
  · intro h
    exact atomReplay2634
  · intro h
    exact atomReplay2635
  · intro h
    exact atomReplay2636
  · intro h
    exact atomReplay2637
  · intro h
    exact atomReplay2638
  · intro h
    exact atomReplay2639
  · intro h
    exact atomReplay2640
  · intro h
    exact atomReplay2641
  · intro h
    exact atomReplay2642
  · intro h
    exact atomReplay2643
  · intro h
    exact atomReplay2644
  · intro h
    exact atomReplay2645
  · intro h
    exact atomReplay2646
  · intro h
    exact atomReplay2647
  · intro h
    exact atomReplay2648
  · intro h
    exact atomReplay2649
  · intro h
    exact atomReplay2650
  · intro h
    exact atomReplay2651
  · intro h
    exact atomReplay2652
  · intro h
    exact atomReplay2653
  · intro h
    exact atomReplay2654
  · intro h
    exact atomReplay2655
end Frankl.CertificateFeature
