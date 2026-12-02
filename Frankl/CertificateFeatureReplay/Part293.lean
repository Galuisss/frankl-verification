import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part293
import Frankl.CertificateFeatureReplay.Part291
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9376_0_0j0 : SpanFeatureComponent (atomOwner ⟨9376,by decide⟩) 135 (⟨59933953,88473600,by decide,by decide⟩ : ℚ) (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9376_0_0v (by simp) n9376_0_0t0
private theorem n9376_0_0j1 : SpanFeatureComponent (atomOwner ⟨9376,by decide⟩) 135 (⟨59933953,88473600,by decide,by decide⟩ : ℚ) (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9376_0_0v (by simp) n9376_0_0t1
private theorem n9376_0_0j2 : SpanFeatureComponent (atomOwner ⟨9376,by decide⟩) 135 (⟨59933953,88473600,by decide,by decide⟩ : ℚ) (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9376_0_0v (by simp) n9376_0_0t2
private theorem n9376_0_0j3 : SpanFeatureComponent (atomOwner ⟨9376,by decide⟩) 135 (⟨59933953,88473600,by decide,by decide⟩ : ℚ) (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9376_0_0v (by simp) n9376_0_0t3
private theorem n9376_0_0j5 : SpanFeatureComponent (atomOwner ⟨9376,by decide⟩) 135 (⟨59933953,88473600,by decide,by decide⟩ : ℚ) (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9376_0_0v (by simp) n9376_0_0t5
private theorem n9376_0_0j6 : SpanFeatureComponent (atomOwner ⟨9376,by decide⟩) 135 (⟨59933953,88473600,by decide,by decide⟩ : ℚ) (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9376_0_0v (fun _ => activeSpan135) n9376_0_0t6
private theorem n9376_0_0j7 : SpanFeatureComponent (atomOwner ⟨9376,by decide⟩) 135 (⟨59933953,88473600,by decide,by decide⟩ : ℚ) (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9376_0_0v (by simp) n9376_0_0t7
private theorem n9376_0_0j8 : SpanFeatureComponent (atomOwner ⟨9376,by decide⟩) 135 (⟨59933953,88473600,by decide,by decide⟩ : ℚ) (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9376_0_0v (by simp) n9376_0_0t8
private theorem n9376_0_0j9 : SpanFeatureComponent (atomOwner ⟨9376,by decide⟩) 135 (⟨59933953,88473600,by decide,by decide⟩ : ℚ) (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9376_0_0v (by simp) n9376_0_0t9
private theorem n9376_0_0j4 : SpanFeatureComponent (atomOwner ⟨9376,by decide⟩) 135 (⟨59933953,88473600,by decide,by decide⟩ : ℚ) (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9376_valid endpointValue9377_valid endpointPass9376_4
private theorem n9376_0_0j10 : SpanFeatureComponent (atomOwner ⟨9376,by decide⟩) 135 (⟨59933953,88473600,by decide,by decide⟩ : ℚ) (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9376_valid endpointValue9377_valid endpointPass9376_10
theorem atomReplay9376 : Numerics.SpanFeatureBounds (atomOwner ⟨9376,by decide⟩) (atomSpan ⟨9376,by decide⟩) (atomLeft ⟨9376,by decide⟩) (atomRight ⟨9376,by decide⟩) := by
  have hs : atomSpan ⟨9376,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9376,by decide⟩ = (⟨59933953,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9376,by decide⟩ = (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9376_0_0j0
  · exact n9376_0_0j1
  · exact n9376_0_0j2
  · exact n9376_0_0j3
  · exact n9376_0_0j4
  · exact n9376_0_0j5
  · exact n9376_0_0j6
  · exact n9376_0_0j7
  · exact n9376_0_0j8
  · exact n9376_0_0j9
  · exact n9376_0_0j10
private theorem n9377_0_0j0 : SpanFeatureComponent (atomOwner ⟨9377,by decide⟩) 135 (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) (⟨142069761,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9377_0_0v (by simp) n9377_0_0t0
private theorem n9377_0_0j1 : SpanFeatureComponent (atomOwner ⟨9377,by decide⟩) 135 (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) (⟨142069761,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9377_0_0v (by simp) n9377_0_0t1
private theorem n9377_0_0j2 : SpanFeatureComponent (atomOwner ⟨9377,by decide⟩) 135 (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) (⟨142069761,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9377_0_0v (by simp) n9377_0_0t2
private theorem n9377_0_0j3 : SpanFeatureComponent (atomOwner ⟨9377,by decide⟩) 135 (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) (⟨142069761,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9377_0_0v (by simp) n9377_0_0t3
private theorem n9377_0_0j5 : SpanFeatureComponent (atomOwner ⟨9377,by decide⟩) 135 (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) (⟨142069761,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9377_0_0v (by simp) n9377_0_0t5
private theorem n9377_0_0j6 : SpanFeatureComponent (atomOwner ⟨9377,by decide⟩) 135 (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) (⟨142069761,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9377_0_0v (fun _ => activeSpan135) n9377_0_0t6
private theorem n9377_0_0j7 : SpanFeatureComponent (atomOwner ⟨9377,by decide⟩) 135 (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) (⟨142069761,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9377_0_0v (by simp) n9377_0_0t7
private theorem n9377_0_0j8 : SpanFeatureComponent (atomOwner ⟨9377,by decide⟩) 135 (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) (⟨142069761,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9377_0_0v (by simp) n9377_0_0t8
private theorem n9377_0_0j9 : SpanFeatureComponent (atomOwner ⟨9377,by decide⟩) 135 (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) (⟨142069761,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9377_0_0v (by simp) n9377_0_0t9
private theorem n9377_0_0j4 : SpanFeatureComponent (atomOwner ⟨9377,by decide⟩) 135 (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) (⟨142069761,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9377_valid endpointValue9378_valid endpointPass9377_4
private theorem n9377_0_0j10 : SpanFeatureComponent (atomOwner ⟨9377,by decide⟩) 135 (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) (⟨142069761,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9377_valid endpointValue9378_valid endpointPass9377_10
theorem atomReplay9377 : Numerics.SpanFeatureBounds (atomOwner ⟨9377,by decide⟩) (atomSpan ⟨9377,by decide⟩) (atomLeft ⟨9377,by decide⟩) (atomRight ⟨9377,by decide⟩) := by
  have hs : atomSpan ⟨9377,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9377,by decide⟩ = (⟨6137325227,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9377,by decide⟩ = (⟨142069761,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9377_0_0j0
  · exact n9377_0_0j1
  · exact n9377_0_0j2
  · exact n9377_0_0j3
  · exact n9377_0_0j4
  · exact n9377_0_0j5
  · exact n9377_0_0j6
  · exact n9377_0_0j7
  · exact n9377_0_0j8
  · exact n9377_0_0j9
  · exact n9377_0_0j10
private theorem n9378_0_0j0 : SpanFeatureComponent (atomOwner ⟨9378,by decide⟩) 135 (⟨142069761,209715200,by decide,by decide⟩ : ℚ) (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9378_0_0v (by simp) n9378_0_0t0
private theorem n9378_0_0j1 : SpanFeatureComponent (atomOwner ⟨9378,by decide⟩) 135 (⟨142069761,209715200,by decide,by decide⟩ : ℚ) (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9378_0_0v (by simp) n9378_0_0t1
private theorem n9378_0_0j2 : SpanFeatureComponent (atomOwner ⟨9378,by decide⟩) 135 (⟨142069761,209715200,by decide,by decide⟩ : ℚ) (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9378_0_0v (by simp) n9378_0_0t2
private theorem n9378_0_0j3 : SpanFeatureComponent (atomOwner ⟨9378,by decide⟩) 135 (⟨142069761,209715200,by decide,by decide⟩ : ℚ) (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9378_0_0v (by simp) n9378_0_0t3
private theorem n9378_0_0j5 : SpanFeatureComponent (atomOwner ⟨9378,by decide⟩) 135 (⟨142069761,209715200,by decide,by decide⟩ : ℚ) (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9378_0_0v (by simp) n9378_0_0t5
private theorem n9378_0_0j6 : SpanFeatureComponent (atomOwner ⟨9378,by decide⟩) 135 (⟨142069761,209715200,by decide,by decide⟩ : ℚ) (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9378_0_0v (fun _ => activeSpan135) n9378_0_0t6
private theorem n9378_0_0j7 : SpanFeatureComponent (atomOwner ⟨9378,by decide⟩) 135 (⟨142069761,209715200,by decide,by decide⟩ : ℚ) (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9378_0_0v (by simp) n9378_0_0t7
private theorem n9378_0_0j8 : SpanFeatureComponent (atomOwner ⟨9378,by decide⟩) 135 (⟨142069761,209715200,by decide,by decide⟩ : ℚ) (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9378_0_0v (by simp) n9378_0_0t8
private theorem n9378_0_0j9 : SpanFeatureComponent (atomOwner ⟨9378,by decide⟩) 135 (⟨142069761,209715200,by decide,by decide⟩ : ℚ) (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9378_0_0v (by simp) n9378_0_0t9
private theorem n9378_0_0j4 : SpanFeatureComponent (atomOwner ⟨9378,by decide⟩) 135 (⟨142069761,209715200,by decide,by decide⟩ : ℚ) (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9378_valid endpointValue9379_valid endpointPass9378_4
private theorem n9378_0_0j10 : SpanFeatureComponent (atomOwner ⟨9378,by decide⟩) 135 (⟨142069761,209715200,by decide,by decide⟩ : ℚ) (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9378_valid endpointValue9379_valid endpointPass9378_10
theorem atomReplay9378 : Numerics.SpanFeatureBounds (atomOwner ⟨9378,by decide⟩) (atomSpan ⟨9378,by decide⟩) (atomLeft ⟨9378,by decide⟩) (atomRight ⟨9378,by decide⟩) := by
  have hs : atomSpan ⟨9378,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9378,by decide⟩ = (⟨142069761,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9378,by decide⟩ = (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9378_0_0j0
  · exact n9378_0_0j1
  · exact n9378_0_0j2
  · exact n9378_0_0j3
  · exact n9378_0_0j4
  · exact n9378_0_0j5
  · exact n9378_0_0j6
  · exact n9378_0_0j7
  · exact n9378_0_0j8
  · exact n9378_0_0j9
  · exact n9378_0_0j10
private theorem n9379_0_0j0 : SpanFeatureComponent (atomOwner ⟨9379,by decide⟩) 135 (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) (⟨95899853,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9379_0_0v (by simp) n9379_0_0t0
private theorem n9379_0_0j1 : SpanFeatureComponent (atomOwner ⟨9379,by decide⟩) 135 (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) (⟨95899853,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9379_0_0v (by simp) n9379_0_0t1
private theorem n9379_0_0j2 : SpanFeatureComponent (atomOwner ⟨9379,by decide⟩) 135 (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) (⟨95899853,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9379_0_0v (by simp) n9379_0_0t2
private theorem n9379_0_0j3 : SpanFeatureComponent (atomOwner ⟨9379,by decide⟩) 135 (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) (⟨95899853,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9379_0_0v (by simp) n9379_0_0t3
private theorem n9379_0_0j5 : SpanFeatureComponent (atomOwner ⟨9379,by decide⟩) 135 (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) (⟨95899853,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9379_0_0v (by simp) n9379_0_0t5
private theorem n9379_0_0j6 : SpanFeatureComponent (atomOwner ⟨9379,by decide⟩) 135 (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) (⟨95899853,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9379_0_0v (fun _ => activeSpan135) n9379_0_0t6
private theorem n9379_0_0j7 : SpanFeatureComponent (atomOwner ⟨9379,by decide⟩) 135 (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) (⟨95899853,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9379_0_0v (by simp) n9379_0_0t7
private theorem n9379_0_0j8 : SpanFeatureComponent (atomOwner ⟨9379,by decide⟩) 135 (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) (⟨95899853,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9379_0_0v (by simp) n9379_0_0t8
private theorem n9379_0_0j9 : SpanFeatureComponent (atomOwner ⟨9379,by decide⟩) 135 (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) (⟨95899853,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9379_0_0v (by simp) n9379_0_0t9
private theorem n9379_0_0j4 : SpanFeatureComponent (atomOwner ⟨9379,by decide⟩) 135 (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) (⟨95899853,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9379_valid endpointValue9380_valid endpointPass9379_4
private theorem n9379_0_0j10 : SpanFeatureComponent (atomOwner ⟨9379,by decide⟩) 135 (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) (⟨95899853,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9379_valid endpointValue9380_valid endpointPass9379_10
theorem atomReplay9379 : Numerics.SpanFeatureBounds (atomOwner ⟨9379,by decide⟩) (atomSpan ⟨9379,by decide⟩) (atomLeft ⟨9379,by decide⟩) (atomRight ⟨9379,by decide⟩) := by
  have hs : atomSpan ⟨9379,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9379,by decide⟩ = (⟨30687510653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9379,by decide⟩ = (⟨95899853,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9379_0_0j0
  · exact n9379_0_0j1
  · exact n9379_0_0j2
  · exact n9379_0_0j3
  · exact n9379_0_0j4
  · exact n9379_0_0j5
  · exact n9379_0_0j6
  · exact n9379_0_0j7
  · exact n9379_0_0j8
  · exact n9379_0_0j9
  · exact n9379_0_0j10
private theorem n9380_0_0j0 : SpanFeatureComponent (atomOwner ⟨9380,by decide⟩) 135 (⟨95899853,141557760,by decide,by decide⟩ : ℚ) (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9380_0_0v (by simp) n9380_0_0t0
private theorem n9380_0_0j1 : SpanFeatureComponent (atomOwner ⟨9380,by decide⟩) 135 (⟨95899853,141557760,by decide,by decide⟩ : ℚ) (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9380_0_0v (by simp) n9380_0_0t1
private theorem n9380_0_0j2 : SpanFeatureComponent (atomOwner ⟨9380,by decide⟩) 135 (⟨95899853,141557760,by decide,by decide⟩ : ℚ) (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9380_0_0v (by simp) n9380_0_0t2
private theorem n9380_0_0j3 : SpanFeatureComponent (atomOwner ⟨9380,by decide⟩) 135 (⟨95899853,141557760,by decide,by decide⟩ : ℚ) (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9380_0_0v (by simp) n9380_0_0t3
private theorem n9380_0_0j5 : SpanFeatureComponent (atomOwner ⟨9380,by decide⟩) 135 (⟨95899853,141557760,by decide,by decide⟩ : ℚ) (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9380_0_0v (by simp) n9380_0_0t5
private theorem n9380_0_0j6 : SpanFeatureComponent (atomOwner ⟨9380,by decide⟩) 135 (⟨95899853,141557760,by decide,by decide⟩ : ℚ) (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9380_0_0v (fun _ => activeSpan135) n9380_0_0t6
private theorem n9380_0_0j7 : SpanFeatureComponent (atomOwner ⟨9380,by decide⟩) 135 (⟨95899853,141557760,by decide,by decide⟩ : ℚ) (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9380_0_0v (by simp) n9380_0_0t7
private theorem n9380_0_0j8 : SpanFeatureComponent (atomOwner ⟨9380,by decide⟩) 135 (⟨95899853,141557760,by decide,by decide⟩ : ℚ) (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9380_0_0v (by simp) n9380_0_0t8
private theorem n9380_0_0j9 : SpanFeatureComponent (atomOwner ⟨9380,by decide⟩) 135 (⟨95899853,141557760,by decide,by decide⟩ : ℚ) (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9380_0_0v (by simp) n9380_0_0t9
private theorem n9380_0_0j4 : SpanFeatureComponent (atomOwner ⟨9380,by decide⟩) 135 (⟨95899853,141557760,by decide,by decide⟩ : ℚ) (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9380_valid endpointValue9381_valid endpointPass9380_4
private theorem n9380_0_0j10 : SpanFeatureComponent (atomOwner ⟨9380,by decide⟩) 135 (⟨95899853,141557760,by decide,by decide⟩ : ℚ) (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9380_valid endpointValue9381_valid endpointPass9380_10
theorem atomReplay9380 : Numerics.SpanFeatureBounds (atomOwner ⟨9380,by decide⟩) (atomSpan ⟨9380,by decide⟩) (atomLeft ⟨9380,by decide⟩) (atomRight ⟨9380,by decide⟩) := by
  have hs : atomSpan ⟨9380,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9380,by decide⟩ = (⟨95899853,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9380,by decide⟩ = (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9380_0_0j0
  · exact n9380_0_0j1
  · exact n9380_0_0j2
  · exact n9380_0_0j3
  · exact n9380_0_0j4
  · exact n9380_0_0j5
  · exact n9380_0_0j6
  · exact n9380_0_0j7
  · exact n9380_0_0j8
  · exact n9380_0_0j9
  · exact n9380_0_0j10
private theorem n9381_0_0j0 : SpanFeatureComponent (atomOwner ⟨9381,by decide⟩) 135 (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9381_0_0v (by simp) n9381_0_0t0
private theorem n9381_0_0j1 : SpanFeatureComponent (atomOwner ⟨9381,by decide⟩) 135 (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9381_0_0v (by simp) n9381_0_0t1
private theorem n9381_0_0j2 : SpanFeatureComponent (atomOwner ⟨9381,by decide⟩) 135 (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9381_0_0v (by simp) n9381_0_0t2
private theorem n9381_0_0j3 : SpanFeatureComponent (atomOwner ⟨9381,by decide⟩) 135 (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9381_0_0v (by simp) n9381_0_0t3
private theorem n9381_0_0j5 : SpanFeatureComponent (atomOwner ⟨9381,by decide⟩) 135 (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9381_0_0v (by simp) n9381_0_0t5
private theorem n9381_0_0j6 : SpanFeatureComponent (atomOwner ⟨9381,by decide⟩) 135 (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9381_0_0v (fun _ => activeSpan135) n9381_0_0t6
private theorem n9381_0_0j7 : SpanFeatureComponent (atomOwner ⟨9381,by decide⟩) 135 (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9381_0_0v (by simp) n9381_0_0t7
private theorem n9381_0_0j8 : SpanFeatureComponent (atomOwner ⟨9381,by decide⟩) 135 (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9381_0_0v (by simp) n9381_0_0t8
private theorem n9381_0_0j9 : SpanFeatureComponent (atomOwner ⟨9381,by decide⟩) 135 (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9381_0_0v (by simp) n9381_0_0t9
private theorem n9381_0_0j4 : SpanFeatureComponent (atomOwner ⟨9381,by decide⟩) 135 (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9381_valid endpointValue9382_valid endpointPass9381_4
private theorem n9381_0_0j10 : SpanFeatureComponent (atomOwner ⟨9381,by decide⟩) 135 (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9381_valid endpointValue9382_valid endpointPass9381_10
theorem atomReplay9381 : Numerics.SpanFeatureBounds (atomOwner ⟨9381,by decide⟩) (atomSpan ⟨9381,by decide⟩) (atomLeft ⟨9381,by decide⟩) (atomRight ⟨9381,by decide⟩) := by
  have hs : atomSpan ⟨9381,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9381,by decide⟩ = (⟨1136607233,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9381,by decide⟩ = (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9381_0_0j0
  · exact n9381_0_0j1
  · exact n9381_0_0j2
  · exact n9381_0_0j3
  · exact n9381_0_0j4
  · exact n9381_0_0j5
  · exact n9381_0_0j6
  · exact n9381_0_0j7
  · exact n9381_0_0j8
  · exact n9381_0_0j9
  · exact n9381_0_0j10
private theorem n9382_0_0j0 : SpanFeatureComponent (atomOwner ⟨9382,by decide⟩) 135 (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9382_0_0v (by simp) n9382_0_0t0
private theorem n9382_0_0j1 : SpanFeatureComponent (atomOwner ⟨9382,by decide⟩) 135 (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9382_0_0v (by simp) n9382_0_0t1
private theorem n9382_0_0j2 : SpanFeatureComponent (atomOwner ⟨9382,by decide⟩) 135 (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9382_0_0v (by simp) n9382_0_0t2
private theorem n9382_0_0j3 : SpanFeatureComponent (atomOwner ⟨9382,by decide⟩) 135 (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9382_0_0v (by simp) n9382_0_0t3
private theorem n9382_0_0j5 : SpanFeatureComponent (atomOwner ⟨9382,by decide⟩) 135 (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9382_0_0v (by simp) n9382_0_0t5
private theorem n9382_0_0j6 : SpanFeatureComponent (atomOwner ⟨9382,by decide⟩) 135 (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9382_0_0v (fun _ => activeSpan135) n9382_0_0t6
private theorem n9382_0_0j7 : SpanFeatureComponent (atomOwner ⟨9382,by decide⟩) 135 (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9382_0_0v (by simp) n9382_0_0t7
private theorem n9382_0_0j8 : SpanFeatureComponent (atomOwner ⟨9382,by decide⟩) 135 (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9382_0_0v (by simp) n9382_0_0t8
private theorem n9382_0_0j9 : SpanFeatureComponent (atomOwner ⟨9382,by decide⟩) 135 (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9382_0_0v (by simp) n9382_0_0t9
private theorem n9382_0_0j4 : SpanFeatureComponent (atomOwner ⟨9382,by decide⟩) 135 (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9382_valid endpointValue9383_valid endpointPass9382_4
private theorem n9382_0_0j10 : SpanFeatureComponent (atomOwner ⟨9382,by decide⟩) 135 (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9382_valid endpointValue9383_valid endpointPass9382_10
theorem atomReplay9382 : Numerics.SpanFeatureBounds (atomOwner ⟨9382,by decide⟩) (atomSpan ⟨9382,by decide⟩) (atomLeft ⟨9382,by decide⟩) (atomRight ⟨9382,by decide⟩) := by
  have hs : atomSpan ⟨9382,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9382,by decide⟩ = (⟨767220941,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9382,by decide⟩ = (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9382_0_0j0
  · exact n9382_0_0j1
  · exact n9382_0_0j2
  · exact n9382_0_0j3
  · exact n9382_0_0j4
  · exact n9382_0_0j5
  · exact n9382_0_0j6
  · exact n9382_0_0j7
  · exact n9382_0_0j8
  · exact n9382_0_0j9
  · exact n9382_0_0j10
private theorem n9383_0_0j0 : SpanFeatureComponent (atomOwner ⟨9383,by decide⟩) 135 (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) (⟨271,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9383_0_0v (by simp) n9383_0_0t0
private theorem n9383_0_0j1 : SpanFeatureComponent (atomOwner ⟨9383,by decide⟩) 135 (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) (⟨271,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9383_0_0v (by simp) n9383_0_0t1
private theorem n9383_0_0j2 : SpanFeatureComponent (atomOwner ⟨9383,by decide⟩) 135 (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) (⟨271,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9383_0_0v (by simp) n9383_0_0t2
private theorem n9383_0_0j3 : SpanFeatureComponent (atomOwner ⟨9383,by decide⟩) 135 (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) (⟨271,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9383_0_0v (by simp) n9383_0_0t3
private theorem n9383_0_0j5 : SpanFeatureComponent (atomOwner ⟨9383,by decide⟩) 135 (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) (⟨271,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9383_0_0v (by simp) n9383_0_0t5
private theorem n9383_0_0j6 : SpanFeatureComponent (atomOwner ⟨9383,by decide⟩) 135 (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) (⟨271,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9383_0_0v (fun _ => activeSpan135) n9383_0_0t6
private theorem n9383_0_0j7 : SpanFeatureComponent (atomOwner ⟨9383,by decide⟩) 135 (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) (⟨271,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9383_0_0v (by simp) n9383_0_0t7
private theorem n9383_0_0j8 : SpanFeatureComponent (atomOwner ⟨9383,by decide⟩) 135 (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) (⟨271,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9383_0_0v (by simp) n9383_0_0t8
private theorem n9383_0_0j9 : SpanFeatureComponent (atomOwner ⟨9383,by decide⟩) 135 (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) (⟨271,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9383_0_0v (by simp) n9383_0_0t9
private theorem n9383_0_0j4 : SpanFeatureComponent (atomOwner ⟨9383,by decide⟩) 135 (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) (⟨271,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9383_valid endpointValue9384_valid endpointPass9383_4
private theorem n9383_0_0j10 : SpanFeatureComponent (atomOwner ⟨9383,by decide⟩) 135 (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) (⟨271,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9383_valid endpointValue9384_valid endpointPass9383_10
theorem atomReplay9383 : Numerics.SpanFeatureBounds (atomOwner ⟨9383,by decide⟩) (atomSpan ⟨9383,by decide⟩) (atomLeft ⟨9383,by decide⟩) (atomRight ⟨9383,by decide⟩) := by
  have hs : atomSpan ⟨9383,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9383,by decide⟩ = (⟨30689280001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9383,by decide⟩ = (⟨271,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9383_0_0j0
  · exact n9383_0_0j1
  · exact n9383_0_0j2
  · exact n9383_0_0j3
  · exact n9383_0_0j4
  · exact n9383_0_0j5
  · exact n9383_0_0j6
  · exact n9383_0_0j7
  · exact n9383_0_0j8
  · exact n9383_0_0j9
  · exact n9383_0_0j10
private theorem n9384_0_0j0 : SpanFeatureComponent (atomOwner ⟨9384,by decide⟩) 135 (⟨271,400,by decide,by decide⟩ : ℚ) (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9384_0_0v (by simp) n9384_0_0t0
private theorem n9384_0_0j1 : SpanFeatureComponent (atomOwner ⟨9384,by decide⟩) 135 (⟨271,400,by decide,by decide⟩ : ℚ) (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9384_0_0v (by simp) n9384_0_0t1
private theorem n9384_0_0j2 : SpanFeatureComponent (atomOwner ⟨9384,by decide⟩) 135 (⟨271,400,by decide,by decide⟩ : ℚ) (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9384_0_0v (by simp) n9384_0_0t2
private theorem n9384_0_0j3 : SpanFeatureComponent (atomOwner ⟨9384,by decide⟩) 135 (⟨271,400,by decide,by decide⟩ : ℚ) (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9384_0_0v (by simp) n9384_0_0t3
private theorem n9384_0_0j5 : SpanFeatureComponent (atomOwner ⟨9384,by decide⟩) 135 (⟨271,400,by decide,by decide⟩ : ℚ) (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9384_0_0v (by simp) n9384_0_0t5
private theorem n9384_0_0j6 : SpanFeatureComponent (atomOwner ⟨9384,by decide⟩) 135 (⟨271,400,by decide,by decide⟩ : ℚ) (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9384_0_0v (fun _ => activeSpan135) n9384_0_0t6
private theorem n9384_0_0j7 : SpanFeatureComponent (atomOwner ⟨9384,by decide⟩) 135 (⟨271,400,by decide,by decide⟩ : ℚ) (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9384_0_0v (by simp) n9384_0_0t7
private theorem n9384_0_0j8 : SpanFeatureComponent (atomOwner ⟨9384,by decide⟩) 135 (⟨271,400,by decide,by decide⟩ : ℚ) (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9384_0_0v (by simp) n9384_0_0t8
private theorem n9384_0_0j9 : SpanFeatureComponent (atomOwner ⟨9384,by decide⟩) 135 (⟨271,400,by decide,by decide⟩ : ℚ) (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9384_0_0v (by simp) n9384_0_0t9
private theorem n9384_0_0j4 : SpanFeatureComponent (atomOwner ⟨9384,by decide⟩) 135 (⟨271,400,by decide,by decide⟩ : ℚ) (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9384_valid endpointValue9385_valid endpointPass9384_4
private theorem n9384_0_0j10 : SpanFeatureComponent (atomOwner ⟨9384,by decide⟩) 135 (⟨271,400,by decide,by decide⟩ : ℚ) (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9384_valid endpointValue9385_valid endpointPass9384_10
theorem atomReplay9384 : Numerics.SpanFeatureBounds (atomOwner ⟨9384,by decide⟩) (atomSpan ⟨9384,by decide⟩) (atomLeft ⟨9384,by decide⟩) (atomRight ⟨9384,by decide⟩) := by
  have hs : atomSpan ⟨9384,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9384,by decide⟩ = (⟨271,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9384,by decide⟩ = (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9384_0_0j0
  · exact n9384_0_0j1
  · exact n9384_0_0j2
  · exact n9384_0_0j3
  · exact n9384_0_0j4
  · exact n9384_0_0j5
  · exact n9384_0_0j6
  · exact n9384_0_0j7
  · exact n9384_0_0j8
  · exact n9384_0_0j9
  · exact n9384_0_0j10
private theorem n9385_0_0j0 : SpanFeatureComponent (atomOwner ⟨9385,by decide⟩) 135 (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9385_0_0v (by simp) n9385_0_0t0
private theorem n9385_0_0j1 : SpanFeatureComponent (atomOwner ⟨9385,by decide⟩) 135 (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9385_0_0v (by simp) n9385_0_0t1
private theorem n9385_0_0j2 : SpanFeatureComponent (atomOwner ⟨9385,by decide⟩) 135 (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9385_0_0v (by simp) n9385_0_0t2
private theorem n9385_0_0j3 : SpanFeatureComponent (atomOwner ⟨9385,by decide⟩) 135 (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9385_0_0v (by simp) n9385_0_0t3
private theorem n9385_0_0j5 : SpanFeatureComponent (atomOwner ⟨9385,by decide⟩) 135 (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9385_0_0v (by simp) n9385_0_0t5
private theorem n9385_0_0j6 : SpanFeatureComponent (atomOwner ⟨9385,by decide⟩) 135 (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9385_0_0v (fun _ => activeSpan135) n9385_0_0t6
private theorem n9385_0_0j7 : SpanFeatureComponent (atomOwner ⟨9385,by decide⟩) 135 (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9385_0_0v (by simp) n9385_0_0t7
private theorem n9385_0_0j8 : SpanFeatureComponent (atomOwner ⟨9385,by decide⟩) 135 (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9385_0_0v (by simp) n9385_0_0t8
private theorem n9385_0_0j9 : SpanFeatureComponent (atomOwner ⟨9385,by decide⟩) 135 (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9385_0_0v (by simp) n9385_0_0t9
private theorem n9385_0_0j4 : SpanFeatureComponent (atomOwner ⟨9385,by decide⟩) 135 (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9385_valid endpointValue9386_valid endpointPass9385_4
private theorem n9385_0_0j10 : SpanFeatureComponent (atomOwner ⟨9385,by decide⟩) 135 (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9385_valid endpointValue9386_valid endpointPass9385_10
theorem atomReplay9385 : Numerics.SpanFeatureBounds (atomOwner ⟨9385,by decide⟩) (atomSpan ⟨9385,by decide⟩) (atomLeft ⟨9385,by decide⟩) (atomRight ⟨9385,by decide⟩) := by
  have hs : atomSpan ⟨9385,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9385,by decide⟩ = (⟨6138032947,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9385,by decide⟩ = (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9385_0_0j0
  · exact n9385_0_0j1
  · exact n9385_0_0j2
  · exact n9385_0_0j3
  · exact n9385_0_0j4
  · exact n9385_0_0j5
  · exact n9385_0_0j6
  · exact n9385_0_0j7
  · exact n9385_0_0j8
  · exact n9385_0_0j9
  · exact n9385_0_0j10
private theorem n9386_0_0j0 : SpanFeatureComponent (atomOwner ⟨9386,by decide⟩) 135 (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) (⟨227341107,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9386_0_0v (by simp) n9386_0_0t0
private theorem n9386_0_0j1 : SpanFeatureComponent (atomOwner ⟨9386,by decide⟩) 135 (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) (⟨227341107,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9386_0_0v (by simp) n9386_0_0t1
private theorem n9386_0_0j2 : SpanFeatureComponent (atomOwner ⟨9386,by decide⟩) 135 (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) (⟨227341107,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9386_0_0v (by simp) n9386_0_0t2
private theorem n9386_0_0j3 : SpanFeatureComponent (atomOwner ⟨9386,by decide⟩) 135 (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) (⟨227341107,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9386_0_0v (by simp) n9386_0_0t3
private theorem n9386_0_0j5 : SpanFeatureComponent (atomOwner ⟨9386,by decide⟩) 135 (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) (⟨227341107,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9386_0_0v (by simp) n9386_0_0t5
private theorem n9386_0_0j6 : SpanFeatureComponent (atomOwner ⟨9386,by decide⟩) 135 (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) (⟨227341107,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9386_0_0v (fun _ => activeSpan135) n9386_0_0t6
private theorem n9386_0_0j7 : SpanFeatureComponent (atomOwner ⟨9386,by decide⟩) 135 (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) (⟨227341107,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9386_0_0v (by simp) n9386_0_0t7
private theorem n9386_0_0j8 : SpanFeatureComponent (atomOwner ⟨9386,by decide⟩) 135 (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) (⟨227341107,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9386_0_0v (by simp) n9386_0_0t8
private theorem n9386_0_0j9 : SpanFeatureComponent (atomOwner ⟨9386,by decide⟩) 135 (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) (⟨227341107,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9386_0_0v (by simp) n9386_0_0t9
private theorem n9386_0_0j4 : SpanFeatureComponent (atomOwner ⟨9386,by decide⟩) 135 (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) (⟨227341107,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9386_valid endpointValue9387_valid endpointPass9386_4
private theorem n9386_0_0j10 : SpanFeatureComponent (atomOwner ⟨9386,by decide⟩) 135 (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) (⟨227341107,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9386_valid endpointValue9387_valid endpointPass9386_10
theorem atomReplay9386 : Numerics.SpanFeatureBounds (atomOwner ⟨9386,by decide⟩) (atomSpan ⟨9386,by decide⟩) (atomLeft ⟨9386,by decide⟩) (atomRight ⟨9386,by decide⟩) := by
  have hs : atomSpan ⟨9386,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9386,by decide⟩ = (⟨3836325887,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9386,by decide⟩ = (⟨227341107,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9386_0_0j0
  · exact n9386_0_0j1
  · exact n9386_0_0j2
  · exact n9386_0_0j3
  · exact n9386_0_0j4
  · exact n9386_0_0j5
  · exact n9386_0_0j6
  · exact n9386_0_0j7
  · exact n9386_0_0j8
  · exact n9386_0_0j9
  · exact n9386_0_0j10
private theorem n9387_0_0j0 : SpanFeatureComponent (atomOwner ⟨9387,by decide⟩) 135 (⟨227341107,335544320,by decide,by decide⟩ : ℚ) (⟨479554559,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9387_0_0v (by simp) n9387_0_0t0
private theorem n9387_0_0j1 : SpanFeatureComponent (atomOwner ⟨9387,by decide⟩) 135 (⟨227341107,335544320,by decide,by decide⟩ : ℚ) (⟨479554559,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9387_0_0v (by simp) n9387_0_0t1
private theorem n9387_0_0j2 : SpanFeatureComponent (atomOwner ⟨9387,by decide⟩) 135 (⟨227341107,335544320,by decide,by decide⟩ : ℚ) (⟨479554559,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9387_0_0v (by simp) n9387_0_0t2
private theorem n9387_0_0j3 : SpanFeatureComponent (atomOwner ⟨9387,by decide⟩) 135 (⟨227341107,335544320,by decide,by decide⟩ : ℚ) (⟨479554559,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9387_0_0v (by simp) n9387_0_0t3
private theorem n9387_0_0j5 : SpanFeatureComponent (atomOwner ⟨9387,by decide⟩) 135 (⟨227341107,335544320,by decide,by decide⟩ : ℚ) (⟨479554559,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9387_0_0v (by simp) n9387_0_0t5
private theorem n9387_0_0j6 : SpanFeatureComponent (atomOwner ⟨9387,by decide⟩) 135 (⟨227341107,335544320,by decide,by decide⟩ : ℚ) (⟨479554559,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9387_0_0v (fun _ => activeSpan135) n9387_0_0t6
private theorem n9387_0_0j7 : SpanFeatureComponent (atomOwner ⟨9387,by decide⟩) 135 (⟨227341107,335544320,by decide,by decide⟩ : ℚ) (⟨479554559,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9387_0_0v (by simp) n9387_0_0t7
private theorem n9387_0_0j8 : SpanFeatureComponent (atomOwner ⟨9387,by decide⟩) 135 (⟨227341107,335544320,by decide,by decide⟩ : ℚ) (⟨479554559,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9387_0_0v (by simp) n9387_0_0t8
private theorem n9387_0_0j9 : SpanFeatureComponent (atomOwner ⟨9387,by decide⟩) 135 (⟨227341107,335544320,by decide,by decide⟩ : ℚ) (⟨479554559,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9387_0_0v (by simp) n9387_0_0t9
private theorem n9387_0_0j4 : SpanFeatureComponent (atomOwner ⟨9387,by decide⟩) 135 (⟨227341107,335544320,by decide,by decide⟩ : ℚ) (⟨479554559,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9387_valid endpointValue9388_valid endpointPass9387_4
private theorem n9387_0_0j10 : SpanFeatureComponent (atomOwner ⟨9387,by decide⟩) 135 (⟨227341107,335544320,by decide,by decide⟩ : ℚ) (⟨479554559,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9387_valid endpointValue9388_valid endpointPass9387_10
theorem atomReplay9387 : Numerics.SpanFeatureBounds (atomOwner ⟨9387,by decide⟩) (atomSpan ⟨9387,by decide⟩) (atomLeft ⟨9387,by decide⟩) (atomRight ⟨9387,by decide⟩) := by
  have hs : atomSpan ⟨9387,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9387,by decide⟩ = (⟨227341107,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9387,by decide⟩ = (⟨479554559,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9387_0_0j0
  · exact n9387_0_0j1
  · exact n9387_0_0j2
  · exact n9387_0_0j3
  · exact n9387_0_0j4
  · exact n9387_0_0j5
  · exact n9387_0_0j6
  · exact n9387_0_0j7
  · exact n9387_0_0j8
  · exact n9387_0_0j9
  · exact n9387_0_0j10
private theorem n9388_0_0j0 : SpanFeatureComponent (atomOwner ⟨9388,by decide⟩) 135 (⟨479554559,707788800,by decide,by decide⟩ : ℚ) (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9388_0_0v (by simp) n9388_0_0t0
private theorem n9388_0_0j1 : SpanFeatureComponent (atomOwner ⟨9388,by decide⟩) 135 (⟨479554559,707788800,by decide,by decide⟩ : ℚ) (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9388_0_0v (by simp) n9388_0_0t1
private theorem n9388_0_0j2 : SpanFeatureComponent (atomOwner ⟨9388,by decide⟩) 135 (⟨479554559,707788800,by decide,by decide⟩ : ℚ) (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9388_0_0v (by simp) n9388_0_0t2
private theorem n9388_0_0j3 : SpanFeatureComponent (atomOwner ⟨9388,by decide⟩) 135 (⟨479554559,707788800,by decide,by decide⟩ : ℚ) (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9388_0_0v (by simp) n9388_0_0t3
private theorem n9388_0_0j5 : SpanFeatureComponent (atomOwner ⟨9388,by decide⟩) 135 (⟨479554559,707788800,by decide,by decide⟩ : ℚ) (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9388_0_0v (by simp) n9388_0_0t5
private theorem n9388_0_0j6 : SpanFeatureComponent (atomOwner ⟨9388,by decide⟩) 135 (⟨479554559,707788800,by decide,by decide⟩ : ℚ) (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9388_0_0v (fun _ => activeSpan135) n9388_0_0t6
private theorem n9388_0_0j7 : SpanFeatureComponent (atomOwner ⟨9388,by decide⟩) 135 (⟨479554559,707788800,by decide,by decide⟩ : ℚ) (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9388_0_0v (by simp) n9388_0_0t7
private theorem n9388_0_0j8 : SpanFeatureComponent (atomOwner ⟨9388,by decide⟩) 135 (⟨479554559,707788800,by decide,by decide⟩ : ℚ) (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9388_0_0v (by simp) n9388_0_0t8
private theorem n9388_0_0j9 : SpanFeatureComponent (atomOwner ⟨9388,by decide⟩) 135 (⟨479554559,707788800,by decide,by decide⟩ : ℚ) (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9388_0_0v (by simp) n9388_0_0t9
private theorem n9388_0_0j4 : SpanFeatureComponent (atomOwner ⟨9388,by decide⟩) 135 (⟨479554559,707788800,by decide,by decide⟩ : ℚ) (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9388_valid endpointValue9389_valid endpointPass9388_4
private theorem n9388_0_0j10 : SpanFeatureComponent (atomOwner ⟨9388,by decide⟩) 135 (⟨479554559,707788800,by decide,by decide⟩ : ℚ) (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9388_valid endpointValue9389_valid endpointPass9388_10
theorem atomReplay9388 : Numerics.SpanFeatureBounds (atomOwner ⟨9388,by decide⟩) (atomSpan ⟨9388,by decide⟩) (atomLeft ⟨9388,by decide⟩) (atomRight ⟨9388,by decide⟩) := by
  have hs : atomSpan ⟨9388,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9388,by decide⟩ = (⟨479554559,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9388,by decide⟩ = (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9388_0_0j0
  · exact n9388_0_0j1
  · exact n9388_0_0j2
  · exact n9388_0_0j3
  · exact n9388_0_0j4
  · exact n9388_0_0j5
  · exact n9388_0_0j6
  · exact n9388_0_0j7
  · exact n9388_0_0j8
  · exact n9388_0_0j9
  · exact n9388_0_0j10
private theorem n9389_0_0j0 : SpanFeatureComponent (atomOwner ⟨9389,by decide⟩) 135 (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) (⟨28418867,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9389_0_0v (by simp) n9389_0_0t0
private theorem n9389_0_0j1 : SpanFeatureComponent (atomOwner ⟨9389,by decide⟩) 135 (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) (⟨28418867,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9389_0_0v (by simp) n9389_0_0t1
private theorem n9389_0_0j2 : SpanFeatureComponent (atomOwner ⟨9389,by decide⟩) 135 (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) (⟨28418867,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9389_0_0v (by simp) n9389_0_0t2
private theorem n9389_0_0j3 : SpanFeatureComponent (atomOwner ⟨9389,by decide⟩) 135 (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) (⟨28418867,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9389_0_0v (by simp) n9389_0_0t3
private theorem n9389_0_0j5 : SpanFeatureComponent (atomOwner ⟨9389,by decide⟩) 135 (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) (⟨28418867,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9389_0_0v (by simp) n9389_0_0t5
private theorem n9389_0_0j6 : SpanFeatureComponent (atomOwner ⟨9389,by decide⟩) 135 (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) (⟨28418867,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9389_0_0v (fun _ => activeSpan135) n9389_0_0t6
private theorem n9389_0_0j7 : SpanFeatureComponent (atomOwner ⟨9389,by decide⟩) 135 (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) (⟨28418867,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9389_0_0v (by simp) n9389_0_0t7
private theorem n9389_0_0j8 : SpanFeatureComponent (atomOwner ⟨9389,by decide⟩) 135 (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) (⟨28418867,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9389_0_0v (by simp) n9389_0_0t8
private theorem n9389_0_0j9 : SpanFeatureComponent (atomOwner ⟨9389,by decide⟩) 135 (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) (⟨28418867,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9389_0_0v (by simp) n9389_0_0t9
private theorem n9389_0_0j4 : SpanFeatureComponent (atomOwner ⟨9389,by decide⟩) 135 (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) (⟨28418867,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9389_valid endpointValue9390_valid endpointPass9389_4
private theorem n9389_0_0j10 : SpanFeatureComponent (atomOwner ⟨9389,by decide⟩) 135 (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) (⟨28418867,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9389_valid endpointValue9390_valid endpointPass9389_10
theorem atomReplay9389 : Numerics.SpanFeatureBounds (atomOwner ⟨9389,by decide⟩) (atomSpan ⟨9389,by decide⟩) (atomLeft ⟨9389,by decide⟩) (atomRight ⟨9389,by decide⟩) := by
  have hs : atomSpan ⟨9389,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9389,by decide⟩ = (⟨30691934083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9389,by decide⟩ = (⟨28418867,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9389_0_0j0
  · exact n9389_0_0j1
  · exact n9389_0_0j2
  · exact n9389_0_0j3
  · exact n9389_0_0j4
  · exact n9389_0_0j5
  · exact n9389_0_0j6
  · exact n9389_0_0j7
  · exact n9389_0_0j8
  · exact n9389_0_0j9
  · exact n9389_0_0j10
private theorem n9390_0_0j0 : SpanFeatureComponent (atomOwner ⟨9390,by decide⟩) 135 (⟨28418867,41943040,by decide,by decide⟩ : ℚ) (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9390_0_0v (by simp) n9390_0_0t0
private theorem n9390_0_0j1 : SpanFeatureComponent (atomOwner ⟨9390,by decide⟩) 135 (⟨28418867,41943040,by decide,by decide⟩ : ℚ) (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9390_0_0v (by simp) n9390_0_0t1
private theorem n9390_0_0j2 : SpanFeatureComponent (atomOwner ⟨9390,by decide⟩) 135 (⟨28418867,41943040,by decide,by decide⟩ : ℚ) (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9390_0_0v (by simp) n9390_0_0t2
private theorem n9390_0_0j3 : SpanFeatureComponent (atomOwner ⟨9390,by decide⟩) 135 (⟨28418867,41943040,by decide,by decide⟩ : ℚ) (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9390_0_0v (by simp) n9390_0_0t3
private theorem n9390_0_0j5 : SpanFeatureComponent (atomOwner ⟨9390,by decide⟩) 135 (⟨28418867,41943040,by decide,by decide⟩ : ℚ) (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9390_0_0v (by simp) n9390_0_0t5
private theorem n9390_0_0j6 : SpanFeatureComponent (atomOwner ⟨9390,by decide⟩) 135 (⟨28418867,41943040,by decide,by decide⟩ : ℚ) (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9390_0_0v (fun _ => activeSpan135) n9390_0_0t6
private theorem n9390_0_0j7 : SpanFeatureComponent (atomOwner ⟨9390,by decide⟩) 135 (⟨28418867,41943040,by decide,by decide⟩ : ℚ) (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9390_0_0v (by simp) n9390_0_0t7
private theorem n9390_0_0j8 : SpanFeatureComponent (atomOwner ⟨9390,by decide⟩) 135 (⟨28418867,41943040,by decide,by decide⟩ : ℚ) (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9390_0_0v (by simp) n9390_0_0t8
private theorem n9390_0_0j9 : SpanFeatureComponent (atomOwner ⟨9390,by decide⟩) 135 (⟨28418867,41943040,by decide,by decide⟩ : ℚ) (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9390_0_0v (by simp) n9390_0_0t9
private theorem n9390_0_0j4 : SpanFeatureComponent (atomOwner ⟨9390,by decide⟩) 135 (⟨28418867,41943040,by decide,by decide⟩ : ℚ) (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9390_valid endpointValue9391_valid endpointPass9390_4
private theorem n9390_0_0j10 : SpanFeatureComponent (atomOwner ⟨9390,by decide⟩) 135 (⟨28418867,41943040,by decide,by decide⟩ : ℚ) (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9390_valid endpointValue9391_valid endpointPass9390_10
theorem atomReplay9390 : Numerics.SpanFeatureBounds (atomOwner ⟨9390,by decide⟩) (atomSpan ⟨9390,by decide⟩) (atomLeft ⟨9390,by decide⟩) (atomRight ⟨9390,by decide⟩) := by
  have hs : atomSpan ⟨9390,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9390,by decide⟩ = (⟨28418867,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9390,by decide⟩ = (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9390_0_0j0
  · exact n9390_0_0j1
  · exact n9390_0_0j2
  · exact n9390_0_0j3
  · exact n9390_0_0j4
  · exact n9390_0_0j5
  · exact n9390_0_0j6
  · exact n9390_0_0j7
  · exact n9390_0_0j8
  · exact n9390_0_0j9
  · exact n9390_0_0j10
private theorem n9391_0_0j0 : SpanFeatureComponent (atomOwner ⟨9391,by decide⟩) 135 (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) (⟨2397911,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9391_0_0v (by simp) n9391_0_0t0
private theorem n9391_0_0j1 : SpanFeatureComponent (atomOwner ⟨9391,by decide⟩) 135 (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) (⟨2397911,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9391_0_0v (by simp) n9391_0_0t1
private theorem n9391_0_0j2 : SpanFeatureComponent (atomOwner ⟨9391,by decide⟩) 135 (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) (⟨2397911,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9391_0_0v (by simp) n9391_0_0t2
private theorem n9391_0_0j3 : SpanFeatureComponent (atomOwner ⟨9391,by decide⟩) 135 (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) (⟨2397911,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9391_0_0v (by simp) n9391_0_0t3
private theorem n9391_0_0j5 : SpanFeatureComponent (atomOwner ⟨9391,by decide⟩) 135 (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) (⟨2397911,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9391_0_0v (by simp) n9391_0_0t5
private theorem n9391_0_0j6 : SpanFeatureComponent (atomOwner ⟨9391,by decide⟩) 135 (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) (⟨2397911,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9391_0_0v (fun _ => activeSpan135) n9391_0_0t6
private theorem n9391_0_0j7 : SpanFeatureComponent (atomOwner ⟨9391,by decide⟩) 135 (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) (⟨2397911,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9391_0_0v (by simp) n9391_0_0t7
private theorem n9391_0_0j8 : SpanFeatureComponent (atomOwner ⟨9391,by decide⟩) 135 (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) (⟨2397911,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9391_0_0v (by simp) n9391_0_0t8
private theorem n9391_0_0j9 : SpanFeatureComponent (atomOwner ⟨9391,by decide⟩) 135 (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) (⟨2397911,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9391_0_0v (by simp) n9391_0_0t9
private theorem n9391_0_0j4 : SpanFeatureComponent (atomOwner ⟨9391,by decide⟩) 135 (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) (⟨2397911,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9391_valid endpointValue9392_valid endpointPass9391_4
private theorem n9391_0_0j10 : SpanFeatureComponent (atomOwner ⟨9391,by decide⟩) 135 (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) (⟨2397911,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9391_valid endpointValue9392_valid endpointPass9391_10
theorem atomReplay9391 : Numerics.SpanFeatureBounds (atomOwner ⟨9391,by decide⟩) (atomSpan ⟨9391,by decide⟩) (atomLeft ⟨9391,by decide⟩) (atomRight ⟨9391,by decide⟩) := by
  have hs : atomSpan ⟨9391,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9391,by decide⟩ = (⟨30692818601,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9391,by decide⟩ = (⟨2397911,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9391_0_0j0
  · exact n9391_0_0j1
  · exact n9391_0_0j2
  · exact n9391_0_0j3
  · exact n9391_0_0j4
  · exact n9391_0_0j5
  · exact n9391_0_0j6
  · exact n9391_0_0j7
  · exact n9391_0_0j8
  · exact n9391_0_0j9
  · exact n9391_0_0j10
private theorem n9392_0_0j0 : SpanFeatureComponent (atomOwner ⟨9392,by decide⟩) 135 (⟨2397911,3538944,by decide,by decide⟩ : ℚ) (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9392_0_0v (by simp) n9392_0_0t0
private theorem n9392_0_0j1 : SpanFeatureComponent (atomOwner ⟨9392,by decide⟩) 135 (⟨2397911,3538944,by decide,by decide⟩ : ℚ) (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9392_0_0v (by simp) n9392_0_0t1
private theorem n9392_0_0j2 : SpanFeatureComponent (atomOwner ⟨9392,by decide⟩) 135 (⟨2397911,3538944,by decide,by decide⟩ : ℚ) (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9392_0_0v (by simp) n9392_0_0t2
private theorem n9392_0_0j3 : SpanFeatureComponent (atomOwner ⟨9392,by decide⟩) 135 (⟨2397911,3538944,by decide,by decide⟩ : ℚ) (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9392_0_0v (by simp) n9392_0_0t3
private theorem n9392_0_0j5 : SpanFeatureComponent (atomOwner ⟨9392,by decide⟩) 135 (⟨2397911,3538944,by decide,by decide⟩ : ℚ) (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9392_0_0v (by simp) n9392_0_0t5
private theorem n9392_0_0j6 : SpanFeatureComponent (atomOwner ⟨9392,by decide⟩) 135 (⟨2397911,3538944,by decide,by decide⟩ : ℚ) (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9392_0_0v (fun _ => activeSpan135) n9392_0_0t6
private theorem n9392_0_0j7 : SpanFeatureComponent (atomOwner ⟨9392,by decide⟩) 135 (⟨2397911,3538944,by decide,by decide⟩ : ℚ) (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9392_0_0v (by simp) n9392_0_0t7
private theorem n9392_0_0j8 : SpanFeatureComponent (atomOwner ⟨9392,by decide⟩) 135 (⟨2397911,3538944,by decide,by decide⟩ : ℚ) (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9392_0_0v (by simp) n9392_0_0t8
private theorem n9392_0_0j9 : SpanFeatureComponent (atomOwner ⟨9392,by decide⟩) 135 (⟨2397911,3538944,by decide,by decide⟩ : ℚ) (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9392_0_0v (by simp) n9392_0_0t9
private theorem n9392_0_0j4 : SpanFeatureComponent (atomOwner ⟨9392,by decide⟩) 135 (⟨2397911,3538944,by decide,by decide⟩ : ℚ) (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9392_valid endpointValue9393_valid endpointPass9392_4
private theorem n9392_0_0j10 : SpanFeatureComponent (atomOwner ⟨9392,by decide⟩) 135 (⟨2397911,3538944,by decide,by decide⟩ : ℚ) (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9392_valid endpointValue9393_valid endpointPass9392_10
theorem atomReplay9392 : Numerics.SpanFeatureBounds (atomOwner ⟨9392,by decide⟩) (atomSpan ⟨9392,by decide⟩) (atomLeft ⟨9392,by decide⟩) (atomRight ⟨9392,by decide⟩) := by
  have hs : atomSpan ⟨9392,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9392,by decide⟩ = (⟨2397911,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9392,by decide⟩ = (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9392_0_0j0
  · exact n9392_0_0j1
  · exact n9392_0_0j2
  · exact n9392_0_0j3
  · exact n9392_0_0j4
  · exact n9392_0_0j5
  · exact n9392_0_0j6
  · exact n9392_0_0j7
  · exact n9392_0_0j8
  · exact n9392_0_0j9
  · exact n9392_0_0j10
private theorem n9393_0_0j0 : SpanFeatureComponent (atomOwner ⟨9393,by decide⟩) 135 (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9393_0_0v (by simp) n9393_0_0t0
private theorem n9393_0_0j1 : SpanFeatureComponent (atomOwner ⟨9393,by decide⟩) 135 (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9393_0_0v (by simp) n9393_0_0t1
private theorem n9393_0_0j2 : SpanFeatureComponent (atomOwner ⟨9393,by decide⟩) 135 (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9393_0_0v (by simp) n9393_0_0t2
private theorem n9393_0_0j3 : SpanFeatureComponent (atomOwner ⟨9393,by decide⟩) 135 (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9393_0_0v (by simp) n9393_0_0t3
private theorem n9393_0_0j5 : SpanFeatureComponent (atomOwner ⟨9393,by decide⟩) 135 (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9393_0_0v (by simp) n9393_0_0t5
private theorem n9393_0_0j6 : SpanFeatureComponent (atomOwner ⟨9393,by decide⟩) 135 (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9393_0_0v (fun _ => activeSpan135) n9393_0_0t6
private theorem n9393_0_0j7 : SpanFeatureComponent (atomOwner ⟨9393,by decide⟩) 135 (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9393_0_0v (by simp) n9393_0_0t7
private theorem n9393_0_0j8 : SpanFeatureComponent (atomOwner ⟨9393,by decide⟩) 135 (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9393_0_0v (by simp) n9393_0_0t8
private theorem n9393_0_0j9 : SpanFeatureComponent (atomOwner ⟨9393,by decide⟩) 135 (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9393_0_0v (by simp) n9393_0_0t9
private theorem n9393_0_0j4 : SpanFeatureComponent (atomOwner ⟨9393,by decide⟩) 135 (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9393_valid endpointValue9394_valid endpointPass9393_4
private theorem n9393_0_0j10 : SpanFeatureComponent (atomOwner ⟨9393,by decide⟩) 135 (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9393_valid endpointValue9394_valid endpointPass9393_10
theorem atomReplay9393 : Numerics.SpanFeatureBounds (atomOwner ⟨9393,by decide⟩) (atomSpan ⟨9393,by decide⟩) (atomLeft ⟨9393,by decide⟩) (atomRight ⟨9393,by decide⟩) := by
  have hs : atomSpan ⟨9393,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9393,by decide⟩ = (⟨1136803813,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9393,by decide⟩ = (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9393_0_0j0
  · exact n9393_0_0j1
  · exact n9393_0_0j2
  · exact n9393_0_0j3
  · exact n9393_0_0j4
  · exact n9393_0_0j5
  · exact n9393_0_0j6
  · exact n9393_0_0j7
  · exact n9393_0_0j8
  · exact n9393_0_0j9
  · exact n9393_0_0j10
private theorem n9394_0_0j0 : SpanFeatureComponent (atomOwner ⟨9394,by decide⟩) 135 (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9394_0_0v (by simp) n9394_0_0t0
private theorem n9394_0_0j1 : SpanFeatureComponent (atomOwner ⟨9394,by decide⟩) 135 (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9394_0_0v (by simp) n9394_0_0t1
private theorem n9394_0_0j2 : SpanFeatureComponent (atomOwner ⟨9394,by decide⟩) 135 (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9394_0_0v (by simp) n9394_0_0t2
private theorem n9394_0_0j3 : SpanFeatureComponent (atomOwner ⟨9394,by decide⟩) 135 (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9394_0_0v (by simp) n9394_0_0t3
private theorem n9394_0_0j5 : SpanFeatureComponent (atomOwner ⟨9394,by decide⟩) 135 (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9394_0_0v (by simp) n9394_0_0t5
private theorem n9394_0_0j6 : SpanFeatureComponent (atomOwner ⟨9394,by decide⟩) 135 (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9394_0_0v (fun _ => activeSpan135) n9394_0_0t6
private theorem n9394_0_0j7 : SpanFeatureComponent (atomOwner ⟨9394,by decide⟩) 135 (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9394_0_0v (by simp) n9394_0_0t7
private theorem n9394_0_0j8 : SpanFeatureComponent (atomOwner ⟨9394,by decide⟩) 135 (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9394_0_0v (by simp) n9394_0_0t8
private theorem n9394_0_0j9 : SpanFeatureComponent (atomOwner ⟨9394,by decide⟩) 135 (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9394_0_0v (by simp) n9394_0_0t9
private theorem n9394_0_0j4 : SpanFeatureComponent (atomOwner ⟨9394,by decide⟩) 135 (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9394_valid endpointValue9395_valid endpointPass9394_4
private theorem n9394_0_0j10 : SpanFeatureComponent (atomOwner ⟨9394,by decide⟩) 135 (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9394_valid endpointValue9395_valid endpointPass9394_10
theorem atomReplay9394 : Numerics.SpanFeatureBounds (atomOwner ⟨9394,by decide⟩) (atomSpan ⟨9394,by decide⟩) (atomLeft ⟨9394,by decide⟩) (atomRight ⟨9394,by decide⟩) := by
  have hs : atomSpan ⟨9394,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9394,by decide⟩ = (⟨3836768131,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9394,by decide⟩ = (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9394_0_0j0
  · exact n9394_0_0j1
  · exact n9394_0_0j2
  · exact n9394_0_0j3
  · exact n9394_0_0j4
  · exact n9394_0_0j5
  · exact n9394_0_0j6
  · exact n9394_0_0j7
  · exact n9394_0_0j8
  · exact n9394_0_0j9
  · exact n9394_0_0j10
private theorem n9395_0_0j0 : SpanFeatureComponent (atomOwner ⟨9395,by decide⟩) 135 (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) (⟨17763327,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9395_0_0v (by simp) n9395_0_0t0
private theorem n9395_0_0j1 : SpanFeatureComponent (atomOwner ⟨9395,by decide⟩) 135 (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) (⟨17763327,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9395_0_0v (by simp) n9395_0_0t1
private theorem n9395_0_0j2 : SpanFeatureComponent (atomOwner ⟨9395,by decide⟩) 135 (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) (⟨17763327,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9395_0_0v (by simp) n9395_0_0t2
private theorem n9395_0_0j3 : SpanFeatureComponent (atomOwner ⟨9395,by decide⟩) 135 (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) (⟨17763327,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9395_0_0v (by simp) n9395_0_0t3
private theorem n9395_0_0j5 : SpanFeatureComponent (atomOwner ⟨9395,by decide⟩) 135 (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) (⟨17763327,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9395_0_0v (by simp) n9395_0_0t5
private theorem n9395_0_0j6 : SpanFeatureComponent (atomOwner ⟨9395,by decide⟩) 135 (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) (⟨17763327,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9395_0_0v (fun _ => activeSpan135) n9395_0_0t6
private theorem n9395_0_0j7 : SpanFeatureComponent (atomOwner ⟨9395,by decide⟩) 135 (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) (⟨17763327,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9395_0_0v (by simp) n9395_0_0t7
private theorem n9395_0_0j8 : SpanFeatureComponent (atomOwner ⟨9395,by decide⟩) 135 (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) (⟨17763327,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9395_0_0v (by simp) n9395_0_0t8
private theorem n9395_0_0j9 : SpanFeatureComponent (atomOwner ⟨9395,by decide⟩) 135 (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) (⟨17763327,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9395_0_0v (by simp) n9395_0_0t9
private theorem n9395_0_0j4 : SpanFeatureComponent (atomOwner ⟨9395,by decide⟩) 135 (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) (⟨17763327,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9395_valid endpointValue9396_valid endpointPass9395_4
private theorem n9395_0_0j10 : SpanFeatureComponent (atomOwner ⟨9395,by decide⟩) 135 (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) (⟨17763327,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9395_valid endpointValue9396_valid endpointPass9395_10
theorem atomReplay9395 : Numerics.SpanFeatureBounds (atomOwner ⟨9395,by decide⟩) (atomSpan ⟨9395,by decide⟩) (atomLeft ⟨9395,by decide⟩) (atomRight ⟨9395,by decide⟩) := by
  have hs : atomSpan ⟨9395,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9395,by decide⟩ = (⟨6138917417,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9395,by decide⟩ = (⟨17763327,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9395_0_0j0
  · exact n9395_0_0j1
  · exact n9395_0_0j2
  · exact n9395_0_0j3
  · exact n9395_0_0j4
  · exact n9395_0_0j5
  · exact n9395_0_0j6
  · exact n9395_0_0j7
  · exact n9395_0_0j8
  · exact n9395_0_0j9
  · exact n9395_0_0j10
private theorem n9396_0_0j0 : SpanFeatureComponent (atomOwner ⟨9396,by decide⟩) 135 (⟨17763327,26214400,by decide,by decide⟩ : ℚ) (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9396_0_0v (by simp) n9396_0_0t0
private theorem n9396_0_0j1 : SpanFeatureComponent (atomOwner ⟨9396,by decide⟩) 135 (⟨17763327,26214400,by decide,by decide⟩ : ℚ) (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9396_0_0v (by simp) n9396_0_0t1
private theorem n9396_0_0j2 : SpanFeatureComponent (atomOwner ⟨9396,by decide⟩) 135 (⟨17763327,26214400,by decide,by decide⟩ : ℚ) (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9396_0_0v (by simp) n9396_0_0t2
private theorem n9396_0_0j3 : SpanFeatureComponent (atomOwner ⟨9396,by decide⟩) 135 (⟨17763327,26214400,by decide,by decide⟩ : ℚ) (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9396_0_0v (by simp) n9396_0_0t3
private theorem n9396_0_0j5 : SpanFeatureComponent (atomOwner ⟨9396,by decide⟩) 135 (⟨17763327,26214400,by decide,by decide⟩ : ℚ) (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9396_0_0v (by simp) n9396_0_0t5
private theorem n9396_0_0j6 : SpanFeatureComponent (atomOwner ⟨9396,by decide⟩) 135 (⟨17763327,26214400,by decide,by decide⟩ : ℚ) (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9396_0_0v (fun _ => activeSpan135) n9396_0_0t6
private theorem n9396_0_0j7 : SpanFeatureComponent (atomOwner ⟨9396,by decide⟩) 135 (⟨17763327,26214400,by decide,by decide⟩ : ℚ) (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9396_0_0v (by simp) n9396_0_0t7
private theorem n9396_0_0j8 : SpanFeatureComponent (atomOwner ⟨9396,by decide⟩) 135 (⟨17763327,26214400,by decide,by decide⟩ : ℚ) (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9396_0_0v (by simp) n9396_0_0t8
private theorem n9396_0_0j9 : SpanFeatureComponent (atomOwner ⟨9396,by decide⟩) 135 (⟨17763327,26214400,by decide,by decide⟩ : ℚ) (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9396_0_0v (by simp) n9396_0_0t9
private theorem n9396_0_0j4 : SpanFeatureComponent (atomOwner ⟨9396,by decide⟩) 135 (⟨17763327,26214400,by decide,by decide⟩ : ℚ) (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9396_valid endpointValue9397_valid endpointPass9396_4
private theorem n9396_0_0j10 : SpanFeatureComponent (atomOwner ⟨9396,by decide⟩) 135 (⟨17763327,26214400,by decide,by decide⟩ : ℚ) (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9396_valid endpointValue9397_valid endpointPass9396_10
theorem atomReplay9396 : Numerics.SpanFeatureBounds (atomOwner ⟨9396,by decide⟩) (atomSpan ⟨9396,by decide⟩) (atomLeft ⟨9396,by decide⟩) (atomRight ⟨9396,by decide⟩) := by
  have hs : atomSpan ⟨9396,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9396,by decide⟩ = (⟨17763327,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9396,by decide⟩ = (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9396_0_0j0
  · exact n9396_0_0j1
  · exact n9396_0_0j2
  · exact n9396_0_0j3
  · exact n9396_0_0j4
  · exact n9396_0_0j5
  · exact n9396_0_0j6
  · exact n9396_0_0j7
  · exact n9396_0_0j8
  · exact n9396_0_0j9
  · exact n9396_0_0j10
private theorem n9397_0_0j0 : SpanFeatureComponent (atomOwner ⟨9397,by decide⟩) 135 (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9397_0_0v (by simp) n9397_0_0t0
private theorem n9397_0_0j1 : SpanFeatureComponent (atomOwner ⟨9397,by decide⟩) 135 (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9397_0_0v (by simp) n9397_0_0t1
private theorem n9397_0_0j2 : SpanFeatureComponent (atomOwner ⟨9397,by decide⟩) 135 (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9397_0_0v (by simp) n9397_0_0t2
private theorem n9397_0_0j3 : SpanFeatureComponent (atomOwner ⟨9397,by decide⟩) 135 (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9397_0_0v (by simp) n9397_0_0t3
private theorem n9397_0_0j5 : SpanFeatureComponent (atomOwner ⟨9397,by decide⟩) 135 (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9397_0_0v (by simp) n9397_0_0t5
private theorem n9397_0_0j6 : SpanFeatureComponent (atomOwner ⟨9397,by decide⟩) 135 (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9397_0_0v (fun _ => activeSpan135) n9397_0_0t6
private theorem n9397_0_0j7 : SpanFeatureComponent (atomOwner ⟨9397,by decide⟩) 135 (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9397_0_0v (by simp) n9397_0_0t7
private theorem n9397_0_0j8 : SpanFeatureComponent (atomOwner ⟨9397,by decide⟩) 135 (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9397_0_0v (by simp) n9397_0_0t8
private theorem n9397_0_0j9 : SpanFeatureComponent (atomOwner ⟨9397,by decide⟩) 135 (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9397_0_0v (by simp) n9397_0_0t9
private theorem n9397_0_0j4 : SpanFeatureComponent (atomOwner ⟨9397,by decide⟩) 135 (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9397_valid endpointValue9398_valid endpointPass9397_4
private theorem n9397_0_0j10 : SpanFeatureComponent (atomOwner ⟨9397,by decide⟩) 135 (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9397_valid endpointValue9398_valid endpointPass9397_10
theorem atomReplay9397 : Numerics.SpanFeatureBounds (atomOwner ⟨9397,by decide⟩) (atomSpan ⟨9397,by decide⟩) (atomLeft ⟨9397,by decide⟩) (atomRight ⟨9397,by decide⟩) := by
  have hs : atomSpan ⟨9397,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9397,by decide⟩ = (⟨6139094191,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9397,by decide⟩ = (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9397_0_0j0
  · exact n9397_0_0j1
  · exact n9397_0_0j2
  · exact n9397_0_0j3
  · exact n9397_0_0j4
  · exact n9397_0_0j5
  · exact n9397_0_0j6
  · exact n9397_0_0j7
  · exact n9397_0_0j8
  · exact n9397_0_0j9
  · exact n9397_0_0j10
private theorem n9398_0_0j0 : SpanFeatureComponent (atomOwner ⟨9398,by decide⟩) 135 (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9398_0_0v (by simp) n9398_0_0t0
private theorem n9398_0_0j1 : SpanFeatureComponent (atomOwner ⟨9398,by decide⟩) 135 (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9398_0_0v (by simp) n9398_0_0t1
private theorem n9398_0_0j2 : SpanFeatureComponent (atomOwner ⟨9398,by decide⟩) 135 (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9398_0_0v (by simp) n9398_0_0t2
private theorem n9398_0_0j3 : SpanFeatureComponent (atomOwner ⟨9398,by decide⟩) 135 (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9398_0_0v (by simp) n9398_0_0t3
private theorem n9398_0_0j5 : SpanFeatureComponent (atomOwner ⟨9398,by decide⟩) 135 (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9398_0_0v (by simp) n9398_0_0t5
private theorem n9398_0_0j6 : SpanFeatureComponent (atomOwner ⟨9398,by decide⟩) 135 (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9398_0_0v (fun _ => activeSpan135) n9398_0_0t6
private theorem n9398_0_0j7 : SpanFeatureComponent (atomOwner ⟨9398,by decide⟩) 135 (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9398_0_0v (by simp) n9398_0_0t7
private theorem n9398_0_0j8 : SpanFeatureComponent (atomOwner ⟨9398,by decide⟩) 135 (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9398_0_0v (by simp) n9398_0_0t8
private theorem n9398_0_0j9 : SpanFeatureComponent (atomOwner ⟨9398,by decide⟩) 135 (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9398_0_0v (by simp) n9398_0_0t9
private theorem n9398_0_0j4 : SpanFeatureComponent (atomOwner ⟨9398,by decide⟩) 135 (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9398_valid endpointValue9399_valid endpointPass9398_4
private theorem n9398_0_0j10 : SpanFeatureComponent (atomOwner ⟨9398,by decide⟩) 135 (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9398_valid endpointValue9399_valid endpointPass9398_10
theorem atomReplay9398 : Numerics.SpanFeatureBounds (atomOwner ⟨9398,by decide⟩) (atomSpan ⟨9398,by decide⟩) (atomLeft ⟨9398,by decide⟩) (atomRight ⟨9398,by decide⟩) := by
  have hs : atomSpan ⟨9398,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9398,by decide⟩ = (⟨3836989097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9398,by decide⟩ = (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9398_0_0j0
  · exact n9398_0_0j1
  · exact n9398_0_0j2
  · exact n9398_0_0j3
  · exact n9398_0_0j4
  · exact n9398_0_0j5
  · exact n9398_0_0j6
  · exact n9398_0_0j7
  · exact n9398_0_0j8
  · exact n9398_0_0j9
  · exact n9398_0_0j10
private theorem n9399_0_0j0 : SpanFeatureComponent (atomOwner ⟨9399,by decide⟩) 135 (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) (⟨1498867,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9399_0_0v (by simp) n9399_0_0t0
private theorem n9399_0_0j1 : SpanFeatureComponent (atomOwner ⟨9399,by decide⟩) 135 (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) (⟨1498867,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9399_0_0v (by simp) n9399_0_0t1
private theorem n9399_0_0j2 : SpanFeatureComponent (atomOwner ⟨9399,by decide⟩) 135 (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) (⟨1498867,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9399_0_0v (by simp) n9399_0_0t2
private theorem n9399_0_0j3 : SpanFeatureComponent (atomOwner ⟨9399,by decide⟩) 135 (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) (⟨1498867,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9399_0_0v (by simp) n9399_0_0t3
private theorem n9399_0_0j5 : SpanFeatureComponent (atomOwner ⟨9399,by decide⟩) 135 (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) (⟨1498867,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9399_0_0v (by simp) n9399_0_0t5
private theorem n9399_0_0j6 : SpanFeatureComponent (atomOwner ⟨9399,by decide⟩) 135 (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) (⟨1498867,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9399_0_0v (fun _ => activeSpan135) n9399_0_0t6
private theorem n9399_0_0j7 : SpanFeatureComponent (atomOwner ⟨9399,by decide⟩) 135 (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) (⟨1498867,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9399_0_0v (by simp) n9399_0_0t7
private theorem n9399_0_0j8 : SpanFeatureComponent (atomOwner ⟨9399,by decide⟩) 135 (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) (⟨1498867,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9399_0_0v (by simp) n9399_0_0t8
private theorem n9399_0_0j9 : SpanFeatureComponent (atomOwner ⟨9399,by decide⟩) 135 (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) (⟨1498867,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9399_0_0v (by simp) n9399_0_0t9
private theorem n9399_0_0j4 : SpanFeatureComponent (atomOwner ⟨9399,by decide⟩) 135 (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) (⟨1498867,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9399_valid endpointValue9400_valid endpointPass9399_4
private theorem n9399_0_0j10 : SpanFeatureComponent (atomOwner ⟨9399,by decide⟩) 135 (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) (⟨1498867,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9399_valid endpointValue9400_valid endpointPass9399_10
theorem atomReplay9399 : Numerics.SpanFeatureBounds (atomOwner ⟨9399,by decide⟩) (atomSpan ⟨9399,by decide⟩) (atomLeft ⟨9399,by decide⟩) (atomRight ⟨9399,by decide⟩) := by
  have hs : atomSpan ⟨9399,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9399,by decide⟩ = (⟨1136902019,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9399,by decide⟩ = (⟨1498867,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9399_0_0j0
  · exact n9399_0_0j1
  · exact n9399_0_0j2
  · exact n9399_0_0j3
  · exact n9399_0_0j4
  · exact n9399_0_0j5
  · exact n9399_0_0j6
  · exact n9399_0_0j7
  · exact n9399_0_0j8
  · exact n9399_0_0j9
  · exact n9399_0_0j10
private theorem n9400_0_0j0 : SpanFeatureComponent (atomOwner ⟨9400,by decide⟩) 135 (⟨1498867,2211840,by decide,by decide⟩ : ℚ) (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9400_0_0v (by simp) n9400_0_0t0
private theorem n9400_0_0j1 : SpanFeatureComponent (atomOwner ⟨9400,by decide⟩) 135 (⟨1498867,2211840,by decide,by decide⟩ : ℚ) (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9400_0_0v (by simp) n9400_0_0t1
private theorem n9400_0_0j2 : SpanFeatureComponent (atomOwner ⟨9400,by decide⟩) 135 (⟨1498867,2211840,by decide,by decide⟩ : ℚ) (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9400_0_0v (by simp) n9400_0_0t2
private theorem n9400_0_0j3 : SpanFeatureComponent (atomOwner ⟨9400,by decide⟩) 135 (⟨1498867,2211840,by decide,by decide⟩ : ℚ) (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9400_0_0v (by simp) n9400_0_0t3
private theorem n9400_0_0j5 : SpanFeatureComponent (atomOwner ⟨9400,by decide⟩) 135 (⟨1498867,2211840,by decide,by decide⟩ : ℚ) (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9400_0_0v (by simp) n9400_0_0t5
private theorem n9400_0_0j6 : SpanFeatureComponent (atomOwner ⟨9400,by decide⟩) 135 (⟨1498867,2211840,by decide,by decide⟩ : ℚ) (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9400_0_0v (fun _ => activeSpan135) n9400_0_0t6
private theorem n9400_0_0j7 : SpanFeatureComponent (atomOwner ⟨9400,by decide⟩) 135 (⟨1498867,2211840,by decide,by decide⟩ : ℚ) (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9400_0_0v (by simp) n9400_0_0t7
private theorem n9400_0_0j8 : SpanFeatureComponent (atomOwner ⟨9400,by decide⟩) 135 (⟨1498867,2211840,by decide,by decide⟩ : ℚ) (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9400_0_0v (by simp) n9400_0_0t8
private theorem n9400_0_0j9 : SpanFeatureComponent (atomOwner ⟨9400,by decide⟩) 135 (⟨1498867,2211840,by decide,by decide⟩ : ℚ) (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9400_0_0v (by simp) n9400_0_0t9
private theorem n9400_0_0j4 : SpanFeatureComponent (atomOwner ⟨9400,by decide⟩) 135 (⟨1498867,2211840,by decide,by decide⟩ : ℚ) (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9400_valid endpointValue9401_valid endpointPass9400_4
private theorem n9400_0_0j10 : SpanFeatureComponent (atomOwner ⟨9400,by decide⟩) 135 (⟨1498867,2211840,by decide,by decide⟩ : ℚ) (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9400_valid endpointValue9401_valid endpointPass9400_10
theorem atomReplay9400 : Numerics.SpanFeatureBounds (atomOwner ⟨9400,by decide⟩) (atomSpan ⟨9400,by decide⟩) (atomLeft ⟨9400,by decide⟩) (atomRight ⟨9400,by decide⟩) := by
  have hs : atomSpan ⟨9400,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9400,by decide⟩ = (⟨1498867,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9400,by decide⟩ = (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9400_0_0j0
  · exact n9400_0_0j1
  · exact n9400_0_0j2
  · exact n9400_0_0j3
  · exact n9400_0_0j4
  · exact n9400_0_0j5
  · exact n9400_0_0j6
  · exact n9400_0_0j7
  · exact n9400_0_0j8
  · exact n9400_0_0j9
  · exact n9400_0_0j10
private theorem n9401_0_0j0 : SpanFeatureComponent (atomOwner ⟨9401,by decide⟩) 135 (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) (⟨28423777,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9401_0_0v (by simp) n9401_0_0t0
private theorem n9401_0_0j1 : SpanFeatureComponent (atomOwner ⟨9401,by decide⟩) 135 (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) (⟨28423777,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9401_0_0v (by simp) n9401_0_0t1
private theorem n9401_0_0j2 : SpanFeatureComponent (atomOwner ⟨9401,by decide⟩) 135 (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) (⟨28423777,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9401_0_0v (by simp) n9401_0_0t2
private theorem n9401_0_0j3 : SpanFeatureComponent (atomOwner ⟨9401,by decide⟩) 135 (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) (⟨28423777,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9401_0_0v (by simp) n9401_0_0t3
private theorem n9401_0_0j5 : SpanFeatureComponent (atomOwner ⟨9401,by decide⟩) 135 (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) (⟨28423777,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9401_0_0v (by simp) n9401_0_0t5
private theorem n9401_0_0j6 : SpanFeatureComponent (atomOwner ⟨9401,by decide⟩) 135 (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) (⟨28423777,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9401_0_0v (fun _ => activeSpan135) n9401_0_0t6
private theorem n9401_0_0j7 : SpanFeatureComponent (atomOwner ⟨9401,by decide⟩) 135 (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) (⟨28423777,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9401_0_0v (by simp) n9401_0_0t7
private theorem n9401_0_0j8 : SpanFeatureComponent (atomOwner ⟨9401,by decide⟩) 135 (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) (⟨28423777,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9401_0_0v (by simp) n9401_0_0t8
private theorem n9401_0_0j9 : SpanFeatureComponent (atomOwner ⟨9401,by decide⟩) 135 (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) (⟨28423777,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9401_0_0v (by simp) n9401_0_0t9
private theorem n9401_0_0j4 : SpanFeatureComponent (atomOwner ⟨9401,by decide⟩) 135 (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) (⟨28423777,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9401_valid endpointValue9402_valid endpointPass9401_4
private theorem n9401_0_0j10 : SpanFeatureComponent (atomOwner ⟨9401,by decide⟩) 135 (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) (⟨28423777,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9401_valid endpointValue9402_valid endpointPass9401_10
theorem atomReplay9401 : Numerics.SpanFeatureBounds (atomOwner ⟨9401,by decide⟩) (atomSpan ⟨9401,by decide⟩) (atomLeft ⟨9401,by decide⟩) (atomRight ⟨9401,by decide⟩) := by
  have hs : atomSpan ⟨9401,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9401,by decide⟩ = (⟨30697237711,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9401,by decide⟩ = (⟨28423777,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9401_0_0j0
  · exact n9401_0_0j1
  · exact n9401_0_0j2
  · exact n9401_0_0j3
  · exact n9401_0_0j4
  · exact n9401_0_0j5
  · exact n9401_0_0j6
  · exact n9401_0_0j7
  · exact n9401_0_0j8
  · exact n9401_0_0j9
  · exact n9401_0_0j10
private theorem n9402_0_0j0 : SpanFeatureComponent (atomOwner ⟨9402,by decide⟩) 135 (⟨28423777,41943040,by decide,by decide⟩ : ℚ) (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9402_0_0v (by simp) n9402_0_0t0
private theorem n9402_0_0j1 : SpanFeatureComponent (atomOwner ⟨9402,by decide⟩) 135 (⟨28423777,41943040,by decide,by decide⟩ : ℚ) (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9402_0_0v (by simp) n9402_0_0t1
private theorem n9402_0_0j2 : SpanFeatureComponent (atomOwner ⟨9402,by decide⟩) 135 (⟨28423777,41943040,by decide,by decide⟩ : ℚ) (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9402_0_0v (by simp) n9402_0_0t2
private theorem n9402_0_0j3 : SpanFeatureComponent (atomOwner ⟨9402,by decide⟩) 135 (⟨28423777,41943040,by decide,by decide⟩ : ℚ) (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9402_0_0v (by simp) n9402_0_0t3
private theorem n9402_0_0j5 : SpanFeatureComponent (atomOwner ⟨9402,by decide⟩) 135 (⟨28423777,41943040,by decide,by decide⟩ : ℚ) (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9402_0_0v (by simp) n9402_0_0t5
private theorem n9402_0_0j6 : SpanFeatureComponent (atomOwner ⟨9402,by decide⟩) 135 (⟨28423777,41943040,by decide,by decide⟩ : ℚ) (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9402_0_0v (fun _ => activeSpan135) n9402_0_0t6
private theorem n9402_0_0j7 : SpanFeatureComponent (atomOwner ⟨9402,by decide⟩) 135 (⟨28423777,41943040,by decide,by decide⟩ : ℚ) (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9402_0_0v (by simp) n9402_0_0t7
private theorem n9402_0_0j8 : SpanFeatureComponent (atomOwner ⟨9402,by decide⟩) 135 (⟨28423777,41943040,by decide,by decide⟩ : ℚ) (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9402_0_0v (by simp) n9402_0_0t8
private theorem n9402_0_0j9 : SpanFeatureComponent (atomOwner ⟨9402,by decide⟩) 135 (⟨28423777,41943040,by decide,by decide⟩ : ℚ) (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9402_0_0v (by simp) n9402_0_0t9
private theorem n9402_0_0j4 : SpanFeatureComponent (atomOwner ⟨9402,by decide⟩) 135 (⟨28423777,41943040,by decide,by decide⟩ : ℚ) (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9402_valid endpointValue9403_valid endpointPass9402_4
private theorem n9402_0_0j10 : SpanFeatureComponent (atomOwner ⟨9402,by decide⟩) 135 (⟨28423777,41943040,by decide,by decide⟩ : ℚ) (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9402_valid endpointValue9403_valid endpointPass9402_10
theorem atomReplay9402 : Numerics.SpanFeatureBounds (atomOwner ⟨9402,by decide⟩) (atomSpan ⟨9402,by decide⟩) (atomLeft ⟨9402,by decide⟩) (atomRight ⟨9402,by decide⟩) := by
  have hs : atomSpan ⟨9402,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9402,by decide⟩ = (⟨28423777,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9402,by decide⟩ = (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9402_0_0j0
  · exact n9402_0_0j1
  · exact n9402_0_0j2
  · exact n9402_0_0j3
  · exact n9402_0_0j4
  · exact n9402_0_0j5
  · exact n9402_0_0j6
  · exact n9402_0_0j7
  · exact n9402_0_0j8
  · exact n9402_0_0j9
  · exact n9402_0_0j10
private theorem n9403_0_0j0 : SpanFeatureComponent (atomOwner ⟨9403,by decide⟩) 135 (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) (⟨479665027,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9403_0_0v (by simp) n9403_0_0t0
private theorem n9403_0_0j1 : SpanFeatureComponent (atomOwner ⟨9403,by decide⟩) 135 (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) (⟨479665027,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9403_0_0v (by simp) n9403_0_0t1
private theorem n9403_0_0j2 : SpanFeatureComponent (atomOwner ⟨9403,by decide⟩) 135 (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) (⟨479665027,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9403_0_0v (by simp) n9403_0_0t2
private theorem n9403_0_0j3 : SpanFeatureComponent (atomOwner ⟨9403,by decide⟩) 135 (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) (⟨479665027,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9403_0_0v (by simp) n9403_0_0t3
private theorem n9403_0_0j5 : SpanFeatureComponent (atomOwner ⟨9403,by decide⟩) 135 (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) (⟨479665027,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9403_0_0v (by simp) n9403_0_0t5
private theorem n9403_0_0j6 : SpanFeatureComponent (atomOwner ⟨9403,by decide⟩) 135 (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) (⟨479665027,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9403_0_0v (fun _ => activeSpan135) n9403_0_0t6
private theorem n9403_0_0j7 : SpanFeatureComponent (atomOwner ⟨9403,by decide⟩) 135 (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) (⟨479665027,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9403_0_0v (by simp) n9403_0_0t7
private theorem n9403_0_0j8 : SpanFeatureComponent (atomOwner ⟨9403,by decide⟩) 135 (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) (⟨479665027,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9403_0_0v (by simp) n9403_0_0t8
private theorem n9403_0_0j9 : SpanFeatureComponent (atomOwner ⟨9403,by decide⟩) 135 (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) (⟨479665027,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9403_0_0v (by simp) n9403_0_0t9
private theorem n9403_0_0j4 : SpanFeatureComponent (atomOwner ⟨9403,by decide⟩) 135 (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) (⟨479665027,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9403_valid endpointValue9404_valid endpointPass9403_4
private theorem n9403_0_0j10 : SpanFeatureComponent (atomOwner ⟨9403,by decide⟩) 135 (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) (⟨479665027,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9403_valid endpointValue9404_valid endpointPass9403_10
theorem atomReplay9403 : Numerics.SpanFeatureBounds (atomOwner ⟨9403,by decide⟩) (atomSpan ⟨9403,by decide⟩) (atomLeft ⟨9403,by decide⟩) (atomRight ⟨9403,by decide⟩) := by
  have hs : atomSpan ⟨9403,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9403,by decide⟩ = (⟨30698120501,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9403,by decide⟩ = (⟨479665027,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9403_0_0j0
  · exact n9403_0_0j1
  · exact n9403_0_0j2
  · exact n9403_0_0j3
  · exact n9403_0_0j4
  · exact n9403_0_0j5
  · exact n9403_0_0j6
  · exact n9403_0_0j7
  · exact n9403_0_0j8
  · exact n9403_0_0j9
  · exact n9403_0_0j10
private theorem n9404_0_0j0 : SpanFeatureComponent (atomOwner ⟨9404,by decide⟩) 135 (⟨479665027,707788800,by decide,by decide⟩ : ℚ) (⟨227400021,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9404_0_0v (by simp) n9404_0_0t0
private theorem n9404_0_0j1 : SpanFeatureComponent (atomOwner ⟨9404,by decide⟩) 135 (⟨479665027,707788800,by decide,by decide⟩ : ℚ) (⟨227400021,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9404_0_0v (by simp) n9404_0_0t1
private theorem n9404_0_0j2 : SpanFeatureComponent (atomOwner ⟨9404,by decide⟩) 135 (⟨479665027,707788800,by decide,by decide⟩ : ℚ) (⟨227400021,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9404_0_0v (by simp) n9404_0_0t2
private theorem n9404_0_0j3 : SpanFeatureComponent (atomOwner ⟨9404,by decide⟩) 135 (⟨479665027,707788800,by decide,by decide⟩ : ℚ) (⟨227400021,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9404_0_0v (by simp) n9404_0_0t3
private theorem n9404_0_0j5 : SpanFeatureComponent (atomOwner ⟨9404,by decide⟩) 135 (⟨479665027,707788800,by decide,by decide⟩ : ℚ) (⟨227400021,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9404_0_0v (by simp) n9404_0_0t5
private theorem n9404_0_0j6 : SpanFeatureComponent (atomOwner ⟨9404,by decide⟩) 135 (⟨479665027,707788800,by decide,by decide⟩ : ℚ) (⟨227400021,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9404_0_0v (fun _ => activeSpan135) n9404_0_0t6
private theorem n9404_0_0j7 : SpanFeatureComponent (atomOwner ⟨9404,by decide⟩) 135 (⟨479665027,707788800,by decide,by decide⟩ : ℚ) (⟨227400021,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9404_0_0v (by simp) n9404_0_0t7
private theorem n9404_0_0j8 : SpanFeatureComponent (atomOwner ⟨9404,by decide⟩) 135 (⟨479665027,707788800,by decide,by decide⟩ : ℚ) (⟨227400021,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9404_0_0v (by simp) n9404_0_0t8
private theorem n9404_0_0j9 : SpanFeatureComponent (atomOwner ⟨9404,by decide⟩) 135 (⟨479665027,707788800,by decide,by decide⟩ : ℚ) (⟨227400021,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9404_0_0v (by simp) n9404_0_0t9
private theorem n9404_0_0j4 : SpanFeatureComponent (atomOwner ⟨9404,by decide⟩) 135 (⟨479665027,707788800,by decide,by decide⟩ : ℚ) (⟨227400021,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9404_valid endpointValue9405_valid endpointPass9404_4
private theorem n9404_0_0j10 : SpanFeatureComponent (atomOwner ⟨9404,by decide⟩) 135 (⟨479665027,707788800,by decide,by decide⟩ : ℚ) (⟨227400021,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9404_valid endpointValue9405_valid endpointPass9404_10
theorem atomReplay9404 : Numerics.SpanFeatureBounds (atomOwner ⟨9404,by decide⟩) (atomSpan ⟨9404,by decide⟩) (atomLeft ⟨9404,by decide⟩) (atomRight ⟨9404,by decide⟩) := by
  have hs : atomSpan ⟨9404,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9404,by decide⟩ = (⟨479665027,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9404,by decide⟩ = (⟨227400021,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9404_0_0j0
  · exact n9404_0_0j1
  · exact n9404_0_0j2
  · exact n9404_0_0j3
  · exact n9404_0_0j4
  · exact n9404_0_0j5
  · exact n9404_0_0j6
  · exact n9404_0_0j7
  · exact n9404_0_0j8
  · exact n9404_0_0j9
  · exact n9404_0_0j10
private theorem n9405_0_0j0 : SpanFeatureComponent (atomOwner ⟨9405,by decide⟩) 135 (⟨227400021,335544320,by decide,by decide⟩ : ℚ) (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9405_0_0v (by simp) n9405_0_0t0
private theorem n9405_0_0j1 : SpanFeatureComponent (atomOwner ⟨9405,by decide⟩) 135 (⟨227400021,335544320,by decide,by decide⟩ : ℚ) (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9405_0_0v (by simp) n9405_0_0t1
private theorem n9405_0_0j2 : SpanFeatureComponent (atomOwner ⟨9405,by decide⟩) 135 (⟨227400021,335544320,by decide,by decide⟩ : ℚ) (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9405_0_0v (by simp) n9405_0_0t2
private theorem n9405_0_0j3 : SpanFeatureComponent (atomOwner ⟨9405,by decide⟩) 135 (⟨227400021,335544320,by decide,by decide⟩ : ℚ) (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9405_0_0v (by simp) n9405_0_0t3
private theorem n9405_0_0j5 : SpanFeatureComponent (atomOwner ⟨9405,by decide⟩) 135 (⟨227400021,335544320,by decide,by decide⟩ : ℚ) (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9405_0_0v (by simp) n9405_0_0t5
private theorem n9405_0_0j6 : SpanFeatureComponent (atomOwner ⟨9405,by decide⟩) 135 (⟨227400021,335544320,by decide,by decide⟩ : ℚ) (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9405_0_0v (fun _ => activeSpan135) n9405_0_0t6
private theorem n9405_0_0j7 : SpanFeatureComponent (atomOwner ⟨9405,by decide⟩) 135 (⟨227400021,335544320,by decide,by decide⟩ : ℚ) (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9405_0_0v (by simp) n9405_0_0t7
private theorem n9405_0_0j8 : SpanFeatureComponent (atomOwner ⟨9405,by decide⟩) 135 (⟨227400021,335544320,by decide,by decide⟩ : ℚ) (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9405_0_0v (by simp) n9405_0_0t8
private theorem n9405_0_0j9 : SpanFeatureComponent (atomOwner ⟨9405,by decide⟩) 135 (⟨227400021,335544320,by decide,by decide⟩ : ℚ) (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9405_0_0v (by simp) n9405_0_0t9
private theorem n9405_0_0j4 : SpanFeatureComponent (atomOwner ⟨9405,by decide⟩) 135 (⟨227400021,335544320,by decide,by decide⟩ : ℚ) (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9405_valid endpointValue9406_valid endpointPass9405_4
private theorem n9405_0_0j10 : SpanFeatureComponent (atomOwner ⟨9405,by decide⟩) 135 (⟨227400021,335544320,by decide,by decide⟩ : ℚ) (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9405_valid endpointValue9406_valid endpointPass9405_10
theorem atomReplay9405 : Numerics.SpanFeatureBounds (atomOwner ⟨9405,by decide⟩) (atomSpan ⟨9405,by decide⟩) (atomLeft ⟨9405,by decide⟩) (atomRight ⟨9405,by decide⟩) := by
  have hs : atomSpan ⟨9405,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9405,by decide⟩ = (⟨227400021,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9405,by decide⟩ = (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9405_0_0j0
  · exact n9405_0_0j1
  · exact n9405_0_0j2
  · exact n9405_0_0j3
  · exact n9405_0_0j4
  · exact n9405_0_0j5
  · exact n9405_0_0j6
  · exact n9405_0_0j7
  · exact n9405_0_0j8
  · exact n9405_0_0j9
  · exact n9405_0_0j10
private theorem n9406_0_0j0 : SpanFeatureComponent (atomOwner ⟨9406,by decide⟩) 135 (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9406_0_0v (by simp) n9406_0_0t0
private theorem n9406_0_0j1 : SpanFeatureComponent (atomOwner ⟨9406,by decide⟩) 135 (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9406_0_0v (by simp) n9406_0_0t1
private theorem n9406_0_0j2 : SpanFeatureComponent (atomOwner ⟨9406,by decide⟩) 135 (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9406_0_0v (by simp) n9406_0_0t2
private theorem n9406_0_0j3 : SpanFeatureComponent (atomOwner ⟨9406,by decide⟩) 135 (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9406_0_0v (by simp) n9406_0_0t3
private theorem n9406_0_0j5 : SpanFeatureComponent (atomOwner ⟨9406,by decide⟩) 135 (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9406_0_0v (by simp) n9406_0_0t5
private theorem n9406_0_0j6 : SpanFeatureComponent (atomOwner ⟨9406,by decide⟩) 135 (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9406_0_0v (fun _ => activeSpan135) n9406_0_0t6
private theorem n9406_0_0j7 : SpanFeatureComponent (atomOwner ⟨9406,by decide⟩) 135 (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9406_0_0v (by simp) n9406_0_0t7
private theorem n9406_0_0j8 : SpanFeatureComponent (atomOwner ⟨9406,by decide⟩) 135 (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9406_0_0v (by simp) n9406_0_0t8
private theorem n9406_0_0j9 : SpanFeatureComponent (atomOwner ⟨9406,by decide⟩) 135 (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9406_0_0v (by simp) n9406_0_0t9
private theorem n9406_0_0j4 : SpanFeatureComponent (atomOwner ⟨9406,by decide⟩) 135 (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9406_valid endpointValue9407_valid endpointPass9406_4
private theorem n9406_0_0j10 : SpanFeatureComponent (atomOwner ⟨9406,by decide⟩) 135 (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9406_valid endpointValue9407_valid endpointPass9406_10
theorem atomReplay9406 : Numerics.SpanFeatureBounds (atomOwner ⟨9406,by decide⟩) (atomSpan ⟨9406,by decide⟩) (atomLeft ⟨9406,by decide⟩) (atomRight ⟨9406,by decide⟩) := by
  have hs : atomSpan ⟨9406,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9406,by decide⟩ = (⟨3837430477,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9406,by decide⟩ = (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9406_0_0j0
  · exact n9406_0_0j1
  · exact n9406_0_0j2
  · exact n9406_0_0j3
  · exact n9406_0_0j4
  · exact n9406_0_0j5
  · exact n9406_0_0j6
  · exact n9406_0_0j7
  · exact n9406_0_0j8
  · exact n9406_0_0j9
  · exact n9406_0_0j10
private theorem n9407_0_0j0 : SpanFeatureComponent (atomOwner ⟨9407,by decide⟩) 135 (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) (⟨2220799,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9407_0_0v (by simp) n9407_0_0t0
private theorem n9407_0_0j1 : SpanFeatureComponent (atomOwner ⟨9407,by decide⟩) 135 (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) (⟨2220799,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9407_0_0v (by simp) n9407_0_0t1
private theorem n9407_0_0j2 : SpanFeatureComponent (atomOwner ⟨9407,by decide⟩) 135 (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) (⟨2220799,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9407_0_0v (by simp) n9407_0_0t2
private theorem n9407_0_0j3 : SpanFeatureComponent (atomOwner ⟨9407,by decide⟩) 135 (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) (⟨2220799,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9407_0_0v (by simp) n9407_0_0t3
private theorem n9407_0_0j5 : SpanFeatureComponent (atomOwner ⟨9407,by decide⟩) 135 (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) (⟨2220799,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9407_0_0v (by simp) n9407_0_0t5
private theorem n9407_0_0j6 : SpanFeatureComponent (atomOwner ⟨9407,by decide⟩) 135 (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) (⟨2220799,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9407_0_0v (fun _ => activeSpan135) n9407_0_0t6
private theorem n9407_0_0j7 : SpanFeatureComponent (atomOwner ⟨9407,by decide⟩) 135 (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) (⟨2220799,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9407_0_0v (by simp) n9407_0_0t7
private theorem n9407_0_0j8 : SpanFeatureComponent (atomOwner ⟨9407,by decide⟩) 135 (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) (⟨2220799,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9407_0_0v (by simp) n9407_0_0t8
private theorem n9407_0_0j9 : SpanFeatureComponent (atomOwner ⟨9407,by decide⟩) 135 (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) (⟨2220799,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9407_0_0v (by simp) n9407_0_0t9
private theorem n9407_0_0j4 : SpanFeatureComponent (atomOwner ⟨9407,by decide⟩) 135 (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) (⟨2220799,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9407_valid endpointValue9408_valid endpointPass9407_4
private theorem n9407_0_0j10 : SpanFeatureComponent (atomOwner ⟨9407,by decide⟩) 135 (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) (⟨2220799,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9407_valid endpointValue9408_valid endpointPass9407_10
theorem atomReplay9407 : Numerics.SpanFeatureBounds (atomOwner ⟨9407,by decide⟩) (atomSpan ⟨9407,by decide⟩) (atomLeft ⟨9407,by decide⟩) (atomRight ⟨9407,by decide⟩) := by
  have hs : atomSpan ⟨9407,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9407,by decide⟩ = (⟨6139976933,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9407,by decide⟩ = (⟨2220799,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9407_0_0j0
  · exact n9407_0_0j1
  · exact n9407_0_0j2
  · exact n9407_0_0j3
  · exact n9407_0_0j4
  · exact n9407_0_0j5
  · exact n9407_0_0j6
  · exact n9407_0_0j7
  · exact n9407_0_0j8
  · exact n9407_0_0j9
  · exact n9407_0_0j10

theorem replayPart293 : CoversIndices AtomReplayed 9376 9408 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9376 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9376
  · intro h
    exact atomReplay9377
  · intro h
    exact atomReplay9378
  · intro h
    exact atomReplay9379
  · intro h
    exact atomReplay9380
  · intro h
    exact atomReplay9381
  · intro h
    exact atomReplay9382
  · intro h
    exact atomReplay9383
  · intro h
    exact atomReplay9384
  · intro h
    exact atomReplay9385
  · intro h
    exact atomReplay9386
  · intro h
    exact atomReplay9387
  · intro h
    exact atomReplay9388
  · intro h
    exact atomReplay9389
  · intro h
    exact atomReplay9390
  · intro h
    exact atomReplay9391
  · intro h
    exact atomReplay9392
  · intro h
    exact atomReplay9393
  · intro h
    exact atomReplay9394
  · intro h
    exact atomReplay9395
  · intro h
    exact atomReplay9396
  · intro h
    exact atomReplay9397
  · intro h
    exact atomReplay9398
  · intro h
    exact atomReplay9399
  · intro h
    exact atomReplay9400
  · intro h
    exact atomReplay9401
  · intro h
    exact atomReplay9402
  · intro h
    exact atomReplay9403
  · intro h
    exact atomReplay9404
  · intro h
    exact atomReplay9405
  · intro h
    exact atomReplay9406
  · intro h
    exact atomReplay9407
end Frankl.CertificateFeature
