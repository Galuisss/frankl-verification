import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part258
import Frankl.CertificateFeatureReplay.Part256
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8256_0_0j0 : SpanFeatureComponent (atomOwner ⟨8256,by decide⟩) 133 (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) (⟨139997183,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8256_0_0v (by simp) n8256_0_0t0
private theorem n8256_0_0j1 : SpanFeatureComponent (atomOwner ⟨8256,by decide⟩) 133 (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) (⟨139997183,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8256_0_0v (by simp) n8256_0_0t1
private theorem n8256_0_0j2 : SpanFeatureComponent (atomOwner ⟨8256,by decide⟩) 133 (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) (⟨139997183,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8256_0_0v (by simp) n8256_0_0t2
private theorem n8256_0_0j3 : SpanFeatureComponent (atomOwner ⟨8256,by decide⟩) 133 (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) (⟨139997183,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8256_0_0v (by simp) n8256_0_0t3
private theorem n8256_0_0j5 : SpanFeatureComponent (atomOwner ⟨8256,by decide⟩) 133 (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) (⟨139997183,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8256_0_0v (by simp) n8256_0_0t5
private theorem n8256_0_0j6 : SpanFeatureComponent (atomOwner ⟨8256,by decide⟩) 133 (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) (⟨139997183,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8256_0_0v (fun _ => activeSpan133) n8256_0_0t6
private theorem n8256_0_0j7 : SpanFeatureComponent (atomOwner ⟨8256,by decide⟩) 133 (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) (⟨139997183,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8256_0_0v (by simp) n8256_0_0t7
private theorem n8256_0_0j8 : SpanFeatureComponent (atomOwner ⟨8256,by decide⟩) 133 (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) (⟨139997183,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8256_0_0v (by simp) n8256_0_0t8
private theorem n8256_0_0j9 : SpanFeatureComponent (atomOwner ⟨8256,by decide⟩) 133 (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) (⟨139997183,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8256_0_0v (by simp) n8256_0_0t9
private theorem n8256_0_0j4 : SpanFeatureComponent (atomOwner ⟨8256,by decide⟩) 133 (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) (⟨139997183,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8256_valid endpointValue8257_valid endpointPass8256_4
private theorem n8256_0_0j10 : SpanFeatureComponent (atomOwner ⟨8256,by decide⟩) 133 (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) (⟨139997183,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8256_valid endpointValue8257_valid endpointPass8256_10
theorem atomReplay8256 : Numerics.SpanFeatureBounds (atomOwner ⟨8256,by decide⟩) (atomSpan ⟨8256,by decide⟩) (atomLeft ⟨8256,by decide⟩) (atomRight ⟨8256,by decide⟩) := by
  have hs : atomSpan ⟨8256,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8256,by decide⟩ = (⟨30238949251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8256,by decide⟩ = (⟨139997183,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8256_0_0j0
  · exact n8256_0_0j1
  · exact n8256_0_0j2
  · exact n8256_0_0j3
  · exact n8256_0_0j4
  · exact n8256_0_0j5
  · exact n8256_0_0j6
  · exact n8256_0_0j7
  · exact n8256_0_0j8
  · exact n8256_0_0j9
  · exact n8256_0_0j10
private theorem n8257_0_0j0 : SpanFeatureComponent (atomOwner ⟨8257,by decide⟩) 133 (⟨139997183,209715200,by decide,by decide⟩ : ℚ) (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8257_0_0v (by simp) n8257_0_0t0
private theorem n8257_0_0j1 : SpanFeatureComponent (atomOwner ⟨8257,by decide⟩) 133 (⟨139997183,209715200,by decide,by decide⟩ : ℚ) (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8257_0_0v (by simp) n8257_0_0t1
private theorem n8257_0_0j2 : SpanFeatureComponent (atomOwner ⟨8257,by decide⟩) 133 (⟨139997183,209715200,by decide,by decide⟩ : ℚ) (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8257_0_0v (by simp) n8257_0_0t2
private theorem n8257_0_0j3 : SpanFeatureComponent (atomOwner ⟨8257,by decide⟩) 133 (⟨139997183,209715200,by decide,by decide⟩ : ℚ) (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8257_0_0v (by simp) n8257_0_0t3
private theorem n8257_0_0j5 : SpanFeatureComponent (atomOwner ⟨8257,by decide⟩) 133 (⟨139997183,209715200,by decide,by decide⟩ : ℚ) (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8257_0_0v (by simp) n8257_0_0t5
private theorem n8257_0_0j6 : SpanFeatureComponent (atomOwner ⟨8257,by decide⟩) 133 (⟨139997183,209715200,by decide,by decide⟩ : ℚ) (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8257_0_0v (fun _ => activeSpan133) n8257_0_0t6
private theorem n8257_0_0j7 : SpanFeatureComponent (atomOwner ⟨8257,by decide⟩) 133 (⟨139997183,209715200,by decide,by decide⟩ : ℚ) (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8257_0_0v (by simp) n8257_0_0t7
private theorem n8257_0_0j8 : SpanFeatureComponent (atomOwner ⟨8257,by decide⟩) 133 (⟨139997183,209715200,by decide,by decide⟩ : ℚ) (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8257_0_0v (by simp) n8257_0_0t8
private theorem n8257_0_0j9 : SpanFeatureComponent (atomOwner ⟨8257,by decide⟩) 133 (⟨139997183,209715200,by decide,by decide⟩ : ℚ) (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8257_0_0v (by simp) n8257_0_0t9
private theorem n8257_0_0j4 : SpanFeatureComponent (atomOwner ⟨8257,by decide⟩) 133 (⟨139997183,209715200,by decide,by decide⟩ : ℚ) (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8257_valid endpointValue8258_valid endpointPass8257_4
private theorem n8257_0_0j10 : SpanFeatureComponent (atomOwner ⟨8257,by decide⟩) 133 (⟨139997183,209715200,by decide,by decide⟩ : ℚ) (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8257_valid endpointValue8258_valid endpointPass8257_10
theorem atomReplay8257 : Numerics.SpanFeatureBounds (atomOwner ⟨8257,by decide⟩) (atomSpan ⟨8257,by decide⟩) (atomLeft ⟨8257,by decide⟩) (atomRight ⟨8257,by decide⟩) := by
  have hs : atomSpan ⟨8257,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8257,by decide⟩ = (⟨139997183,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8257,by decide⟩ = (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8257_0_0j0
  · exact n8257_0_0j1
  · exact n8257_0_0j2
  · exact n8257_0_0j3
  · exact n8257_0_0j4
  · exact n8257_0_0j5
  · exact n8257_0_0j6
  · exact n8257_0_0j7
  · exact n8257_0_0j8
  · exact n8257_0_0j9
  · exact n8257_0_0j10
private theorem n8258_0_0j0 : SpanFeatureComponent (atomOwner ⟨8258,by decide⟩) 133 (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) (⟨59063039,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8258_0_0v (by simp) n8258_0_0t0
private theorem n8258_0_0j1 : SpanFeatureComponent (atomOwner ⟨8258,by decide⟩) 133 (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) (⟨59063039,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8258_0_0v (by simp) n8258_0_0t1
private theorem n8258_0_0j2 : SpanFeatureComponent (atomOwner ⟨8258,by decide⟩) 133 (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) (⟨59063039,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8258_0_0v (by simp) n8258_0_0t2
private theorem n8258_0_0j3 : SpanFeatureComponent (atomOwner ⟨8258,by decide⟩) 133 (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) (⟨59063039,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8258_0_0v (by simp) n8258_0_0t3
private theorem n8258_0_0j5 : SpanFeatureComponent (atomOwner ⟨8258,by decide⟩) 133 (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) (⟨59063039,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8258_0_0v (by simp) n8258_0_0t5
private theorem n8258_0_0j6 : SpanFeatureComponent (atomOwner ⟨8258,by decide⟩) 133 (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) (⟨59063039,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8258_0_0v (fun _ => activeSpan133) n8258_0_0t6
private theorem n8258_0_0j7 : SpanFeatureComponent (atomOwner ⟨8258,by decide⟩) 133 (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) (⟨59063039,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8258_0_0v (by simp) n8258_0_0t7
private theorem n8258_0_0j8 : SpanFeatureComponent (atomOwner ⟨8258,by decide⟩) 133 (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) (⟨59063039,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8258_0_0v (by simp) n8258_0_0t8
private theorem n8258_0_0j9 : SpanFeatureComponent (atomOwner ⟨8258,by decide⟩) 133 (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) (⟨59063039,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8258_0_0v (by simp) n8258_0_0t9
private theorem n8258_0_0j4 : SpanFeatureComponent (atomOwner ⟨8258,by decide⟩) 133 (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) (⟨59063039,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8258_valid endpointValue8259_valid endpointPass8258_4
private theorem n8258_0_0j10 : SpanFeatureComponent (atomOwner ⟨8258,by decide⟩) 133 (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) (⟨59063039,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8258_valid endpointValue8259_valid endpointPass8258_10
theorem atomReplay8258 : Numerics.SpanFeatureBounds (atomOwner ⟨8258,by decide⟩) (atomSpan ⟨8258,by decide⟩) (atomLeft ⟨8258,by decide⟩) (atomRight ⟨8258,by decide⟩) := by
  have hs : atomSpan ⟨8258,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8258,by decide⟩ = (⟨30239833769,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8258,by decide⟩ = (⟨59063039,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8258_0_0j0
  · exact n8258_0_0j1
  · exact n8258_0_0j2
  · exact n8258_0_0j3
  · exact n8258_0_0j4
  · exact n8258_0_0j5
  · exact n8258_0_0j6
  · exact n8258_0_0j7
  · exact n8258_0_0j8
  · exact n8258_0_0j9
  · exact n8258_0_0j10
private theorem n8259_0_0j0 : SpanFeatureComponent (atomOwner ⟨8259,by decide⟩) 133 (⟨59063039,88473600,by decide,by decide⟩ : ℚ) (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8259_0_0v (by simp) n8259_0_0t0
private theorem n8259_0_0j1 : SpanFeatureComponent (atomOwner ⟨8259,by decide⟩) 133 (⟨59063039,88473600,by decide,by decide⟩ : ℚ) (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8259_0_0v (by simp) n8259_0_0t1
private theorem n8259_0_0j2 : SpanFeatureComponent (atomOwner ⟨8259,by decide⟩) 133 (⟨59063039,88473600,by decide,by decide⟩ : ℚ) (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8259_0_0v (by simp) n8259_0_0t2
private theorem n8259_0_0j3 : SpanFeatureComponent (atomOwner ⟨8259,by decide⟩) 133 (⟨59063039,88473600,by decide,by decide⟩ : ℚ) (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8259_0_0v (by simp) n8259_0_0t3
private theorem n8259_0_0j5 : SpanFeatureComponent (atomOwner ⟨8259,by decide⟩) 133 (⟨59063039,88473600,by decide,by decide⟩ : ℚ) (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8259_0_0v (by simp) n8259_0_0t5
private theorem n8259_0_0j6 : SpanFeatureComponent (atomOwner ⟨8259,by decide⟩) 133 (⟨59063039,88473600,by decide,by decide⟩ : ℚ) (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8259_0_0v (fun _ => activeSpan133) n8259_0_0t6
private theorem n8259_0_0j7 : SpanFeatureComponent (atomOwner ⟨8259,by decide⟩) 133 (⟨59063039,88473600,by decide,by decide⟩ : ℚ) (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8259_0_0v (by simp) n8259_0_0t7
private theorem n8259_0_0j8 : SpanFeatureComponent (atomOwner ⟨8259,by decide⟩) 133 (⟨59063039,88473600,by decide,by decide⟩ : ℚ) (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8259_0_0v (by simp) n8259_0_0t8
private theorem n8259_0_0j9 : SpanFeatureComponent (atomOwner ⟨8259,by decide⟩) 133 (⟨59063039,88473600,by decide,by decide⟩ : ℚ) (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8259_0_0v (by simp) n8259_0_0t9
private theorem n8259_0_0j4 : SpanFeatureComponent (atomOwner ⟨8259,by decide⟩) 133 (⟨59063039,88473600,by decide,by decide⟩ : ℚ) (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8259_valid endpointValue8260_valid endpointPass8259_4
private theorem n8259_0_0j10 : SpanFeatureComponent (atomOwner ⟨8259,by decide⟩) 133 (⟨59063039,88473600,by decide,by decide⟩ : ℚ) (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8259_valid endpointValue8260_valid endpointPass8259_10
theorem atomReplay8259 : Numerics.SpanFeatureBounds (atomOwner ⟨8259,by decide⟩) (atomSpan ⟨8259,by decide⟩) (atomLeft ⟨8259,by decide⟩) (atomRight ⟨8259,by decide⟩) := by
  have hs : atomSpan ⟨8259,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8259,by decide⟩ = (⟨59063039,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8259,by decide⟩ = (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8259_0_0j0
  · exact n8259_0_0j1
  · exact n8259_0_0j2
  · exact n8259_0_0j3
  · exact n8259_0_0j4
  · exact n8259_0_0j5
  · exact n8259_0_0j6
  · exact n8259_0_0j7
  · exact n8259_0_0j8
  · exact n8259_0_0j9
  · exact n8259_0_0j10
private theorem n8260_0_0j0 : SpanFeatureComponent (atomOwner ⟨8260,by decide⟩) 133 (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8260_0_0v (by simp) n8260_0_0t0
private theorem n8260_0_0j1 : SpanFeatureComponent (atomOwner ⟨8260,by decide⟩) 133 (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8260_0_0v (by simp) n8260_0_0t1
private theorem n8260_0_0j2 : SpanFeatureComponent (atomOwner ⟨8260,by decide⟩) 133 (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8260_0_0v (by simp) n8260_0_0t2
private theorem n8260_0_0j3 : SpanFeatureComponent (atomOwner ⟨8260,by decide⟩) 133 (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8260_0_0v (by simp) n8260_0_0t3
private theorem n8260_0_0j5 : SpanFeatureComponent (atomOwner ⟨8260,by decide⟩) 133 (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8260_0_0v (by simp) n8260_0_0t5
private theorem n8260_0_0j6 : SpanFeatureComponent (atomOwner ⟨8260,by decide⟩) 133 (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8260_0_0v (fun _ => activeSpan133) n8260_0_0t6
private theorem n8260_0_0j7 : SpanFeatureComponent (atomOwner ⟨8260,by decide⟩) 133 (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8260_0_0v (by simp) n8260_0_0t7
private theorem n8260_0_0j8 : SpanFeatureComponent (atomOwner ⟨8260,by decide⟩) 133 (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8260_0_0v (by simp) n8260_0_0t8
private theorem n8260_0_0j9 : SpanFeatureComponent (atomOwner ⟨8260,by decide⟩) 133 (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8260_0_0v (by simp) n8260_0_0t9
private theorem n8260_0_0j4 : SpanFeatureComponent (atomOwner ⟨8260,by decide⟩) 133 (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8260_valid endpointValue8261_valid endpointPass8260_4
private theorem n8260_0_0j10 : SpanFeatureComponent (atomOwner ⟨8260,by decide⟩) 133 (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8260_valid endpointValue8261_valid endpointPass8260_10
theorem atomReplay8260 : Numerics.SpanFeatureBounds (atomOwner ⟨8260,by decide⟩) (atomSpan ⟨8260,by decide⟩) (atomLeft ⟨8260,by decide⟩) (atomRight ⟨8260,by decide⟩) := by
  have hs : atomSpan ⟨8260,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8260,by decide⟩ = (⟨1120026597,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8260,by decide⟩ = (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8260_0_0j0
  · exact n8260_0_0j1
  · exact n8260_0_0j2
  · exact n8260_0_0j3
  · exact n8260_0_0j4
  · exact n8260_0_0j5
  · exact n8260_0_0j6
  · exact n8260_0_0j7
  · exact n8260_0_0j8
  · exact n8260_0_0j9
  · exact n8260_0_0j10
private theorem n8261_0_0j0 : SpanFeatureComponent (atomOwner ⟨8261,by decide⟩) 133 (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8261_0_0v (by simp) n8261_0_0t0
private theorem n8261_0_0j1 : SpanFeatureComponent (atomOwner ⟨8261,by decide⟩) 133 (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8261_0_0v (by simp) n8261_0_0t1
private theorem n8261_0_0j2 : SpanFeatureComponent (atomOwner ⟨8261,by decide⟩) 133 (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8261_0_0v (by simp) n8261_0_0t2
private theorem n8261_0_0j3 : SpanFeatureComponent (atomOwner ⟨8261,by decide⟩) 133 (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8261_0_0v (by simp) n8261_0_0t3
private theorem n8261_0_0j5 : SpanFeatureComponent (atomOwner ⟨8261,by decide⟩) 133 (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8261_0_0v (by simp) n8261_0_0t5
private theorem n8261_0_0j6 : SpanFeatureComponent (atomOwner ⟨8261,by decide⟩) 133 (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8261_0_0v (fun _ => activeSpan133) n8261_0_0t6
private theorem n8261_0_0j7 : SpanFeatureComponent (atomOwner ⟨8261,by decide⟩) 133 (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8261_0_0v (by simp) n8261_0_0t7
private theorem n8261_0_0j8 : SpanFeatureComponent (atomOwner ⟨8261,by decide⟩) 133 (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8261_0_0v (by simp) n8261_0_0t8
private theorem n8261_0_0j9 : SpanFeatureComponent (atomOwner ⟨8261,by decide⟩) 133 (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8261_0_0v (by simp) n8261_0_0t9
private theorem n8261_0_0j4 : SpanFeatureComponent (atomOwner ⟨8261,by decide⟩) 133 (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8261_valid endpointValue8262_valid endpointPass8261_4
private theorem n8261_0_0j10 : SpanFeatureComponent (atomOwner ⟨8261,by decide⟩) 133 (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8261_valid endpointValue8262_valid endpointPass8261_10
theorem atomReplay8261 : Numerics.SpanFeatureBounds (atomOwner ⟨8261,by decide⟩) (atomSpan ⟨8261,by decide⟩) (atomLeft ⟨8261,by decide⟩) (atomRight ⟨8261,by decide⟩) := by
  have hs : atomSpan ⟨8261,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8261,by decide⟩ = (⟨3780145027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8261,by decide⟩ = (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8261_0_0j0
  · exact n8261_0_0j1
  · exact n8261_0_0j2
  · exact n8261_0_0j3
  · exact n8261_0_0j4
  · exact n8261_0_0j5
  · exact n8261_0_0j6
  · exact n8261_0_0j7
  · exact n8261_0_0j8
  · exact n8261_0_0j9
  · exact n8261_0_0j10
private theorem n8262_0_0j0 : SpanFeatureComponent (atomOwner ⟨8262,by decide⟩) 133 (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) (⟨17501183,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8262_0_0v (by simp) n8262_0_0t0
private theorem n8262_0_0j1 : SpanFeatureComponent (atomOwner ⟨8262,by decide⟩) 133 (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) (⟨17501183,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8262_0_0v (by simp) n8262_0_0t1
private theorem n8262_0_0j2 : SpanFeatureComponent (atomOwner ⟨8262,by decide⟩) 133 (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) (⟨17501183,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8262_0_0v (by simp) n8262_0_0t2
private theorem n8262_0_0j3 : SpanFeatureComponent (atomOwner ⟨8262,by decide⟩) 133 (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) (⟨17501183,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8262_0_0v (by simp) n8262_0_0t3
private theorem n8262_0_0j5 : SpanFeatureComponent (atomOwner ⟨8262,by decide⟩) 133 (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) (⟨17501183,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8262_0_0v (by simp) n8262_0_0t5
private theorem n8262_0_0j6 : SpanFeatureComponent (atomOwner ⟨8262,by decide⟩) 133 (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) (⟨17501183,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8262_0_0v (fun _ => activeSpan133) n8262_0_0t6
private theorem n8262_0_0j7 : SpanFeatureComponent (atomOwner ⟨8262,by decide⟩) 133 (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) (⟨17501183,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8262_0_0v (by simp) n8262_0_0t7
private theorem n8262_0_0j8 : SpanFeatureComponent (atomOwner ⟨8262,by decide⟩) 133 (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) (⟨17501183,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8262_0_0v (by simp) n8262_0_0t8
private theorem n8262_0_0j9 : SpanFeatureComponent (atomOwner ⟨8262,by decide⟩) 133 (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) (⟨17501183,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8262_0_0v (by simp) n8262_0_0t9
private theorem n8262_0_0j4 : SpanFeatureComponent (atomOwner ⟨8262,by decide⟩) 133 (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) (⟨17501183,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8262_valid endpointValue8263_valid endpointPass8262_4
private theorem n8262_0_0j10 : SpanFeatureComponent (atomOwner ⟨8262,by decide⟩) 133 (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) (⟨17501183,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8262_valid endpointValue8263_valid endpointPass8262_10
theorem atomReplay8262 : Numerics.SpanFeatureBounds (atomOwner ⟨8262,by decide⟩) (atomSpan ⟨8262,by decide⟩) (atomLeft ⟨8262,by decide⟩) (atomRight ⟨8262,by decide⟩) := by
  have hs : atomSpan ⟨8262,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8262,by decide⟩ = (⟨30241602253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8262,by decide⟩ = (⟨17501183,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8262_0_0j0
  · exact n8262_0_0j1
  · exact n8262_0_0j2
  · exact n8262_0_0j3
  · exact n8262_0_0j4
  · exact n8262_0_0j5
  · exact n8262_0_0j6
  · exact n8262_0_0j7
  · exact n8262_0_0j8
  · exact n8262_0_0j9
  · exact n8262_0_0j10
private theorem n8263_0_0j0 : SpanFeatureComponent (atomOwner ⟨8263,by decide⟩) 133 (⟨17501183,26214400,by decide,by decide⟩ : ℚ) (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8263_0_0v (by simp) n8263_0_0t0
private theorem n8263_0_0j1 : SpanFeatureComponent (atomOwner ⟨8263,by decide⟩) 133 (⟨17501183,26214400,by decide,by decide⟩ : ℚ) (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8263_0_0v (by simp) n8263_0_0t1
private theorem n8263_0_0j2 : SpanFeatureComponent (atomOwner ⟨8263,by decide⟩) 133 (⟨17501183,26214400,by decide,by decide⟩ : ℚ) (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8263_0_0v (by simp) n8263_0_0t2
private theorem n8263_0_0j3 : SpanFeatureComponent (atomOwner ⟨8263,by decide⟩) 133 (⟨17501183,26214400,by decide,by decide⟩ : ℚ) (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8263_0_0v (by simp) n8263_0_0t3
private theorem n8263_0_0j5 : SpanFeatureComponent (atomOwner ⟨8263,by decide⟩) 133 (⟨17501183,26214400,by decide,by decide⟩ : ℚ) (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8263_0_0v (by simp) n8263_0_0t5
private theorem n8263_0_0j6 : SpanFeatureComponent (atomOwner ⟨8263,by decide⟩) 133 (⟨17501183,26214400,by decide,by decide⟩ : ℚ) (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8263_0_0v (fun _ => activeSpan133) n8263_0_0t6
private theorem n8263_0_0j7 : SpanFeatureComponent (atomOwner ⟨8263,by decide⟩) 133 (⟨17501183,26214400,by decide,by decide⟩ : ℚ) (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8263_0_0v (by simp) n8263_0_0t7
private theorem n8263_0_0j8 : SpanFeatureComponent (atomOwner ⟨8263,by decide⟩) 133 (⟨17501183,26214400,by decide,by decide⟩ : ℚ) (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8263_0_0v (by simp) n8263_0_0t8
private theorem n8263_0_0j9 : SpanFeatureComponent (atomOwner ⟨8263,by decide⟩) 133 (⟨17501183,26214400,by decide,by decide⟩ : ℚ) (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8263_0_0v (by simp) n8263_0_0t9
private theorem n8263_0_0j4 : SpanFeatureComponent (atomOwner ⟨8263,by decide⟩) 133 (⟨17501183,26214400,by decide,by decide⟩ : ℚ) (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8263_valid endpointValue8264_valid endpointPass8263_4
private theorem n8263_0_0j10 : SpanFeatureComponent (atomOwner ⟨8263,by decide⟩) 133 (⟨17501183,26214400,by decide,by decide⟩ : ℚ) (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8263_valid endpointValue8264_valid endpointPass8263_10
theorem atomReplay8263 : Numerics.SpanFeatureBounds (atomOwner ⟨8263,by decide⟩) (atomSpan ⟨8263,by decide⟩) (atomLeft ⟨8263,by decide⟩) (atomRight ⟨8263,by decide⟩) := by
  have hs : atomSpan ⟨8263,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8263,by decide⟩ = (⟨17501183,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8263,by decide⟩ = (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8263_0_0j0
  · exact n8263_0_0j1
  · exact n8263_0_0j2
  · exact n8263_0_0j3
  · exact n8263_0_0j4
  · exact n8263_0_0j5
  · exact n8263_0_0j6
  · exact n8263_0_0j7
  · exact n8263_0_0j8
  · exact n8263_0_0j9
  · exact n8263_0_0j10
private theorem n8264_0_0j0 : SpanFeatureComponent (atomOwner ⟨8264,by decide⟩) 133 (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8264_0_0v (by simp) n8264_0_0t0
private theorem n8264_0_0j1 : SpanFeatureComponent (atomOwner ⟨8264,by decide⟩) 133 (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8264_0_0v (by simp) n8264_0_0t1
private theorem n8264_0_0j2 : SpanFeatureComponent (atomOwner ⟨8264,by decide⟩) 133 (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8264_0_0v (by simp) n8264_0_0t2
private theorem n8264_0_0j3 : SpanFeatureComponent (atomOwner ⟨8264,by decide⟩) 133 (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8264_0_0v (by simp) n8264_0_0t3
private theorem n8264_0_0j5 : SpanFeatureComponent (atomOwner ⟨8264,by decide⟩) 133 (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8264_0_0v (by simp) n8264_0_0t5
private theorem n8264_0_0j6 : SpanFeatureComponent (atomOwner ⟨8264,by decide⟩) 133 (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8264_0_0v (fun _ => activeSpan133) n8264_0_0t6
private theorem n8264_0_0j7 : SpanFeatureComponent (atomOwner ⟨8264,by decide⟩) 133 (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8264_0_0v (by simp) n8264_0_0t7
private theorem n8264_0_0j8 : SpanFeatureComponent (atomOwner ⟨8264,by decide⟩) 133 (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8264_0_0v (by simp) n8264_0_0t8
private theorem n8264_0_0j9 : SpanFeatureComponent (atomOwner ⟨8264,by decide⟩) 133 (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8264_0_0v (by simp) n8264_0_0t9
private theorem n8264_0_0j4 : SpanFeatureComponent (atomOwner ⟨8264,by decide⟩) 133 (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8264_valid endpointValue8265_valid endpointPass8264_4
private theorem n8264_0_0j10 : SpanFeatureComponent (atomOwner ⟨8264,by decide⟩) 133 (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8264_valid endpointValue8265_valid endpointPass8264_10
theorem atomReplay8264 : Numerics.SpanFeatureBounds (atomOwner ⟨8264,by decide⟩) (atomSpan ⟨8264,by decide⟩) (atomLeft ⟨8264,by decide⟩) (atomRight ⟨8264,by decide⟩) := by
  have hs : atomSpan ⟨8264,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8264,by decide⟩ = (⟨30242486123,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8264,by decide⟩ = (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8264_0_0j0
  · exact n8264_0_0j1
  · exact n8264_0_0j2
  · exact n8264_0_0j3
  · exact n8264_0_0j4
  · exact n8264_0_0j5
  · exact n8264_0_0j6
  · exact n8264_0_0j7
  · exact n8264_0_0j8
  · exact n8264_0_0j9
  · exact n8264_0_0j10
private theorem n8265_0_0j0 : SpanFeatureComponent (atomOwner ⟨8265,by decide⟩) 133 (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8265_0_0v (by simp) n8265_0_0t0
private theorem n8265_0_0j1 : SpanFeatureComponent (atomOwner ⟨8265,by decide⟩) 133 (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8265_0_0v (by simp) n8265_0_0t1
private theorem n8265_0_0j2 : SpanFeatureComponent (atomOwner ⟨8265,by decide⟩) 133 (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8265_0_0v (by simp) n8265_0_0t2
private theorem n8265_0_0j3 : SpanFeatureComponent (atomOwner ⟨8265,by decide⟩) 133 (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8265_0_0v (by simp) n8265_0_0t3
private theorem n8265_0_0j5 : SpanFeatureComponent (atomOwner ⟨8265,by decide⟩) 133 (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8265_0_0v (by simp) n8265_0_0t5
private theorem n8265_0_0j6 : SpanFeatureComponent (atomOwner ⟨8265,by decide⟩) 133 (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8265_0_0v (fun _ => activeSpan133) n8265_0_0t6
private theorem n8265_0_0j7 : SpanFeatureComponent (atomOwner ⟨8265,by decide⟩) 133 (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8265_0_0v (by simp) n8265_0_0t7
private theorem n8265_0_0j8 : SpanFeatureComponent (atomOwner ⟨8265,by decide⟩) 133 (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8265_0_0v (by simp) n8265_0_0t8
private theorem n8265_0_0j9 : SpanFeatureComponent (atomOwner ⟨8265,by decide⟩) 133 (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8265_0_0v (by simp) n8265_0_0t9
private theorem n8265_0_0j4 : SpanFeatureComponent (atomOwner ⟨8265,by decide⟩) 133 (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8265_valid endpointValue8266_valid endpointPass8265_4
private theorem n8265_0_0j10 : SpanFeatureComponent (atomOwner ⟨8265,by decide⟩) 133 (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8265_valid endpointValue8266_valid endpointPass8265_10
theorem atomReplay8265 : Numerics.SpanFeatureBounds (atomOwner ⟨8265,by decide⟩) (atomSpan ⟨8265,by decide⟩) (atomLeft ⟨8265,by decide⟩) (atomRight ⟨8265,by decide⟩) := by
  have hs : atomSpan ⟨8265,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8265,by decide⟩ = (⟨3780365993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8265,by decide⟩ = (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8265_0_0j0
  · exact n8265_0_0j1
  · exact n8265_0_0j2
  · exact n8265_0_0j3
  · exact n8265_0_0j4
  · exact n8265_0_0j5
  · exact n8265_0_0j6
  · exact n8265_0_0j7
  · exact n8265_0_0j8
  · exact n8265_0_0j9
  · exact n8265_0_0j10
private theorem n8266_0_0j0 : SpanFeatureComponent (atomOwner ⟨8266,by decide⟩) 133 (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) (⟨7383743,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8266_0_0v (by simp) n8266_0_0t0
private theorem n8266_0_0j1 : SpanFeatureComponent (atomOwner ⟨8266,by decide⟩) 133 (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) (⟨7383743,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8266_0_0v (by simp) n8266_0_0t1
private theorem n8266_0_0j2 : SpanFeatureComponent (atomOwner ⟨8266,by decide⟩) 133 (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) (⟨7383743,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8266_0_0v (by simp) n8266_0_0t2
private theorem n8266_0_0j3 : SpanFeatureComponent (atomOwner ⟨8266,by decide⟩) 133 (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) (⟨7383743,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8266_0_0v (by simp) n8266_0_0t3
private theorem n8266_0_0j5 : SpanFeatureComponent (atomOwner ⟨8266,by decide⟩) 133 (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) (⟨7383743,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8266_0_0v (by simp) n8266_0_0t5
private theorem n8266_0_0j6 : SpanFeatureComponent (atomOwner ⟨8266,by decide⟩) 133 (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) (⟨7383743,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8266_0_0v (fun _ => activeSpan133) n8266_0_0t6
private theorem n8266_0_0j7 : SpanFeatureComponent (atomOwner ⟨8266,by decide⟩) 133 (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) (⟨7383743,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8266_0_0v (by simp) n8266_0_0t7
private theorem n8266_0_0j8 : SpanFeatureComponent (atomOwner ⟨8266,by decide⟩) 133 (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) (⟨7383743,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8266_0_0v (by simp) n8266_0_0t8
private theorem n8266_0_0j9 : SpanFeatureComponent (atomOwner ⟨8266,by decide⟩) 133 (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) (⟨7383743,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8266_0_0v (by simp) n8266_0_0t9
private theorem n8266_0_0j4 : SpanFeatureComponent (atomOwner ⟨8266,by decide⟩) 133 (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) (⟨7383743,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8266_valid endpointValue8267_valid endpointPass8266_4
private theorem n8266_0_0j10 : SpanFeatureComponent (atomOwner ⟨8266,by decide⟩) 133 (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) (⟨7383743,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8266_valid endpointValue8267_valid endpointPass8266_10
theorem atomReplay8266 : Numerics.SpanFeatureBounds (atomOwner ⟨8266,by decide⟩) (atomSpan ⟨8266,by decide⟩) (atomLeft ⟨8266,by decide⟩) (atomRight ⟨8266,by decide⟩) := by
  have hs : atomSpan ⟨8266,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8266,by decide⟩ = (⟨1120124803,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8266,by decide⟩ = (⟨7383743,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8266_0_0j0
  · exact n8266_0_0j1
  · exact n8266_0_0j2
  · exact n8266_0_0j3
  · exact n8266_0_0j4
  · exact n8266_0_0j5
  · exact n8266_0_0j6
  · exact n8266_0_0j7
  · exact n8266_0_0j8
  · exact n8266_0_0j9
  · exact n8266_0_0j10
private theorem n8267_0_0j0 : SpanFeatureComponent (atomOwner ⟨8267,by decide⟩) 133 (⟨7383743,11059200,by decide,by decide⟩ : ℚ) (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8267_0_0v (by simp) n8267_0_0t0
private theorem n8267_0_0j1 : SpanFeatureComponent (atomOwner ⟨8267,by decide⟩) 133 (⟨7383743,11059200,by decide,by decide⟩ : ℚ) (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8267_0_0v (by simp) n8267_0_0t1
private theorem n8267_0_0j2 : SpanFeatureComponent (atomOwner ⟨8267,by decide⟩) 133 (⟨7383743,11059200,by decide,by decide⟩ : ℚ) (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8267_0_0v (by simp) n8267_0_0t2
private theorem n8267_0_0j3 : SpanFeatureComponent (atomOwner ⟨8267,by decide⟩) 133 (⟨7383743,11059200,by decide,by decide⟩ : ℚ) (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8267_0_0v (by simp) n8267_0_0t3
private theorem n8267_0_0j5 : SpanFeatureComponent (atomOwner ⟨8267,by decide⟩) 133 (⟨7383743,11059200,by decide,by decide⟩ : ℚ) (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8267_0_0v (by simp) n8267_0_0t5
private theorem n8267_0_0j6 : SpanFeatureComponent (atomOwner ⟨8267,by decide⟩) 133 (⟨7383743,11059200,by decide,by decide⟩ : ℚ) (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8267_0_0v (fun _ => activeSpan133) n8267_0_0t6
private theorem n8267_0_0j7 : SpanFeatureComponent (atomOwner ⟨8267,by decide⟩) 133 (⟨7383743,11059200,by decide,by decide⟩ : ℚ) (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8267_0_0v (by simp) n8267_0_0t7
private theorem n8267_0_0j8 : SpanFeatureComponent (atomOwner ⟨8267,by decide⟩) 133 (⟨7383743,11059200,by decide,by decide⟩ : ℚ) (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8267_0_0v (by simp) n8267_0_0t8
private theorem n8267_0_0j9 : SpanFeatureComponent (atomOwner ⟨8267,by decide⟩) 133 (⟨7383743,11059200,by decide,by decide⟩ : ℚ) (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8267_0_0v (by simp) n8267_0_0t9
private theorem n8267_0_0j4 : SpanFeatureComponent (atomOwner ⟨8267,by decide⟩) 133 (⟨7383743,11059200,by decide,by decide⟩ : ℚ) (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8267_valid endpointValue8268_valid endpointPass8267_4
private theorem n8267_0_0j10 : SpanFeatureComponent (atomOwner ⟨8267,by decide⟩) 133 (⟨7383743,11059200,by decide,by decide⟩ : ℚ) (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8267_valid endpointValue8268_valid endpointPass8267_10
theorem atomReplay8267 : Numerics.SpanFeatureBounds (atomOwner ⟨8267,by decide⟩) (atomSpan ⟨8267,by decide⟩) (atomLeft ⟨8267,by decide⟩) (atomRight ⟨8267,by decide⟩) := by
  have hs : atomSpan ⟨8267,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8267,by decide⟩ = (⟨7383743,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8267,by decide⟩ = (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8267_0_0j0
  · exact n8267_0_0j1
  · exact n8267_0_0j2
  · exact n8267_0_0j3
  · exact n8267_0_0j4
  · exact n8267_0_0j5
  · exact n8267_0_0j6
  · exact n8267_0_0j7
  · exact n8267_0_0j8
  · exact n8267_0_0j9
  · exact n8267_0_0j10
private theorem n8268_0_0j0 : SpanFeatureComponent (atomOwner ⟨8268,by decide⟩) 133 (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) (⟨140021733,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8268_0_0v (by simp) n8268_0_0t0
private theorem n8268_0_0j1 : SpanFeatureComponent (atomOwner ⟨8268,by decide⟩) 133 (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) (⟨140021733,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8268_0_0v (by simp) n8268_0_0t1
private theorem n8268_0_0j2 : SpanFeatureComponent (atomOwner ⟨8268,by decide⟩) 133 (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) (⟨140021733,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8268_0_0v (by simp) n8268_0_0t2
private theorem n8268_0_0j3 : SpanFeatureComponent (atomOwner ⟨8268,by decide⟩) 133 (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) (⟨140021733,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8268_0_0v (by simp) n8268_0_0t3
private theorem n8268_0_0j5 : SpanFeatureComponent (atomOwner ⟨8268,by decide⟩) 133 (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) (⟨140021733,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8268_0_0v (by simp) n8268_0_0t5
private theorem n8268_0_0j6 : SpanFeatureComponent (atomOwner ⟨8268,by decide⟩) 133 (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) (⟨140021733,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8268_0_0v (fun _ => activeSpan133) n8268_0_0t6
private theorem n8268_0_0j7 : SpanFeatureComponent (atomOwner ⟨8268,by decide⟩) 133 (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) (⟨140021733,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8268_0_0v (by simp) n8268_0_0t7
private theorem n8268_0_0j8 : SpanFeatureComponent (atomOwner ⟨8268,by decide⟩) 133 (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) (⟨140021733,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8268_0_0v (by simp) n8268_0_0t8
private theorem n8268_0_0j9 : SpanFeatureComponent (atomOwner ⟨8268,by decide⟩) 133 (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) (⟨140021733,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8268_0_0v (by simp) n8268_0_0t9
private theorem n8268_0_0j4 : SpanFeatureComponent (atomOwner ⟨8268,by decide⟩) 133 (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) (⟨140021733,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8268_valid endpointValue8269_valid endpointPass8268_4
private theorem n8268_0_0j10 : SpanFeatureComponent (atomOwner ⟨8268,by decide⟩) 133 (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) (⟨140021733,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8268_valid endpointValue8269_valid endpointPass8268_10
theorem atomReplay8268 : Numerics.SpanFeatureBounds (atomOwner ⟨8268,by decide⟩) (atomSpan ⟨8268,by decide⟩) (atomLeft ⟨8268,by decide⟩) (atomRight ⟨8268,by decide⟩) := by
  have hs : atomSpan ⟨8268,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8268,by decide⟩ = (⟨30244252879,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8268,by decide⟩ = (⟨140021733,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8268_0_0j0
  · exact n8268_0_0j1
  · exact n8268_0_0j2
  · exact n8268_0_0j3
  · exact n8268_0_0j4
  · exact n8268_0_0j5
  · exact n8268_0_0j6
  · exact n8268_0_0j7
  · exact n8268_0_0j8
  · exact n8268_0_0j9
  · exact n8268_0_0j10
private theorem n8269_0_0j0 : SpanFeatureComponent (atomOwner ⟨8269,by decide⟩) 133 (⟨140021733,209715200,by decide,by decide⟩ : ℚ) (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8269_0_0v (by simp) n8269_0_0t0
private theorem n8269_0_0j1 : SpanFeatureComponent (atomOwner ⟨8269,by decide⟩) 133 (⟨140021733,209715200,by decide,by decide⟩ : ℚ) (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8269_0_0v (by simp) n8269_0_0t1
private theorem n8269_0_0j2 : SpanFeatureComponent (atomOwner ⟨8269,by decide⟩) 133 (⟨140021733,209715200,by decide,by decide⟩ : ℚ) (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8269_0_0v (by simp) n8269_0_0t2
private theorem n8269_0_0j3 : SpanFeatureComponent (atomOwner ⟨8269,by decide⟩) 133 (⟨140021733,209715200,by decide,by decide⟩ : ℚ) (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8269_0_0v (by simp) n8269_0_0t3
private theorem n8269_0_0j5 : SpanFeatureComponent (atomOwner ⟨8269,by decide⟩) 133 (⟨140021733,209715200,by decide,by decide⟩ : ℚ) (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8269_0_0v (by simp) n8269_0_0t5
private theorem n8269_0_0j6 : SpanFeatureComponent (atomOwner ⟨8269,by decide⟩) 133 (⟨140021733,209715200,by decide,by decide⟩ : ℚ) (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8269_0_0v (fun _ => activeSpan133) n8269_0_0t6
private theorem n8269_0_0j7 : SpanFeatureComponent (atomOwner ⟨8269,by decide⟩) 133 (⟨140021733,209715200,by decide,by decide⟩ : ℚ) (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8269_0_0v (by simp) n8269_0_0t7
private theorem n8269_0_0j8 : SpanFeatureComponent (atomOwner ⟨8269,by decide⟩) 133 (⟨140021733,209715200,by decide,by decide⟩ : ℚ) (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8269_0_0v (by simp) n8269_0_0t8
private theorem n8269_0_0j9 : SpanFeatureComponent (atomOwner ⟨8269,by decide⟩) 133 (⟨140021733,209715200,by decide,by decide⟩ : ℚ) (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8269_0_0v (by simp) n8269_0_0t9
private theorem n8269_0_0j4 : SpanFeatureComponent (atomOwner ⟨8269,by decide⟩) 133 (⟨140021733,209715200,by decide,by decide⟩ : ℚ) (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8269_valid endpointValue8270_valid endpointPass8269_4
private theorem n8269_0_0j10 : SpanFeatureComponent (atomOwner ⟨8269,by decide⟩) 133 (⟨140021733,209715200,by decide,by decide⟩ : ℚ) (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8269_valid endpointValue8270_valid endpointPass8269_10
theorem atomReplay8269 : Numerics.SpanFeatureBounds (atomOwner ⟨8269,by decide⟩) (atomSpan ⟨8269,by decide⟩) (atomLeft ⟨8269,by decide⟩) (atomRight ⟨8269,by decide⟩) := by
  have hs : atomSpan ⟨8269,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8269,by decide⟩ = (⟨140021733,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8269,by decide⟩ = (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8269_0_0j0
  · exact n8269_0_0j1
  · exact n8269_0_0j2
  · exact n8269_0_0j3
  · exact n8269_0_0j4
  · exact n8269_0_0j5
  · exact n8269_0_0j6
  · exact n8269_0_0j7
  · exact n8269_0_0j8
  · exact n8269_0_0j9
  · exact n8269_0_0j10
private theorem n8270_0_0j0 : SpanFeatureComponent (atomOwner ⟨8270,by decide⟩) 133 (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) (⟨472587139,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8270_0_0v (by simp) n8270_0_0t0
private theorem n8270_0_0j1 : SpanFeatureComponent (atomOwner ⟨8270,by decide⟩) 133 (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) (⟨472587139,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8270_0_0v (by simp) n8270_0_0t1
private theorem n8270_0_0j2 : SpanFeatureComponent (atomOwner ⟨8270,by decide⟩) 133 (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) (⟨472587139,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8270_0_0v (by simp) n8270_0_0t2
private theorem n8270_0_0j3 : SpanFeatureComponent (atomOwner ⟨8270,by decide⟩) 133 (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) (⟨472587139,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8270_0_0v (by simp) n8270_0_0t3
private theorem n8270_0_0j5 : SpanFeatureComponent (atomOwner ⟨8270,by decide⟩) 133 (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) (⟨472587139,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8270_0_0v (by simp) n8270_0_0t5
private theorem n8270_0_0j6 : SpanFeatureComponent (atomOwner ⟨8270,by decide⟩) 133 (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) (⟨472587139,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8270_0_0v (fun _ => activeSpan133) n8270_0_0t6
private theorem n8270_0_0j7 : SpanFeatureComponent (atomOwner ⟨8270,by decide⟩) 133 (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) (⟨472587139,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8270_0_0v (by simp) n8270_0_0t7
private theorem n8270_0_0j8 : SpanFeatureComponent (atomOwner ⟨8270,by decide⟩) 133 (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) (⟨472587139,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8270_0_0v (by simp) n8270_0_0t8
private theorem n8270_0_0j9 : SpanFeatureComponent (atomOwner ⟨8270,by decide⟩) 133 (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) (⟨472587139,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8270_0_0v (by simp) n8270_0_0t9
private theorem n8270_0_0j4 : SpanFeatureComponent (atomOwner ⟨8270,by decide⟩) 133 (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) (⟨472587139,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8270_valid endpointValue8271_valid endpointPass8270_4
private theorem n8270_0_0j10 : SpanFeatureComponent (atomOwner ⟨8270,by decide⟩) 133 (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) (⟨472587139,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8270_valid endpointValue8271_valid endpointPass8270_10
theorem atomReplay8270 : Numerics.SpanFeatureBounds (atomOwner ⟨8270,by decide⟩) (atomSpan ⟨8270,by decide⟩) (atomLeft ⟨8270,by decide⟩) (atomRight ⟨8270,by decide⟩) := by
  have hs : atomSpan ⟨8270,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8270,by decide⟩ = (⟨30245135669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8270,by decide⟩ = (⟨472587139,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8270_0_0j0
  · exact n8270_0_0j1
  · exact n8270_0_0j2
  · exact n8270_0_0j3
  · exact n8270_0_0j4
  · exact n8270_0_0j5
  · exact n8270_0_0j6
  · exact n8270_0_0j7
  · exact n8270_0_0j8
  · exact n8270_0_0j9
  · exact n8270_0_0j10
private theorem n8271_0_0j0 : SpanFeatureComponent (atomOwner ⟨8271,by decide⟩) 133 (⟨472587139,707788800,by decide,by decide⟩ : ℚ) (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8271_0_0v (by simp) n8271_0_0t0
private theorem n8271_0_0j1 : SpanFeatureComponent (atomOwner ⟨8271,by decide⟩) 133 (⟨472587139,707788800,by decide,by decide⟩ : ℚ) (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8271_0_0v (by simp) n8271_0_0t1
private theorem n8271_0_0j2 : SpanFeatureComponent (atomOwner ⟨8271,by decide⟩) 133 (⟨472587139,707788800,by decide,by decide⟩ : ℚ) (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8271_0_0v (by simp) n8271_0_0t2
private theorem n8271_0_0j3 : SpanFeatureComponent (atomOwner ⟨8271,by decide⟩) 133 (⟨472587139,707788800,by decide,by decide⟩ : ℚ) (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8271_0_0v (by simp) n8271_0_0t3
private theorem n8271_0_0j5 : SpanFeatureComponent (atomOwner ⟨8271,by decide⟩) 133 (⟨472587139,707788800,by decide,by decide⟩ : ℚ) (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8271_0_0v (by simp) n8271_0_0t5
private theorem n8271_0_0j6 : SpanFeatureComponent (atomOwner ⟨8271,by decide⟩) 133 (⟨472587139,707788800,by decide,by decide⟩ : ℚ) (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8271_0_0v (fun _ => activeSpan133) n8271_0_0t6
private theorem n8271_0_0j7 : SpanFeatureComponent (atomOwner ⟨8271,by decide⟩) 133 (⟨472587139,707788800,by decide,by decide⟩ : ℚ) (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8271_0_0v (by simp) n8271_0_0t7
private theorem n8271_0_0j8 : SpanFeatureComponent (atomOwner ⟨8271,by decide⟩) 133 (⟨472587139,707788800,by decide,by decide⟩ : ℚ) (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8271_0_0v (by simp) n8271_0_0t8
private theorem n8271_0_0j9 : SpanFeatureComponent (atomOwner ⟨8271,by decide⟩) 133 (⟨472587139,707788800,by decide,by decide⟩ : ℚ) (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8271_0_0v (by simp) n8271_0_0t9
private theorem n8271_0_0j4 : SpanFeatureComponent (atomOwner ⟨8271,by decide⟩) 133 (⟨472587139,707788800,by decide,by decide⟩ : ℚ) (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8271_valid endpointValue8272_valid endpointPass8271_4
private theorem n8271_0_0j10 : SpanFeatureComponent (atomOwner ⟨8271,by decide⟩) 133 (⟨472587139,707788800,by decide,by decide⟩ : ℚ) (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8271_valid endpointValue8272_valid endpointPass8271_10
theorem atomReplay8271 : Numerics.SpanFeatureBounds (atomOwner ⟨8271,by decide⟩) (atomSpan ⟨8271,by decide⟩) (atomLeft ⟨8271,by decide⟩) (atomRight ⟨8271,by decide⟩) := by
  have hs : atomSpan ⟨8271,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8271,by decide⟩ = (⟨472587139,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8271,by decide⟩ = (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8271_0_0j0
  · exact n8271_0_0j1
  · exact n8271_0_0j2
  · exact n8271_0_0j3
  · exact n8271_0_0j4
  · exact n8271_0_0j5
  · exact n8271_0_0j6
  · exact n8271_0_0j7
  · exact n8271_0_0j8
  · exact n8271_0_0j9
  · exact n8271_0_0j10
private theorem n8272_0_0j0 : SpanFeatureComponent (atomOwner ⟨8272,by decide⟩) 133 (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8272_0_0v (by simp) n8272_0_0t0
private theorem n8272_0_0j1 : SpanFeatureComponent (atomOwner ⟨8272,by decide⟩) 133 (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8272_0_0v (by simp) n8272_0_0t1
private theorem n8272_0_0j2 : SpanFeatureComponent (atomOwner ⟨8272,by decide⟩) 133 (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8272_0_0v (by simp) n8272_0_0t2
private theorem n8272_0_0j3 : SpanFeatureComponent (atomOwner ⟨8272,by decide⟩) 133 (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8272_0_0v (by simp) n8272_0_0t3
private theorem n8272_0_0j5 : SpanFeatureComponent (atomOwner ⟨8272,by decide⟩) 133 (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8272_0_0v (by simp) n8272_0_0t5
private theorem n8272_0_0j6 : SpanFeatureComponent (atomOwner ⟨8272,by decide⟩) 133 (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8272_0_0v (fun _ => activeSpan133) n8272_0_0t6
private theorem n8272_0_0j7 : SpanFeatureComponent (atomOwner ⟨8272,by decide⟩) 133 (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8272_0_0v (by simp) n8272_0_0t7
private theorem n8272_0_0j8 : SpanFeatureComponent (atomOwner ⟨8272,by decide⟩) 133 (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8272_0_0v (by simp) n8272_0_0t8
private theorem n8272_0_0j9 : SpanFeatureComponent (atomOwner ⟨8272,by decide⟩) 133 (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8272_0_0v (by simp) n8272_0_0t9
private theorem n8272_0_0j4 : SpanFeatureComponent (atomOwner ⟨8272,by decide⟩) 133 (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8272_valid endpointValue8273_valid endpointPass8272_4
private theorem n8272_0_0j10 : SpanFeatureComponent (atomOwner ⟨8272,by decide⟩) 133 (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8272_valid endpointValue8273_valid endpointPass8272_10
theorem atomReplay8272 : Numerics.SpanFeatureBounds (atomOwner ⟨8272,by decide⟩) (atomSpan ⟨8272,by decide⟩) (atomLeft ⟨8272,by decide⟩) (atomRight ⟨8272,by decide⟩) := by
  have hs : atomSpan ⟨8272,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8272,by decide⟩ = (⟨1120222889,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8272,by decide⟩ = (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8272_0_0j0
  · exact n8272_0_0j1
  · exact n8272_0_0j2
  · exact n8272_0_0j3
  · exact n8272_0_0j4
  · exact n8272_0_0j5
  · exact n8272_0_0j6
  · exact n8272_0_0j7
  · exact n8272_0_0j8
  · exact n8272_0_0j9
  · exact n8272_0_0j10
private theorem n8273_0_0j0 : SpanFeatureComponent (atomOwner ⟨8273,by decide⟩) 133 (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8273_0_0v (by simp) n8273_0_0t0
private theorem n8273_0_0j1 : SpanFeatureComponent (atomOwner ⟨8273,by decide⟩) 133 (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8273_0_0v (by simp) n8273_0_0t1
private theorem n8273_0_0j2 : SpanFeatureComponent (atomOwner ⟨8273,by decide⟩) 133 (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8273_0_0v (by simp) n8273_0_0t2
private theorem n8273_0_0j3 : SpanFeatureComponent (atomOwner ⟨8273,by decide⟩) 133 (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8273_0_0v (by simp) n8273_0_0t3
private theorem n8273_0_0j5 : SpanFeatureComponent (atomOwner ⟨8273,by decide⟩) 133 (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8273_0_0v (by simp) n8273_0_0t5
private theorem n8273_0_0j6 : SpanFeatureComponent (atomOwner ⟨8273,by decide⟩) 133 (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8273_0_0v (fun _ => activeSpan133) n8273_0_0t6
private theorem n8273_0_0j7 : SpanFeatureComponent (atomOwner ⟨8273,by decide⟩) 133 (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8273_0_0v (by simp) n8273_0_0t7
private theorem n8273_0_0j8 : SpanFeatureComponent (atomOwner ⟨8273,by decide⟩) 133 (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8273_0_0v (by simp) n8273_0_0t8
private theorem n8273_0_0j9 : SpanFeatureComponent (atomOwner ⟨8273,by decide⟩) 133 (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8273_0_0v (by simp) n8273_0_0t9
private theorem n8273_0_0j4 : SpanFeatureComponent (atomOwner ⟨8273,by decide⟩) 133 (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8273_valid endpointValue8274_valid endpointPass8273_4
private theorem n8273_0_0j10 : SpanFeatureComponent (atomOwner ⟨8273,by decide⟩) 133 (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8273_valid endpointValue8274_valid endpointPass8273_10
theorem atomReplay8273 : Numerics.SpanFeatureBounds (atomOwner ⟨8273,by decide⟩) (atomSpan ⟨8273,by decide⟩) (atomLeft ⟨8273,by decide⟩) (atomRight ⟨8273,by decide⟩) := by
  have hs : atomSpan ⟨8273,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8273,by decide⟩ = (⟨3780807373,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8273,by decide⟩ = (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8273_0_0j0
  · exact n8273_0_0j1
  · exact n8273_0_0j2
  · exact n8273_0_0j3
  · exact n8273_0_0j4
  · exact n8273_0_0j5
  · exact n8273_0_0j6
  · exact n8273_0_0j7
  · exact n8273_0_0j8
  · exact n8273_0_0j9
  · exact n8273_0_0j10
private theorem n8274_0_0j0 : SpanFeatureComponent (atomOwner ⟨8274,by decide⟩) 133 (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) (⟨2188031,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8274_0_0v (by simp) n8274_0_0t0
private theorem n8274_0_0j1 : SpanFeatureComponent (atomOwner ⟨8274,by decide⟩) 133 (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) (⟨2188031,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8274_0_0v (by simp) n8274_0_0t1
private theorem n8274_0_0j2 : SpanFeatureComponent (atomOwner ⟨8274,by decide⟩) 133 (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) (⟨2188031,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8274_0_0v (by simp) n8274_0_0t2
private theorem n8274_0_0j3 : SpanFeatureComponent (atomOwner ⟨8274,by decide⟩) 133 (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) (⟨2188031,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8274_0_0v (by simp) n8274_0_0t3
private theorem n8274_0_0j5 : SpanFeatureComponent (atomOwner ⟨8274,by decide⟩) 133 (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) (⟨2188031,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8274_0_0v (by simp) n8274_0_0t5
private theorem n8274_0_0j6 : SpanFeatureComponent (atomOwner ⟨8274,by decide⟩) 133 (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) (⟨2188031,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8274_0_0v (fun _ => activeSpan133) n8274_0_0t6
private theorem n8274_0_0j7 : SpanFeatureComponent (atomOwner ⟨8274,by decide⟩) 133 (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) (⟨2188031,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8274_0_0v (by simp) n8274_0_0t7
private theorem n8274_0_0j8 : SpanFeatureComponent (atomOwner ⟨8274,by decide⟩) 133 (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) (⟨2188031,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8274_0_0v (by simp) n8274_0_0t8
private theorem n8274_0_0j9 : SpanFeatureComponent (atomOwner ⟨8274,by decide⟩) 133 (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) (⟨2188031,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8274_0_0v (by simp) n8274_0_0t9
private theorem n8274_0_0j4 : SpanFeatureComponent (atomOwner ⟨8274,by decide⟩) 133 (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) (⟨2188031,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8274_valid endpointValue8275_valid endpointPass8274_4
private theorem n8274_0_0j10 : SpanFeatureComponent (atomOwner ⟨8274,by decide⟩) 133 (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) (⟨2188031,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8274_valid endpointValue8275_valid endpointPass8274_10
theorem atomReplay8274 : Numerics.SpanFeatureBounds (atomOwner ⟨8274,by decide⟩) (atomSpan ⟨8274,by decide⟩) (atomLeft ⟨8274,by decide⟩) (atomRight ⟨8274,by decide⟩) := by
  have hs : atomSpan ⟨8274,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8274,by decide⟩ = (⟨30246899833,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8274,by decide⟩ = (⟨2188031,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8274_0_0j0
  · exact n8274_0_0j1
  · exact n8274_0_0j2
  · exact n8274_0_0j3
  · exact n8274_0_0j4
  · exact n8274_0_0j5
  · exact n8274_0_0j6
  · exact n8274_0_0j7
  · exact n8274_0_0j8
  · exact n8274_0_0j9
  · exact n8274_0_0j10
private theorem n8275_0_0j0 : SpanFeatureComponent (atomOwner ⟨8275,by decide⟩) 133 (⟨2188031,3276800,by decide,by decide⟩ : ℚ) (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8275_0_0v (by simp) n8275_0_0t0
private theorem n8275_0_0j1 : SpanFeatureComponent (atomOwner ⟨8275,by decide⟩) 133 (⟨2188031,3276800,by decide,by decide⟩ : ℚ) (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8275_0_0v (by simp) n8275_0_0t1
private theorem n8275_0_0j2 : SpanFeatureComponent (atomOwner ⟨8275,by decide⟩) 133 (⟨2188031,3276800,by decide,by decide⟩ : ℚ) (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8275_0_0v (by simp) n8275_0_0t2
private theorem n8275_0_0j3 : SpanFeatureComponent (atomOwner ⟨8275,by decide⟩) 133 (⟨2188031,3276800,by decide,by decide⟩ : ℚ) (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8275_0_0v (by simp) n8275_0_0t3
private theorem n8275_0_0j5 : SpanFeatureComponent (atomOwner ⟨8275,by decide⟩) 133 (⟨2188031,3276800,by decide,by decide⟩ : ℚ) (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8275_0_0v (by simp) n8275_0_0t5
private theorem n8275_0_0j6 : SpanFeatureComponent (atomOwner ⟨8275,by decide⟩) 133 (⟨2188031,3276800,by decide,by decide⟩ : ℚ) (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8275_0_0v (fun _ => activeSpan133) n8275_0_0t6
private theorem n8275_0_0j7 : SpanFeatureComponent (atomOwner ⟨8275,by decide⟩) 133 (⟨2188031,3276800,by decide,by decide⟩ : ℚ) (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8275_0_0v (by simp) n8275_0_0t7
private theorem n8275_0_0j8 : SpanFeatureComponent (atomOwner ⟨8275,by decide⟩) 133 (⟨2188031,3276800,by decide,by decide⟩ : ℚ) (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8275_0_0v (by simp) n8275_0_0t8
private theorem n8275_0_0j9 : SpanFeatureComponent (atomOwner ⟨8275,by decide⟩) 133 (⟨2188031,3276800,by decide,by decide⟩ : ℚ) (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8275_0_0v (by simp) n8275_0_0t9
private theorem n8275_0_0j4 : SpanFeatureComponent (atomOwner ⟨8275,by decide⟩) 133 (⟨2188031,3276800,by decide,by decide⟩ : ℚ) (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8275_valid endpointValue8276_valid endpointPass8275_4
private theorem n8275_0_0j10 : SpanFeatureComponent (atomOwner ⟨8275,by decide⟩) 133 (⟨2188031,3276800,by decide,by decide⟩ : ℚ) (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8275_valid endpointValue8276_valid endpointPass8275_10
theorem atomReplay8275 : Numerics.SpanFeatureBounds (atomOwner ⟨8275,by decide⟩) (atomSpan ⟨8275,by decide⟩) (atomLeft ⟨8275,by decide⟩) (atomRight ⟨8275,by decide⟩) := by
  have hs : atomSpan ⟨8275,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8275,by decide⟩ = (⟨2188031,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8275,by decide⟩ = (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8275_0_0j0
  · exact n8275_0_0j1
  · exact n8275_0_0j2
  · exact n8275_0_0j3
  · exact n8275_0_0j4
  · exact n8275_0_0j5
  · exact n8275_0_0j6
  · exact n8275_0_0j7
  · exact n8275_0_0j8
  · exact n8275_0_0j9
  · exact n8275_0_0j10
private theorem n8276_0_0j0 : SpanFeatureComponent (atomOwner ⟨8276,by decide⟩) 133 (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8276_0_0v (by simp) n8276_0_0t0
private theorem n8276_0_0j1 : SpanFeatureComponent (atomOwner ⟨8276,by decide⟩) 133 (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8276_0_0v (by simp) n8276_0_0t1
private theorem n8276_0_0j2 : SpanFeatureComponent (atomOwner ⟨8276,by decide⟩) 133 (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8276_0_0v (by simp) n8276_0_0t2
private theorem n8276_0_0j3 : SpanFeatureComponent (atomOwner ⟨8276,by decide⟩) 133 (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8276_0_0v (by simp) n8276_0_0t3
private theorem n8276_0_0j5 : SpanFeatureComponent (atomOwner ⟨8276,by decide⟩) 133 (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8276_0_0v (by simp) n8276_0_0t5
private theorem n8276_0_0j6 : SpanFeatureComponent (atomOwner ⟨8276,by decide⟩) 133 (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8276_0_0v (fun _ => activeSpan133) n8276_0_0t6
private theorem n8276_0_0j7 : SpanFeatureComponent (atomOwner ⟨8276,by decide⟩) 133 (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8276_0_0v (by simp) n8276_0_0t7
private theorem n8276_0_0j8 : SpanFeatureComponent (atomOwner ⟨8276,by decide⟩) 133 (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8276_0_0v (by simp) n8276_0_0t8
private theorem n8276_0_0j9 : SpanFeatureComponent (atomOwner ⟨8276,by decide⟩) 133 (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8276_0_0v (by simp) n8276_0_0t9
private theorem n8276_0_0j4 : SpanFeatureComponent (atomOwner ⟨8276,by decide⟩) 133 (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8276_valid endpointValue8277_valid endpointPass8276_4
private theorem n8276_0_0j10 : SpanFeatureComponent (atomOwner ⟨8276,by decide⟩) 133 (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8276_valid endpointValue8277_valid endpointPass8276_10
theorem atomReplay8276 : Numerics.SpanFeatureBounds (atomOwner ⟨8276,by decide⟩) (atomSpan ⟨8276,by decide⟩) (atomLeft ⟨8276,by decide⟩) (atomRight ⟨8276,by decide⟩) := by
  have hs : atomSpan ⟨8276,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8276,by decide⟩ = (⟨30247781111,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8276,by decide⟩ = (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8276_0_0j0
  · exact n8276_0_0j1
  · exact n8276_0_0j2
  · exact n8276_0_0j3
  · exact n8276_0_0j4
  · exact n8276_0_0j5
  · exact n8276_0_0j6
  · exact n8276_0_0j7
  · exact n8276_0_0j8
  · exact n8276_0_0j9
  · exact n8276_0_0j10
private theorem n8277_0_0j0 : SpanFeatureComponent (atomOwner ⟨8277,by decide⟩) 133 (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8277_0_0v (by simp) n8277_0_0t0
private theorem n8277_0_0j1 : SpanFeatureComponent (atomOwner ⟨8277,by decide⟩) 133 (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8277_0_0v (by simp) n8277_0_0t1
private theorem n8277_0_0j2 : SpanFeatureComponent (atomOwner ⟨8277,by decide⟩) 133 (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8277_0_0v (by simp) n8277_0_0t2
private theorem n8277_0_0j3 : SpanFeatureComponent (atomOwner ⟨8277,by decide⟩) 133 (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8277_0_0v (by simp) n8277_0_0t3
private theorem n8277_0_0j5 : SpanFeatureComponent (atomOwner ⟨8277,by decide⟩) 133 (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8277_0_0v (by simp) n8277_0_0t5
private theorem n8277_0_0j6 : SpanFeatureComponent (atomOwner ⟨8277,by decide⟩) 133 (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8277_0_0v (fun _ => activeSpan133) n8277_0_0t6
private theorem n8277_0_0j7 : SpanFeatureComponent (atomOwner ⟨8277,by decide⟩) 133 (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8277_0_0v (by simp) n8277_0_0t7
private theorem n8277_0_0j8 : SpanFeatureComponent (atomOwner ⟨8277,by decide⟩) 133 (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8277_0_0v (by simp) n8277_0_0t8
private theorem n8277_0_0j9 : SpanFeatureComponent (atomOwner ⟨8277,by decide⟩) 133 (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8277_0_0v (by simp) n8277_0_0t9
private theorem n8277_0_0j4 : SpanFeatureComponent (atomOwner ⟨8277,by decide⟩) 133 (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8277_valid endpointValue8278_valid endpointPass8277_4
private theorem n8277_0_0j10 : SpanFeatureComponent (atomOwner ⟨8277,by decide⟩) 133 (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8277_valid endpointValue8278_valid endpointPass8277_10
theorem atomReplay8277 : Numerics.SpanFeatureBounds (atomOwner ⟨8277,by decide⟩) (atomSpan ⟨8277,by decide⟩) (atomLeft ⟨8277,by decide⟩) (atomRight ⟨8277,by decide⟩) := by
  have hs : atomSpan ⟨8277,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8277,by decide⟩ = (⟨3781027691,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8277,by decide⟩ = (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8277_0_0j0
  · exact n8277_0_0j1
  · exact n8277_0_0j2
  · exact n8277_0_0j3
  · exact n8277_0_0j4
  · exact n8277_0_0j5
  · exact n8277_0_0j6
  · exact n8277_0_0j7
  · exact n8277_0_0j8
  · exact n8277_0_0j9
  · exact n8277_0_0j10
private theorem n8278_0_0j0 : SpanFeatureComponent (atomOwner ⟨8278,by decide⟩) 133 (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) (⟨472642217,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8278_0_0v (by simp) n8278_0_0t0
private theorem n8278_0_0j1 : SpanFeatureComponent (atomOwner ⟨8278,by decide⟩) 133 (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) (⟨472642217,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8278_0_0v (by simp) n8278_0_0t1
private theorem n8278_0_0j2 : SpanFeatureComponent (atomOwner ⟨8278,by decide⟩) 133 (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) (⟨472642217,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8278_0_0v (by simp) n8278_0_0t2
private theorem n8278_0_0j3 : SpanFeatureComponent (atomOwner ⟨8278,by decide⟩) 133 (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) (⟨472642217,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8278_0_0v (by simp) n8278_0_0t3
private theorem n8278_0_0j5 : SpanFeatureComponent (atomOwner ⟨8278,by decide⟩) 133 (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) (⟨472642217,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8278_0_0v (by simp) n8278_0_0t5
private theorem n8278_0_0j6 : SpanFeatureComponent (atomOwner ⟨8278,by decide⟩) 133 (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) (⟨472642217,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8278_0_0v (fun _ => activeSpan133) n8278_0_0t6
private theorem n8278_0_0j7 : SpanFeatureComponent (atomOwner ⟨8278,by decide⟩) 133 (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) (⟨472642217,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8278_0_0v (by simp) n8278_0_0t7
private theorem n8278_0_0j8 : SpanFeatureComponent (atomOwner ⟨8278,by decide⟩) 133 (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) (⟨472642217,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8278_0_0v (by simp) n8278_0_0t8
private theorem n8278_0_0j9 : SpanFeatureComponent (atomOwner ⟨8278,by decide⟩) 133 (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) (⟨472642217,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8278_0_0v (by simp) n8278_0_0t9
private theorem n8278_0_0j4 : SpanFeatureComponent (atomOwner ⟨8278,by decide⟩) 133 (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) (⟨472642217,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8278_valid endpointValue8279_valid endpointPass8278_4
private theorem n8278_0_0j10 : SpanFeatureComponent (atomOwner ⟨8278,by decide⟩) 133 (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) (⟨472642217,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8278_valid endpointValue8279_valid endpointPass8278_10
theorem atomReplay8278 : Numerics.SpanFeatureBounds (atomOwner ⟨8278,by decide⟩) (atomSpan ⟨8278,by decide⟩) (atomLeft ⟨8278,by decide⟩) (atomRight ⟨8278,by decide⟩) := by
  have hs : atomSpan ⟨8278,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8278,by decide⟩ = (⟨1120320807,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8278,by decide⟩ = (⟨472642217,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8278_0_0j0
  · exact n8278_0_0j1
  · exact n8278_0_0j2
  · exact n8278_0_0j3
  · exact n8278_0_0j4
  · exact n8278_0_0j5
  · exact n8278_0_0j6
  · exact n8278_0_0j7
  · exact n8278_0_0j8
  · exact n8278_0_0j9
  · exact n8278_0_0j10
private theorem n8279_0_0j0 : SpanFeatureComponent (atomOwner ⟨8279,by decide⟩) 133 (⟨472642217,707788800,by decide,by decide⟩ : ℚ) (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8279_0_0v (by simp) n8279_0_0t0
private theorem n8279_0_0j1 : SpanFeatureComponent (atomOwner ⟨8279,by decide⟩) 133 (⟨472642217,707788800,by decide,by decide⟩ : ℚ) (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8279_0_0v (by simp) n8279_0_0t1
private theorem n8279_0_0j2 : SpanFeatureComponent (atomOwner ⟨8279,by decide⟩) 133 (⟨472642217,707788800,by decide,by decide⟩ : ℚ) (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8279_0_0v (by simp) n8279_0_0t2
private theorem n8279_0_0j3 : SpanFeatureComponent (atomOwner ⟨8279,by decide⟩) 133 (⟨472642217,707788800,by decide,by decide⟩ : ℚ) (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8279_0_0v (by simp) n8279_0_0t3
private theorem n8279_0_0j5 : SpanFeatureComponent (atomOwner ⟨8279,by decide⟩) 133 (⟨472642217,707788800,by decide,by decide⟩ : ℚ) (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8279_0_0v (by simp) n8279_0_0t5
private theorem n8279_0_0j6 : SpanFeatureComponent (atomOwner ⟨8279,by decide⟩) 133 (⟨472642217,707788800,by decide,by decide⟩ : ℚ) (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8279_0_0v (fun _ => activeSpan133) n8279_0_0t6
private theorem n8279_0_0j7 : SpanFeatureComponent (atomOwner ⟨8279,by decide⟩) 133 (⟨472642217,707788800,by decide,by decide⟩ : ℚ) (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8279_0_0v (by simp) n8279_0_0t7
private theorem n8279_0_0j8 : SpanFeatureComponent (atomOwner ⟨8279,by decide⟩) 133 (⟨472642217,707788800,by decide,by decide⟩ : ℚ) (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8279_0_0v (by simp) n8279_0_0t8
private theorem n8279_0_0j9 : SpanFeatureComponent (atomOwner ⟨8279,by decide⟩) 133 (⟨472642217,707788800,by decide,by decide⟩ : ℚ) (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8279_0_0v (by simp) n8279_0_0t9
private theorem n8279_0_0j4 : SpanFeatureComponent (atomOwner ⟨8279,by decide⟩) 133 (⟨472642217,707788800,by decide,by decide⟩ : ℚ) (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8279_valid endpointValue8280_valid endpointPass8279_4
private theorem n8279_0_0j10 : SpanFeatureComponent (atomOwner ⟨8279,by decide⟩) 133 (⟨472642217,707788800,by decide,by decide⟩ : ℚ) (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8279_valid endpointValue8280_valid endpointPass8279_10
theorem atomReplay8279 : Numerics.SpanFeatureBounds (atomOwner ⟨8279,by decide⟩) (atomSpan ⟨8279,by decide⟩) (atomLeft ⟨8279,by decide⟩) (atomRight ⟨8279,by decide⟩) := by
  have hs : atomSpan ⟨8279,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8279,by decide⟩ = (⟨472642217,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8279,by decide⟩ = (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8279_0_0j0
  · exact n8279_0_0j1
  · exact n8279_0_0j2
  · exact n8279_0_0j3
  · exact n8279_0_0j4
  · exact n8279_0_0j5
  · exact n8279_0_0j6
  · exact n8279_0_0j7
  · exact n8279_0_0j8
  · exact n8279_0_0j9
  · exact n8279_0_0j10
private theorem n8280_0_0j0 : SpanFeatureComponent (atomOwner ⟨8280,by decide⟩) 133 (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) (⟨140046211,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8280_0_0v (by simp) n8280_0_0t0
private theorem n8280_0_0j1 : SpanFeatureComponent (atomOwner ⟨8280,by decide⟩) 133 (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) (⟨140046211,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8280_0_0v (by simp) n8280_0_0t1
private theorem n8280_0_0j2 : SpanFeatureComponent (atomOwner ⟨8280,by decide⟩) 133 (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) (⟨140046211,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8280_0_0v (by simp) n8280_0_0t2
private theorem n8280_0_0j3 : SpanFeatureComponent (atomOwner ⟨8280,by decide⟩) 133 (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) (⟨140046211,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8280_0_0v (by simp) n8280_0_0t3
private theorem n8280_0_0j5 : SpanFeatureComponent (atomOwner ⟨8280,by decide⟩) 133 (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) (⟨140046211,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8280_0_0v (by simp) n8280_0_0t5
private theorem n8280_0_0j6 : SpanFeatureComponent (atomOwner ⟨8280,by decide⟩) 133 (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) (⟨140046211,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8280_0_0v (fun _ => activeSpan133) n8280_0_0t6
private theorem n8280_0_0j7 : SpanFeatureComponent (atomOwner ⟨8280,by decide⟩) 133 (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) (⟨140046211,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8280_0_0v (by simp) n8280_0_0t7
private theorem n8280_0_0j8 : SpanFeatureComponent (atomOwner ⟨8280,by decide⟩) 133 (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) (⟨140046211,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8280_0_0v (by simp) n8280_0_0t8
private theorem n8280_0_0j9 : SpanFeatureComponent (atomOwner ⟨8280,by decide⟩) 133 (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) (⟨140046211,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8280_0_0v (by simp) n8280_0_0t9
private theorem n8280_0_0j4 : SpanFeatureComponent (atomOwner ⟨8280,by decide⟩) 133 (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) (⟨140046211,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8280_valid endpointValue8281_valid endpointPass8280_4
private theorem n8280_0_0j10 : SpanFeatureComponent (atomOwner ⟨8280,by decide⟩) 133 (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) (⟨140046211,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8280_valid endpointValue8281_valid endpointPass8280_10
theorem atomReplay8280 : Numerics.SpanFeatureBounds (atomOwner ⟨8280,by decide⟩) (atomSpan ⟨8280,by decide⟩) (atomLeft ⟨8280,by decide⟩) (atomRight ⟨8280,by decide⟩) := by
  have hs : atomSpan ⟨8280,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8280,by decide⟩ = (⟨30249541819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8280,by decide⟩ = (⟨140046211,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8280_0_0j0
  · exact n8280_0_0j1
  · exact n8280_0_0j2
  · exact n8280_0_0j3
  · exact n8280_0_0j4
  · exact n8280_0_0j5
  · exact n8280_0_0j6
  · exact n8280_0_0j7
  · exact n8280_0_0j8
  · exact n8280_0_0j9
  · exact n8280_0_0j10
private theorem n8281_0_0j0 : SpanFeatureComponent (atomOwner ⟨8281,by decide⟩) 133 (⟨140046211,209715200,by decide,by decide⟩ : ℚ) (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8281_0_0v (by simp) n8281_0_0t0
private theorem n8281_0_0j1 : SpanFeatureComponent (atomOwner ⟨8281,by decide⟩) 133 (⟨140046211,209715200,by decide,by decide⟩ : ℚ) (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8281_0_0v (by simp) n8281_0_0t1
private theorem n8281_0_0j2 : SpanFeatureComponent (atomOwner ⟨8281,by decide⟩) 133 (⟨140046211,209715200,by decide,by decide⟩ : ℚ) (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8281_0_0v (by simp) n8281_0_0t2
private theorem n8281_0_0j3 : SpanFeatureComponent (atomOwner ⟨8281,by decide⟩) 133 (⟨140046211,209715200,by decide,by decide⟩ : ℚ) (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8281_0_0v (by simp) n8281_0_0t3
private theorem n8281_0_0j5 : SpanFeatureComponent (atomOwner ⟨8281,by decide⟩) 133 (⟨140046211,209715200,by decide,by decide⟩ : ℚ) (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8281_0_0v (by simp) n8281_0_0t5
private theorem n8281_0_0j6 : SpanFeatureComponent (atomOwner ⟨8281,by decide⟩) 133 (⟨140046211,209715200,by decide,by decide⟩ : ℚ) (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8281_0_0v (fun _ => activeSpan133) n8281_0_0t6
private theorem n8281_0_0j7 : SpanFeatureComponent (atomOwner ⟨8281,by decide⟩) 133 (⟨140046211,209715200,by decide,by decide⟩ : ℚ) (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8281_0_0v (by simp) n8281_0_0t7
private theorem n8281_0_0j8 : SpanFeatureComponent (atomOwner ⟨8281,by decide⟩) 133 (⟨140046211,209715200,by decide,by decide⟩ : ℚ) (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8281_0_0v (by simp) n8281_0_0t8
private theorem n8281_0_0j9 : SpanFeatureComponent (atomOwner ⟨8281,by decide⟩) 133 (⟨140046211,209715200,by decide,by decide⟩ : ℚ) (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8281_0_0v (by simp) n8281_0_0t9
private theorem n8281_0_0j4 : SpanFeatureComponent (atomOwner ⟨8281,by decide⟩) 133 (⟨140046211,209715200,by decide,by decide⟩ : ℚ) (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8281_valid endpointValue8282_valid endpointPass8281_4
private theorem n8281_0_0j10 : SpanFeatureComponent (atomOwner ⟨8281,by decide⟩) 133 (⟨140046211,209715200,by decide,by decide⟩ : ℚ) (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8281_valid endpointValue8282_valid endpointPass8281_10
theorem atomReplay8281 : Numerics.SpanFeatureBounds (atomOwner ⟨8281,by decide⟩) (atomSpan ⟨8281,by decide⟩) (atomLeft ⟨8281,by decide⟩) (atomRight ⟨8281,by decide⟩) := by
  have hs : atomSpan ⟨8281,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8281,by decide⟩ = (⟨140046211,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8281,by decide⟩ = (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8281_0_0j0
  · exact n8281_0_0j1
  · exact n8281_0_0j2
  · exact n8281_0_0j3
  · exact n8281_0_0j4
  · exact n8281_0_0j5
  · exact n8281_0_0j6
  · exact n8281_0_0j7
  · exact n8281_0_0j8
  · exact n8281_0_0j9
  · exact n8281_0_0j10
private theorem n8282_0_0j0 : SpanFeatureComponent (atomOwner ⟨8282,by decide⟩) 133 (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) (⟨923183,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8282_0_0v (by simp) n8282_0_0t0
private theorem n8282_0_0j1 : SpanFeatureComponent (atomOwner ⟨8282,by decide⟩) 133 (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) (⟨923183,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8282_0_0v (by simp) n8282_0_0t1
private theorem n8282_0_0j2 : SpanFeatureComponent (atomOwner ⟨8282,by decide⟩) 133 (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) (⟨923183,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8282_0_0v (by simp) n8282_0_0t2
private theorem n8282_0_0j3 : SpanFeatureComponent (atomOwner ⟨8282,by decide⟩) 133 (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) (⟨923183,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8282_0_0v (by simp) n8282_0_0t3
private theorem n8282_0_0j5 : SpanFeatureComponent (atomOwner ⟨8282,by decide⟩) 133 (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) (⟨923183,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8282_0_0v (by simp) n8282_0_0t5
private theorem n8282_0_0j6 : SpanFeatureComponent (atomOwner ⟨8282,by decide⟩) 133 (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) (⟨923183,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8282_0_0v (fun _ => activeSpan133) n8282_0_0t6
private theorem n8282_0_0j7 : SpanFeatureComponent (atomOwner ⟨8282,by decide⟩) 133 (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) (⟨923183,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8282_0_0v (by simp) n8282_0_0t7
private theorem n8282_0_0j8 : SpanFeatureComponent (atomOwner ⟨8282,by decide⟩) 133 (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) (⟨923183,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8282_0_0v (by simp) n8282_0_0t8
private theorem n8282_0_0j9 : SpanFeatureComponent (atomOwner ⟨8282,by decide⟩) 133 (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) (⟨923183,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8282_0_0v (by simp) n8282_0_0t9
private theorem n8282_0_0j4 : SpanFeatureComponent (atomOwner ⟨8282,by decide⟩) 133 (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) (⟨923183,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8282_valid endpointValue8283_valid endpointPass8282_4
private theorem n8282_0_0j10 : SpanFeatureComponent (atomOwner ⟨8282,by decide⟩) 133 (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) (⟨923183,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8282_valid endpointValue8283_valid endpointPass8282_10
theorem atomReplay8282 : Numerics.SpanFeatureBounds (atomOwner ⟨8282,by decide⟩) (atomSpan ⟨8282,by decide⟩) (atomLeft ⟨8282,by decide⟩) (atomRight ⟨8282,by decide⟩) := by
  have hs : atomSpan ⟨8282,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8282,by decide⟩ = (⟨30250421153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8282,by decide⟩ = (⟨923183,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8282_0_0j0
  · exact n8282_0_0j1
  · exact n8282_0_0j2
  · exact n8282_0_0j3
  · exact n8282_0_0j4
  · exact n8282_0_0j5
  · exact n8282_0_0j6
  · exact n8282_0_0j7
  · exact n8282_0_0j8
  · exact n8282_0_0j9
  · exact n8282_0_0j10
private theorem n8283_0_0j0 : SpanFeatureComponent (atomOwner ⟨8283,by decide⟩) 133 (⟨923183,1382400,by decide,by decide⟩ : ℚ) (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8283_0_0v (by simp) n8283_0_0t0
private theorem n8283_0_0j1 : SpanFeatureComponent (atomOwner ⟨8283,by decide⟩) 133 (⟨923183,1382400,by decide,by decide⟩ : ℚ) (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8283_0_0v (by simp) n8283_0_0t1
private theorem n8283_0_0j2 : SpanFeatureComponent (atomOwner ⟨8283,by decide⟩) 133 (⟨923183,1382400,by decide,by decide⟩ : ℚ) (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8283_0_0v (by simp) n8283_0_0t2
private theorem n8283_0_0j3 : SpanFeatureComponent (atomOwner ⟨8283,by decide⟩) 133 (⟨923183,1382400,by decide,by decide⟩ : ℚ) (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8283_0_0v (by simp) n8283_0_0t3
private theorem n8283_0_0j5 : SpanFeatureComponent (atomOwner ⟨8283,by decide⟩) 133 (⟨923183,1382400,by decide,by decide⟩ : ℚ) (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8283_0_0v (by simp) n8283_0_0t5
private theorem n8283_0_0j6 : SpanFeatureComponent (atomOwner ⟨8283,by decide⟩) 133 (⟨923183,1382400,by decide,by decide⟩ : ℚ) (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8283_0_0v (fun _ => activeSpan133) n8283_0_0t6
private theorem n8283_0_0j7 : SpanFeatureComponent (atomOwner ⟨8283,by decide⟩) 133 (⟨923183,1382400,by decide,by decide⟩ : ℚ) (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8283_0_0v (by simp) n8283_0_0t7
private theorem n8283_0_0j8 : SpanFeatureComponent (atomOwner ⟨8283,by decide⟩) 133 (⟨923183,1382400,by decide,by decide⟩ : ℚ) (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8283_0_0v (by simp) n8283_0_0t8
private theorem n8283_0_0j9 : SpanFeatureComponent (atomOwner ⟨8283,by decide⟩) 133 (⟨923183,1382400,by decide,by decide⟩ : ℚ) (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8283_0_0v (by simp) n8283_0_0t9
private theorem n8283_0_0j4 : SpanFeatureComponent (atomOwner ⟨8283,by decide⟩) 133 (⟨923183,1382400,by decide,by decide⟩ : ℚ) (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8283_valid endpointValue8284_valid endpointPass8283_4
private theorem n8283_0_0j10 : SpanFeatureComponent (atomOwner ⟨8283,by decide⟩) 133 (⟨923183,1382400,by decide,by decide⟩ : ℚ) (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8283_valid endpointValue8284_valid endpointPass8283_10
theorem atomReplay8283 : Numerics.SpanFeatureBounds (atomOwner ⟨8283,by decide⟩) (atomSpan ⟨8283,by decide⟩) (atomLeft ⟨8283,by decide⟩) (atomRight ⟨8283,by decide⟩) := by
  have hs : atomSpan ⟨8283,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8283,by decide⟩ = (⟨923183,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8283,by decide⟩ = (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8283_0_0j0
  · exact n8283_0_0j1
  · exact n8283_0_0j2
  · exact n8283_0_0j3
  · exact n8283_0_0j4
  · exact n8283_0_0j5
  · exact n8283_0_0j6
  · exact n8283_0_0j7
  · exact n8283_0_0j8
  · exact n8283_0_0j9
  · exact n8283_0_0j10
private theorem n8284_0_0j0 : SpanFeatureComponent (atomOwner ⟨8284,by decide⟩) 133 (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8284_0_0v (by simp) n8284_0_0t0
private theorem n8284_0_0j1 : SpanFeatureComponent (atomOwner ⟨8284,by decide⟩) 133 (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8284_0_0v (by simp) n8284_0_0t1
private theorem n8284_0_0j2 : SpanFeatureComponent (atomOwner ⟨8284,by decide⟩) 133 (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8284_0_0v (by simp) n8284_0_0t2
private theorem n8284_0_0j3 : SpanFeatureComponent (atomOwner ⟨8284,by decide⟩) 133 (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8284_0_0v (by simp) n8284_0_0t3
private theorem n8284_0_0j5 : SpanFeatureComponent (atomOwner ⟨8284,by decide⟩) 133 (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8284_0_0v (by simp) n8284_0_0t5
private theorem n8284_0_0j6 : SpanFeatureComponent (atomOwner ⟨8284,by decide⟩) 133 (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8284_0_0v (fun _ => activeSpan133) n8284_0_0t6
private theorem n8284_0_0j7 : SpanFeatureComponent (atomOwner ⟨8284,by decide⟩) 133 (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8284_0_0v (by simp) n8284_0_0t7
private theorem n8284_0_0j8 : SpanFeatureComponent (atomOwner ⟨8284,by decide⟩) 133 (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8284_0_0v (by simp) n8284_0_0t8
private theorem n8284_0_0j9 : SpanFeatureComponent (atomOwner ⟨8284,by decide⟩) 133 (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8284_0_0v (by simp) n8284_0_0t9
private theorem n8284_0_0j4 : SpanFeatureComponent (atomOwner ⟨8284,by decide⟩) 133 (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8284_valid endpointValue8285_valid endpointPass8284_4
private theorem n8284_0_0j10 : SpanFeatureComponent (atomOwner ⟨8284,by decide⟩) 133 (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8284_valid endpointValue8285_valid endpointPass8284_10
theorem atomReplay8284 : Numerics.SpanFeatureBounds (atomOwner ⟨8284,by decide⟩) (atomSpan ⟨8284,by decide⟩) (atomLeft ⟨8284,by decide⟩) (atomRight ⟨8284,by decide⟩) := by
  have hs : atomSpan ⟨8284,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8284,by decide⟩ = (⟨1120418509,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8284,by decide⟩ = (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8284_0_0j0
  · exact n8284_0_0j1
  · exact n8284_0_0j2
  · exact n8284_0_0j3
  · exact n8284_0_0j4
  · exact n8284_0_0j5
  · exact n8284_0_0j6
  · exact n8284_0_0j7
  · exact n8284_0_0j8
  · exact n8284_0_0j9
  · exact n8284_0_0j10
private theorem n8285_0_0j0 : SpanFeatureComponent (atomOwner ⟨8285,by decide⟩) 133 (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8285_0_0v (by simp) n8285_0_0t0
private theorem n8285_0_0j1 : SpanFeatureComponent (atomOwner ⟨8285,by decide⟩) 133 (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8285_0_0v (by simp) n8285_0_0t1
private theorem n8285_0_0j2 : SpanFeatureComponent (atomOwner ⟨8285,by decide⟩) 133 (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8285_0_0v (by simp) n8285_0_0t2
private theorem n8285_0_0j3 : SpanFeatureComponent (atomOwner ⟨8285,by decide⟩) 133 (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8285_0_0v (by simp) n8285_0_0t3
private theorem n8285_0_0j5 : SpanFeatureComponent (atomOwner ⟨8285,by decide⟩) 133 (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8285_0_0v (by simp) n8285_0_0t5
private theorem n8285_0_0j6 : SpanFeatureComponent (atomOwner ⟨8285,by decide⟩) 133 (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8285_0_0v (fun _ => activeSpan133) n8285_0_0t6
private theorem n8285_0_0j7 : SpanFeatureComponent (atomOwner ⟨8285,by decide⟩) 133 (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8285_0_0v (by simp) n8285_0_0t7
private theorem n8285_0_0j8 : SpanFeatureComponent (atomOwner ⟨8285,by decide⟩) 133 (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8285_0_0v (by simp) n8285_0_0t8
private theorem n8285_0_0j9 : SpanFeatureComponent (atomOwner ⟨8285,by decide⟩) 133 (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8285_0_0v (by simp) n8285_0_0t9
private theorem n8285_0_0j4 : SpanFeatureComponent (atomOwner ⟨8285,by decide⟩) 133 (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8285_valid endpointValue8286_valid endpointPass8285_4
private theorem n8285_0_0j10 : SpanFeatureComponent (atomOwner ⟨8285,by decide⟩) 133 (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8285_valid endpointValue8286_valid endpointPass8285_10
theorem atomReplay8285 : Numerics.SpanFeatureBounds (atomOwner ⟨8285,by decide⟩) (atomSpan ⟨8285,by decide⟩) (atomLeft ⟨8285,by decide⟩) (atomRight ⟨8285,by decide⟩) := by
  have hs : atomSpan ⟨8285,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8285,by decide⟩ = (⟨3781467343,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8285,by decide⟩ = (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8285_0_0j0
  · exact n8285_0_0j1
  · exact n8285_0_0j2
  · exact n8285_0_0j3
  · exact n8285_0_0j4
  · exact n8285_0_0j5
  · exact n8285_0_0j6
  · exact n8285_0_0j7
  · exact n8285_0_0j8
  · exact n8285_0_0j9
  · exact n8285_0_0j10
private theorem n8286_0_0j0 : SpanFeatureComponent (atomOwner ⟨8286,by decide⟩) 133 (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) (⟨17507301,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8286_0_0v (by simp) n8286_0_0t0
private theorem n8286_0_0j1 : SpanFeatureComponent (atomOwner ⟨8286,by decide⟩) 133 (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) (⟨17507301,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8286_0_0v (by simp) n8286_0_0t1
private theorem n8286_0_0j2 : SpanFeatureComponent (atomOwner ⟨8286,by decide⟩) 133 (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) (⟨17507301,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8286_0_0v (by simp) n8286_0_0t2
private theorem n8286_0_0j3 : SpanFeatureComponent (atomOwner ⟨8286,by decide⟩) 133 (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) (⟨17507301,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8286_0_0v (by simp) n8286_0_0t3
private theorem n8286_0_0j5 : SpanFeatureComponent (atomOwner ⟨8286,by decide⟩) 133 (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) (⟨17507301,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8286_0_0v (by simp) n8286_0_0t5
private theorem n8286_0_0j6 : SpanFeatureComponent (atomOwner ⟨8286,by decide⟩) 133 (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) (⟨17507301,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8286_0_0v (fun _ => activeSpan133) n8286_0_0t6
private theorem n8286_0_0j7 : SpanFeatureComponent (atomOwner ⟨8286,by decide⟩) 133 (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) (⟨17507301,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8286_0_0v (by simp) n8286_0_0t7
private theorem n8286_0_0j8 : SpanFeatureComponent (atomOwner ⟨8286,by decide⟩) 133 (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) (⟨17507301,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8286_0_0v (by simp) n8286_0_0t8
private theorem n8286_0_0j9 : SpanFeatureComponent (atomOwner ⟨8286,by decide⟩) 133 (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) (⟨17507301,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8286_0_0v (by simp) n8286_0_0t9
private theorem n8286_0_0j4 : SpanFeatureComponent (atomOwner ⟨8286,by decide⟩) 133 (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) (⟨17507301,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8286_valid endpointValue8287_valid endpointPass8286_4
private theorem n8286_0_0j10 : SpanFeatureComponent (atomOwner ⟨8286,by decide⟩) 133 (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) (⟨17507301,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8286_valid endpointValue8287_valid endpointPass8286_10
theorem atomReplay8286 : Numerics.SpanFeatureBounds (atomOwner ⟨8286,by decide⟩) (atomSpan ⟨8286,by decide⟩) (atomLeft ⟨8286,by decide⟩) (atomRight ⟨8286,by decide⟩) := by
  have hs : atomSpan ⟨8286,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8286,by decide⟩ = (⟨30252177541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8286,by decide⟩ = (⟨17507301,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8286_0_0j0
  · exact n8286_0_0j1
  · exact n8286_0_0j2
  · exact n8286_0_0j3
  · exact n8286_0_0j4
  · exact n8286_0_0j5
  · exact n8286_0_0j6
  · exact n8286_0_0j7
  · exact n8286_0_0j8
  · exact n8286_0_0j9
  · exact n8286_0_0j10
private theorem n8287_0_0j0 : SpanFeatureComponent (atomOwner ⟨8287,by decide⟩) 133 (⟨17507301,26214400,by decide,by decide⟩ : ℚ) (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8287_0_0v (by simp) n8287_0_0t0
private theorem n8287_0_0j1 : SpanFeatureComponent (atomOwner ⟨8287,by decide⟩) 133 (⟨17507301,26214400,by decide,by decide⟩ : ℚ) (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8287_0_0v (by simp) n8287_0_0t1
private theorem n8287_0_0j2 : SpanFeatureComponent (atomOwner ⟨8287,by decide⟩) 133 (⟨17507301,26214400,by decide,by decide⟩ : ℚ) (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8287_0_0v (by simp) n8287_0_0t2
private theorem n8287_0_0j3 : SpanFeatureComponent (atomOwner ⟨8287,by decide⟩) 133 (⟨17507301,26214400,by decide,by decide⟩ : ℚ) (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8287_0_0v (by simp) n8287_0_0t3
private theorem n8287_0_0j5 : SpanFeatureComponent (atomOwner ⟨8287,by decide⟩) 133 (⟨17507301,26214400,by decide,by decide⟩ : ℚ) (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8287_0_0v (by simp) n8287_0_0t5
private theorem n8287_0_0j6 : SpanFeatureComponent (atomOwner ⟨8287,by decide⟩) 133 (⟨17507301,26214400,by decide,by decide⟩ : ℚ) (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8287_0_0v (fun _ => activeSpan133) n8287_0_0t6
private theorem n8287_0_0j7 : SpanFeatureComponent (atomOwner ⟨8287,by decide⟩) 133 (⟨17507301,26214400,by decide,by decide⟩ : ℚ) (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8287_0_0v (by simp) n8287_0_0t7
private theorem n8287_0_0j8 : SpanFeatureComponent (atomOwner ⟨8287,by decide⟩) 133 (⟨17507301,26214400,by decide,by decide⟩ : ℚ) (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8287_0_0v (by simp) n8287_0_0t8
private theorem n8287_0_0j9 : SpanFeatureComponent (atomOwner ⟨8287,by decide⟩) 133 (⟨17507301,26214400,by decide,by decide⟩ : ℚ) (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8287_0_0v (by simp) n8287_0_0t9
private theorem n8287_0_0j4 : SpanFeatureComponent (atomOwner ⟨8287,by decide⟩) 133 (⟨17507301,26214400,by decide,by decide⟩ : ℚ) (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8287_valid endpointValue8288_valid endpointPass8287_4
private theorem n8287_0_0j10 : SpanFeatureComponent (atomOwner ⟨8287,by decide⟩) 133 (⟨17507301,26214400,by decide,by decide⟩ : ℚ) (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8287_valid endpointValue8288_valid endpointPass8287_10
theorem atomReplay8287 : Numerics.SpanFeatureBounds (atomOwner ⟨8287,by decide⟩) (atomSpan ⟨8287,by decide⟩) (atomLeft ⟨8287,by decide⟩) (atomRight ⟨8287,by decide⟩) := by
  have hs : atomSpan ⟨8287,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8287,by decide⟩ = (⟨17507301,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8287,by decide⟩ = (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8287_0_0j0
  · exact n8287_0_0j1
  · exact n8287_0_0j2
  · exact n8287_0_0j3
  · exact n8287_0_0j4
  · exact n8287_0_0j5
  · exact n8287_0_0j6
  · exact n8287_0_0j7
  · exact n8287_0_0j8
  · exact n8287_0_0j9
  · exact n8287_0_0j10

theorem replayPart258 : CoversIndices AtomReplayed 8256 8288 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8256 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8256
  · intro h
    exact atomReplay8257
  · intro h
    exact atomReplay8258
  · intro h
    exact atomReplay8259
  · intro h
    exact atomReplay8260
  · intro h
    exact atomReplay8261
  · intro h
    exact atomReplay8262
  · intro h
    exact atomReplay8263
  · intro h
    exact atomReplay8264
  · intro h
    exact atomReplay8265
  · intro h
    exact atomReplay8266
  · intro h
    exact atomReplay8267
  · intro h
    exact atomReplay8268
  · intro h
    exact atomReplay8269
  · intro h
    exact atomReplay8270
  · intro h
    exact atomReplay8271
  · intro h
    exact atomReplay8272
  · intro h
    exact atomReplay8273
  · intro h
    exact atomReplay8274
  · intro h
    exact atomReplay8275
  · intro h
    exact atomReplay8276
  · intro h
    exact atomReplay8277
  · intro h
    exact atomReplay8278
  · intro h
    exact atomReplay8279
  · intro h
    exact atomReplay8280
  · intro h
    exact atomReplay8281
  · intro h
    exact atomReplay8282
  · intro h
    exact atomReplay8283
  · intro h
    exact atomReplay8284
  · intro h
    exact atomReplay8285
  · intro h
    exact atomReplay8286
  · intro h
    exact atomReplay8287
end Frankl.CertificateFeature
