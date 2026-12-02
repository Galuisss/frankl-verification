import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part215
import Frankl.CertificateFeatureReplay.Part213
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6880_0_0j0 : SpanFeatureComponent (atomOwner ⟨6880,by decide⟩) 131 (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6880_0_0v (by simp) n6880_0_0t0
private theorem n6880_0_0j1 : SpanFeatureComponent (atomOwner ⟨6880,by decide⟩) 131 (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6880_0_0v (by simp) n6880_0_0t1
private theorem n6880_0_0j2 : SpanFeatureComponent (atomOwner ⟨6880,by decide⟩) 131 (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6880_0_0v (by simp) n6880_0_0t2
private theorem n6880_0_0j3 : SpanFeatureComponent (atomOwner ⟨6880,by decide⟩) 131 (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6880_0_0v (by simp) n6880_0_0t3
private theorem n6880_0_0j5 : SpanFeatureComponent (atomOwner ⟨6880,by decide⟩) 131 (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6880_0_0v (by simp) n6880_0_0t5
private theorem n6880_0_0j6 : SpanFeatureComponent (atomOwner ⟨6880,by decide⟩) 131 (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6880_0_0v (fun _ => activeSpan131) n6880_0_0t6
private theorem n6880_0_0j7 : SpanFeatureComponent (atomOwner ⟨6880,by decide⟩) 131 (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6880_0_0v (by simp) n6880_0_0t7
private theorem n6880_0_0j8 : SpanFeatureComponent (atomOwner ⟨6880,by decide⟩) 131 (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6880_0_0v (by simp) n6880_0_0t8
private theorem n6880_0_0j9 : SpanFeatureComponent (atomOwner ⟨6880,by decide⟩) 131 (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6880_0_0v (by simp) n6880_0_0t9
private theorem n6880_0_0j4 : SpanFeatureComponent (atomOwner ⟨6880,by decide⟩) 131 (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6880_valid endpointValue6881_valid endpointPass6880_4
private theorem n6880_0_0j10 : SpanFeatureComponent (atomOwner ⟨6880,by decide⟩) 131 (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6880_valid endpointValue6881_valid endpointPass6880_10
theorem atomReplay6880 : Numerics.SpanFeatureBounds (atomOwner ⟨6880,by decide⟩) (atomSpan ⟨6880,by decide⟩) (atomLeft ⟨6880,by decide⟩) (atomRight ⟨6880,by decide⟩) := by
  have hs : atomSpan ⟨6880,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6880,by decide⟩ = (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6880,by decide⟩ = (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6880_0_0j0
  · exact n6880_0_0j1
  · exact n6880_0_0j2
  · exact n6880_0_0j3
  · exact n6880_0_0j4
  · exact n6880_0_0j5
  · exact n6880_0_0j6
  · exact n6880_0_0j7
  · exact n6880_0_0j8
  · exact n6880_0_0j9
  · exact n6880_0_0j10
private theorem n6881_0_0j0 : SpanFeatureComponent (atomOwner ⟨6881,by decide⟩) 131 (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6881_0_0v (by simp) n6881_0_0t0
private theorem n6881_0_0j1 : SpanFeatureComponent (atomOwner ⟨6881,by decide⟩) 131 (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6881_0_0v (by simp) n6881_0_0t1
private theorem n6881_0_0j2 : SpanFeatureComponent (atomOwner ⟨6881,by decide⟩) 131 (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6881_0_0v (by simp) n6881_0_0t2
private theorem n6881_0_0j3 : SpanFeatureComponent (atomOwner ⟨6881,by decide⟩) 131 (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6881_0_0v (by simp) n6881_0_0t3
private theorem n6881_0_0j5 : SpanFeatureComponent (atomOwner ⟨6881,by decide⟩) 131 (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6881_0_0v (by simp) n6881_0_0t5
private theorem n6881_0_0j6 : SpanFeatureComponent (atomOwner ⟨6881,by decide⟩) 131 (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6881_0_0v (fun _ => activeSpan131) n6881_0_0t6
private theorem n6881_0_0j7 : SpanFeatureComponent (atomOwner ⟨6881,by decide⟩) 131 (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6881_0_0v (by simp) n6881_0_0t7
private theorem n6881_0_0j8 : SpanFeatureComponent (atomOwner ⟨6881,by decide⟩) 131 (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6881_0_0v (by simp) n6881_0_0t8
private theorem n6881_0_0j9 : SpanFeatureComponent (atomOwner ⟨6881,by decide⟩) 131 (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6881_0_0v (by simp) n6881_0_0t9
private theorem n6881_0_0j4 : SpanFeatureComponent (atomOwner ⟨6881,by decide⟩) 131 (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6881_valid endpointValue6882_valid endpointPass6881_4
private theorem n6881_0_0j10 : SpanFeatureComponent (atomOwner ⟨6881,by decide⟩) 131 (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6881_valid endpointValue6882_valid endpointPass6881_10
theorem atomReplay6881 : Numerics.SpanFeatureBounds (atomOwner ⟨6881,by decide⟩) (atomSpan ⟨6881,by decide⟩) (atomLeft ⟨6881,by decide⟩) (atomRight ⟨6881,by decide⟩) := by
  have hs : atomSpan ⟨6881,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6881,by decide⟩ = (⟨3712829597,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6881,by decide⟩ = (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6881_0_0j0
  · exact n6881_0_0j1
  · exact n6881_0_0j2
  · exact n6881_0_0j3
  · exact n6881_0_0j4
  · exact n6881_0_0j5
  · exact n6881_0_0j6
  · exact n6881_0_0j7
  · exact n6881_0_0j8
  · exact n6881_0_0j9
  · exact n6881_0_0j10
private theorem n6882_0_0j0 : SpanFeatureComponent (atomOwner ⟨6882,by decide⟩) 131 (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) (⟨58014217,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6882_0_0v (by simp) n6882_0_0t0
private theorem n6882_0_0j1 : SpanFeatureComponent (atomOwner ⟨6882,by decide⟩) 131 (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) (⟨58014217,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6882_0_0v (by simp) n6882_0_0t1
private theorem n6882_0_0j2 : SpanFeatureComponent (atomOwner ⟨6882,by decide⟩) 131 (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) (⟨58014217,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6882_0_0v (by simp) n6882_0_0t2
private theorem n6882_0_0j3 : SpanFeatureComponent (atomOwner ⟨6882,by decide⟩) 131 (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) (⟨58014217,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6882_0_0v (by simp) n6882_0_0t3
private theorem n6882_0_0j5 : SpanFeatureComponent (atomOwner ⟨6882,by decide⟩) 131 (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) (⟨58014217,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6882_0_0v (by simp) n6882_0_0t5
private theorem n6882_0_0j6 : SpanFeatureComponent (atomOwner ⟨6882,by decide⟩) 131 (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) (⟨58014217,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6882_0_0v (fun _ => activeSpan131) n6882_0_0t6
private theorem n6882_0_0j7 : SpanFeatureComponent (atomOwner ⟨6882,by decide⟩) 131 (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) (⟨58014217,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6882_0_0v (by simp) n6882_0_0t7
private theorem n6882_0_0j8 : SpanFeatureComponent (atomOwner ⟨6882,by decide⟩) 131 (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) (⟨58014217,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6882_0_0v (by simp) n6882_0_0t8
private theorem n6882_0_0j9 : SpanFeatureComponent (atomOwner ⟨6882,by decide⟩) 131 (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) (⟨58014217,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6882_0_0v (by simp) n6882_0_0t9
private theorem n6882_0_0j4 : SpanFeatureComponent (atomOwner ⟨6882,by decide⟩) 131 (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) (⟨58014217,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6882_valid endpointValue6883_valid endpointPass6882_4
private theorem n6882_0_0j10 : SpanFeatureComponent (atomOwner ⟨6882,by decide⟩) 131 (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) (⟨58014217,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6882_valid endpointValue6883_valid endpointPass6882_10
theorem atomReplay6882 : Numerics.SpanFeatureBounds (atomOwner ⟨6882,by decide⟩) (atomSpan ⟨6882,by decide⟩) (atomLeft ⟨6882,by decide⟩) (atomRight ⟨6882,by decide⟩) := by
  have hs : atomSpan ⟨6882,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6882,by decide⟩ = (⟨1100109531,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6882,by decide⟩ = (⟨58014217,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6882_0_0j0
  · exact n6882_0_0j1
  · exact n6882_0_0j2
  · exact n6882_0_0j3
  · exact n6882_0_0j4
  · exact n6882_0_0j5
  · exact n6882_0_0j6
  · exact n6882_0_0j7
  · exact n6882_0_0j8
  · exact n6882_0_0j9
  · exact n6882_0_0j10
private theorem n6883_0_0j0 : SpanFeatureComponent (atomOwner ⟨6883,by decide⟩) 131 (⟨58014217,88473600,by decide,by decide⟩ : ℚ) (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6883_0_0v (by simp) n6883_0_0t0
private theorem n6883_0_0j1 : SpanFeatureComponent (atomOwner ⟨6883,by decide⟩) 131 (⟨58014217,88473600,by decide,by decide⟩ : ℚ) (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6883_0_0v (by simp) n6883_0_0t1
private theorem n6883_0_0j2 : SpanFeatureComponent (atomOwner ⟨6883,by decide⟩) 131 (⟨58014217,88473600,by decide,by decide⟩ : ℚ) (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6883_0_0v (by simp) n6883_0_0t2
private theorem n6883_0_0j3 : SpanFeatureComponent (atomOwner ⟨6883,by decide⟩) 131 (⟨58014217,88473600,by decide,by decide⟩ : ℚ) (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6883_0_0v (by simp) n6883_0_0t3
private theorem n6883_0_0j5 : SpanFeatureComponent (atomOwner ⟨6883,by decide⟩) 131 (⟨58014217,88473600,by decide,by decide⟩ : ℚ) (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6883_0_0v (by simp) n6883_0_0t5
private theorem n6883_0_0j6 : SpanFeatureComponent (atomOwner ⟨6883,by decide⟩) 131 (⟨58014217,88473600,by decide,by decide⟩ : ℚ) (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6883_0_0v (fun _ => activeSpan131) n6883_0_0t6
private theorem n6883_0_0j7 : SpanFeatureComponent (atomOwner ⟨6883,by decide⟩) 131 (⟨58014217,88473600,by decide,by decide⟩ : ℚ) (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6883_0_0v (by simp) n6883_0_0t7
private theorem n6883_0_0j8 : SpanFeatureComponent (atomOwner ⟨6883,by decide⟩) 131 (⟨58014217,88473600,by decide,by decide⟩ : ℚ) (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6883_0_0v (by simp) n6883_0_0t8
private theorem n6883_0_0j9 : SpanFeatureComponent (atomOwner ⟨6883,by decide⟩) 131 (⟨58014217,88473600,by decide,by decide⟩ : ℚ) (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6883_0_0v (by simp) n6883_0_0t9
private theorem n6883_0_0j4 : SpanFeatureComponent (atomOwner ⟨6883,by decide⟩) 131 (⟨58014217,88473600,by decide,by decide⟩ : ℚ) (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6883_valid endpointValue6884_valid endpointPass6883_4
private theorem n6883_0_0j10 : SpanFeatureComponent (atomOwner ⟨6883,by decide⟩) 131 (⟨58014217,88473600,by decide,by decide⟩ : ℚ) (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6883_valid endpointValue6884_valid endpointPass6883_10
theorem atomReplay6883 : Numerics.SpanFeatureBounds (atomOwner ⟨6883,by decide⟩) (atomSpan ⟨6883,by decide⟩) (atomLeft ⟨6883,by decide⟩) (atomRight ⟨6883,by decide⟩) := by
  have hs : atomSpan ⟨6883,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6883,by decide⟩ = (⟨58014217,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6883,by decide⟩ = (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6883_0_0j0
  · exact n6883_0_0j1
  · exact n6883_0_0j2
  · exact n6883_0_0j3
  · exact n6883_0_0j4
  · exact n6883_0_0j5
  · exact n6883_0_0j6
  · exact n6883_0_0j7
  · exact n6883_0_0j8
  · exact n6883_0_0j9
  · exact n6883_0_0j10
private theorem n6884_0_0j0 : SpanFeatureComponent (atomOwner ⟨6884,by decide⟩) 131 (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) (⟨137518177,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6884_0_0v (by simp) n6884_0_0t0
private theorem n6884_0_0j1 : SpanFeatureComponent (atomOwner ⟨6884,by decide⟩) 131 (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) (⟨137518177,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6884_0_0v (by simp) n6884_0_0t1
private theorem n6884_0_0j2 : SpanFeatureComponent (atomOwner ⟨6884,by decide⟩) 131 (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) (⟨137518177,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6884_0_0v (by simp) n6884_0_0t2
private theorem n6884_0_0j3 : SpanFeatureComponent (atomOwner ⟨6884,by decide⟩) 131 (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) (⟨137518177,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6884_0_0v (by simp) n6884_0_0t3
private theorem n6884_0_0j5 : SpanFeatureComponent (atomOwner ⟨6884,by decide⟩) 131 (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) (⟨137518177,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6884_0_0v (by simp) n6884_0_0t5
private theorem n6884_0_0j6 : SpanFeatureComponent (atomOwner ⟨6884,by decide⟩) 131 (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) (⟨137518177,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6884_0_0v (fun _ => activeSpan131) n6884_0_0t6
private theorem n6884_0_0j7 : SpanFeatureComponent (atomOwner ⟨6884,by decide⟩) 131 (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) (⟨137518177,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6884_0_0v (by simp) n6884_0_0t7
private theorem n6884_0_0j8 : SpanFeatureComponent (atomOwner ⟨6884,by decide⟩) 131 (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) (⟨137518177,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6884_0_0v (by simp) n6884_0_0t8
private theorem n6884_0_0j9 : SpanFeatureComponent (atomOwner ⟨6884,by decide⟩) 131 (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) (⟨137518177,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6884_0_0v (by simp) n6884_0_0t9
private theorem n6884_0_0j4 : SpanFeatureComponent (atomOwner ⟨6884,by decide⟩) 131 (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) (⟨137518177,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6884_valid endpointValue6885_valid endpointPass6884_4
private theorem n6884_0_0j10 : SpanFeatureComponent (atomOwner ⟨6884,by decide⟩) 131 (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) (⟨137518177,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6884_valid endpointValue6885_valid endpointPass6884_10
theorem atomReplay6884 : Numerics.SpanFeatureBounds (atomOwner ⟨6884,by decide⟩) (atomSpan ⟨6884,by decide⟩) (atomLeft ⟨6884,by decide⟩) (atomRight ⟨6884,by decide⟩) := by
  have hs : atomSpan ⟨6884,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6884,by decide⟩ = (⟨29703602071,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6884,by decide⟩ = (⟨137518177,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6884_0_0j0
  · exact n6884_0_0j1
  · exact n6884_0_0j2
  · exact n6884_0_0j3
  · exact n6884_0_0j4
  · exact n6884_0_0j5
  · exact n6884_0_0j6
  · exact n6884_0_0j7
  · exact n6884_0_0j8
  · exact n6884_0_0j9
  · exact n6884_0_0j10
private theorem n6885_0_0j0 : SpanFeatureComponent (atomOwner ⟨6885,by decide⟩) 131 (⟨137518177,209715200,by decide,by decide⟩ : ℚ) (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6885_0_0v (by simp) n6885_0_0t0
private theorem n6885_0_0j1 : SpanFeatureComponent (atomOwner ⟨6885,by decide⟩) 131 (⟨137518177,209715200,by decide,by decide⟩ : ℚ) (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6885_0_0v (by simp) n6885_0_0t1
private theorem n6885_0_0j2 : SpanFeatureComponent (atomOwner ⟨6885,by decide⟩) 131 (⟨137518177,209715200,by decide,by decide⟩ : ℚ) (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6885_0_0v (by simp) n6885_0_0t2
private theorem n6885_0_0j3 : SpanFeatureComponent (atomOwner ⟨6885,by decide⟩) 131 (⟨137518177,209715200,by decide,by decide⟩ : ℚ) (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6885_0_0v (by simp) n6885_0_0t3
private theorem n6885_0_0j5 : SpanFeatureComponent (atomOwner ⟨6885,by decide⟩) 131 (⟨137518177,209715200,by decide,by decide⟩ : ℚ) (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6885_0_0v (by simp) n6885_0_0t5
private theorem n6885_0_0j6 : SpanFeatureComponent (atomOwner ⟨6885,by decide⟩) 131 (⟨137518177,209715200,by decide,by decide⟩ : ℚ) (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6885_0_0v (fun _ => activeSpan131) n6885_0_0t6
private theorem n6885_0_0j7 : SpanFeatureComponent (atomOwner ⟨6885,by decide⟩) 131 (⟨137518177,209715200,by decide,by decide⟩ : ℚ) (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6885_0_0v (by simp) n6885_0_0t7
private theorem n6885_0_0j8 : SpanFeatureComponent (atomOwner ⟨6885,by decide⟩) 131 (⟨137518177,209715200,by decide,by decide⟩ : ℚ) (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6885_0_0v (by simp) n6885_0_0t8
private theorem n6885_0_0j9 : SpanFeatureComponent (atomOwner ⟨6885,by decide⟩) 131 (⟨137518177,209715200,by decide,by decide⟩ : ℚ) (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6885_0_0v (by simp) n6885_0_0t9
private theorem n6885_0_0j4 : SpanFeatureComponent (atomOwner ⟨6885,by decide⟩) 131 (⟨137518177,209715200,by decide,by decide⟩ : ℚ) (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6885_valid endpointValue6886_valid endpointPass6885_4
private theorem n6885_0_0j10 : SpanFeatureComponent (atomOwner ⟨6885,by decide⟩) 131 (⟨137518177,209715200,by decide,by decide⟩ : ℚ) (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6885_valid endpointValue6886_valid endpointPass6885_10
theorem atomReplay6885 : Numerics.SpanFeatureBounds (atomOwner ⟨6885,by decide⟩) (atomSpan ⟨6885,by decide⟩) (atomLeft ⟨6885,by decide⟩) (atomRight ⟨6885,by decide⟩) := by
  have hs : atomSpan ⟨6885,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6885,by decide⟩ = (⟨137518177,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6885,by decide⟩ = (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6885_0_0j0
  · exact n6885_0_0j1
  · exact n6885_0_0j2
  · exact n6885_0_0j3
  · exact n6885_0_0j4
  · exact n6885_0_0j5
  · exact n6885_0_0j6
  · exact n6885_0_0j7
  · exact n6885_0_0j8
  · exact n6885_0_0j9
  · exact n6885_0_0j10
private theorem n6886_0_0j0 : SpanFeatureComponent (atomOwner ⟨6886,by decide⟩) 131 (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) (⟨464134033,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6886_0_0v (by simp) n6886_0_0t0
private theorem n6886_0_0j1 : SpanFeatureComponent (atomOwner ⟨6886,by decide⟩) 131 (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) (⟨464134033,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6886_0_0v (by simp) n6886_0_0t1
private theorem n6886_0_0j2 : SpanFeatureComponent (atomOwner ⟨6886,by decide⟩) 131 (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) (⟨464134033,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6886_0_0v (by simp) n6886_0_0t2
private theorem n6886_0_0j3 : SpanFeatureComponent (atomOwner ⟨6886,by decide⟩) 131 (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) (⟨464134033,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6886_0_0v (by simp) n6886_0_0t3
private theorem n6886_0_0j5 : SpanFeatureComponent (atomOwner ⟨6886,by decide⟩) 131 (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) (⟨464134033,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6886_0_0v (by simp) n6886_0_0t5
private theorem n6886_0_0j6 : SpanFeatureComponent (atomOwner ⟨6886,by decide⟩) 131 (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) (⟨464134033,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6886_0_0v (fun _ => activeSpan131) n6886_0_0t6
private theorem n6886_0_0j7 : SpanFeatureComponent (atomOwner ⟨6886,by decide⟩) 131 (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) (⟨464134033,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6886_0_0v (by simp) n6886_0_0t7
private theorem n6886_0_0j8 : SpanFeatureComponent (atomOwner ⟨6886,by decide⟩) 131 (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) (⟨464134033,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6886_0_0v (by simp) n6886_0_0t8
private theorem n6886_0_0j9 : SpanFeatureComponent (atomOwner ⟨6886,by decide⟩) 131 (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) (⟨464134033,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6886_0_0v (by simp) n6886_0_0t9
private theorem n6886_0_0j4 : SpanFeatureComponent (atomOwner ⟨6886,by decide⟩) 131 (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) (⟨464134033,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6886_valid endpointValue6887_valid endpointPass6886_4
private theorem n6886_0_0j10 : SpanFeatureComponent (atomOwner ⟨6886,by decide⟩) 131 (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) (⟨464134033,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6886_valid endpointValue6887_valid endpointPass6886_10
theorem atomReplay6886 : Numerics.SpanFeatureBounds (atomOwner ⟨6886,by decide⟩) (atomSpan ⟨6886,by decide⟩) (atomLeft ⟨6886,by decide⟩) (atomRight ⟨6886,by decide⟩) := by
  have hs : atomSpan ⟨6886,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6886,by decide⟩ = (⟨29704251581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6886,by decide⟩ = (⟨464134033,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6886_0_0j0
  · exact n6886_0_0j1
  · exact n6886_0_0j2
  · exact n6886_0_0j3
  · exact n6886_0_0j4
  · exact n6886_0_0j5
  · exact n6886_0_0j6
  · exact n6886_0_0j7
  · exact n6886_0_0j8
  · exact n6886_0_0j9
  · exact n6886_0_0j10
private theorem n6887_0_0j0 : SpanFeatureComponent (atomOwner ⟨6887,by decide⟩) 131 (⟨464134033,707788800,by decide,by decide⟩ : ℚ) (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6887_0_0v (by simp) n6887_0_0t0
private theorem n6887_0_0j1 : SpanFeatureComponent (atomOwner ⟨6887,by decide⟩) 131 (⟨464134033,707788800,by decide,by decide⟩ : ℚ) (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6887_0_0v (by simp) n6887_0_0t1
private theorem n6887_0_0j2 : SpanFeatureComponent (atomOwner ⟨6887,by decide⟩) 131 (⟨464134033,707788800,by decide,by decide⟩ : ℚ) (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6887_0_0v (by simp) n6887_0_0t2
private theorem n6887_0_0j3 : SpanFeatureComponent (atomOwner ⟨6887,by decide⟩) 131 (⟨464134033,707788800,by decide,by decide⟩ : ℚ) (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6887_0_0v (by simp) n6887_0_0t3
private theorem n6887_0_0j5 : SpanFeatureComponent (atomOwner ⟨6887,by decide⟩) 131 (⟨464134033,707788800,by decide,by decide⟩ : ℚ) (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6887_0_0v (by simp) n6887_0_0t5
private theorem n6887_0_0j6 : SpanFeatureComponent (atomOwner ⟨6887,by decide⟩) 131 (⟨464134033,707788800,by decide,by decide⟩ : ℚ) (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6887_0_0v (fun _ => activeSpan131) n6887_0_0t6
private theorem n6887_0_0j7 : SpanFeatureComponent (atomOwner ⟨6887,by decide⟩) 131 (⟨464134033,707788800,by decide,by decide⟩ : ℚ) (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6887_0_0v (by simp) n6887_0_0t7
private theorem n6887_0_0j8 : SpanFeatureComponent (atomOwner ⟨6887,by decide⟩) 131 (⟨464134033,707788800,by decide,by decide⟩ : ℚ) (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6887_0_0v (by simp) n6887_0_0t8
private theorem n6887_0_0j9 : SpanFeatureComponent (atomOwner ⟨6887,by decide⟩) 131 (⟨464134033,707788800,by decide,by decide⟩ : ℚ) (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6887_0_0v (by simp) n6887_0_0t9
private theorem n6887_0_0j4 : SpanFeatureComponent (atomOwner ⟨6887,by decide⟩) 131 (⟨464134033,707788800,by decide,by decide⟩ : ℚ) (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6887_valid endpointValue6888_valid endpointPass6887_4
private theorem n6887_0_0j10 : SpanFeatureComponent (atomOwner ⟨6887,by decide⟩) 131 (⟨464134033,707788800,by decide,by decide⟩ : ℚ) (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6887_valid endpointValue6888_valid endpointPass6887_10
theorem atomReplay6887 : Numerics.SpanFeatureBounds (atomOwner ⟨6887,by decide⟩) (atomSpan ⟨6887,by decide⟩) (atomLeft ⟨6887,by decide⟩) (atomRight ⟨6887,by decide⟩) := by
  have hs : atomSpan ⟨6887,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6887,by decide⟩ = (⟨464134033,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6887,by decide⟩ = (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6887_0_0j0
  · exact n6887_0_0j1
  · exact n6887_0_0j2
  · exact n6887_0_0j3
  · exact n6887_0_0j4
  · exact n6887_0_0j5
  · exact n6887_0_0j6
  · exact n6887_0_0j7
  · exact n6887_0_0j8
  · exact n6887_0_0j9
  · exact n6887_0_0j10
private theorem n6888_0_0j0 : SpanFeatureComponent (atomOwner ⟨6888,by decide⟩) 131 (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6888_0_0v (by simp) n6888_0_0t0
private theorem n6888_0_0j1 : SpanFeatureComponent (atomOwner ⟨6888,by decide⟩) 131 (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6888_0_0v (by simp) n6888_0_0t1
private theorem n6888_0_0j2 : SpanFeatureComponent (atomOwner ⟨6888,by decide⟩) 131 (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6888_0_0v (by simp) n6888_0_0t2
private theorem n6888_0_0j3 : SpanFeatureComponent (atomOwner ⟨6888,by decide⟩) 131 (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6888_0_0v (by simp) n6888_0_0t3
private theorem n6888_0_0j5 : SpanFeatureComponent (atomOwner ⟨6888,by decide⟩) 131 (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6888_0_0v (by simp) n6888_0_0t5
private theorem n6888_0_0j6 : SpanFeatureComponent (atomOwner ⟨6888,by decide⟩) 131 (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6888_0_0v (fun _ => activeSpan131) n6888_0_0t6
private theorem n6888_0_0j7 : SpanFeatureComponent (atomOwner ⟨6888,by decide⟩) 131 (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6888_0_0v (by simp) n6888_0_0t7
private theorem n6888_0_0j8 : SpanFeatureComponent (atomOwner ⟨6888,by decide⟩) 131 (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6888_0_0v (by simp) n6888_0_0t8
private theorem n6888_0_0j9 : SpanFeatureComponent (atomOwner ⟨6888,by decide⟩) 131 (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6888_0_0v (by simp) n6888_0_0t9
private theorem n6888_0_0j4 : SpanFeatureComponent (atomOwner ⟨6888,by decide⟩) 131 (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6888_valid endpointValue6889_valid endpointPass6888_4
private theorem n6888_0_0j10 : SpanFeatureComponent (atomOwner ⟨6888,by decide⟩) 131 (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6888_valid endpointValue6889_valid endpointPass6888_10
theorem atomReplay6888 : Numerics.SpanFeatureBounds (atomOwner ⟨6888,by decide⟩) (atomSpan ⟨6888,by decide⟩) (atomLeft ⟨6888,by decide⟩) (atomRight ⟨6888,by decide⟩) := by
  have hs : atomSpan ⟨6888,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6888,by decide⟩ = (⟨1100181697,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6888,by decide⟩ = (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6888_0_0j0
  · exact n6888_0_0j1
  · exact n6888_0_0j2
  · exact n6888_0_0j3
  · exact n6888_0_0j4
  · exact n6888_0_0j5
  · exact n6888_0_0j6
  · exact n6888_0_0j7
  · exact n6888_0_0j8
  · exact n6888_0_0j9
  · exact n6888_0_0j10
private theorem n6889_0_0j0 : SpanFeatureComponent (atomOwner ⟨6889,by decide⟩) 131 (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6889_0_0v (by simp) n6889_0_0t0
private theorem n6889_0_0j1 : SpanFeatureComponent (atomOwner ⟨6889,by decide⟩) 131 (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6889_0_0v (by simp) n6889_0_0t1
private theorem n6889_0_0j2 : SpanFeatureComponent (atomOwner ⟨6889,by decide⟩) 131 (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6889_0_0v (by simp) n6889_0_0t2
private theorem n6889_0_0j3 : SpanFeatureComponent (atomOwner ⟨6889,by decide⟩) 131 (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6889_0_0v (by simp) n6889_0_0t3
private theorem n6889_0_0j5 : SpanFeatureComponent (atomOwner ⟨6889,by decide⟩) 131 (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6889_0_0v (by simp) n6889_0_0t5
private theorem n6889_0_0j6 : SpanFeatureComponent (atomOwner ⟨6889,by decide⟩) 131 (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6889_0_0v (fun _ => activeSpan131) n6889_0_0t6
private theorem n6889_0_0j7 : SpanFeatureComponent (atomOwner ⟨6889,by decide⟩) 131 (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6889_0_0v (by simp) n6889_0_0t7
private theorem n6889_0_0j8 : SpanFeatureComponent (atomOwner ⟨6889,by decide⟩) 131 (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6889_0_0v (by simp) n6889_0_0t8
private theorem n6889_0_0j9 : SpanFeatureComponent (atomOwner ⟨6889,by decide⟩) 131 (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6889_0_0v (by simp) n6889_0_0t9
private theorem n6889_0_0j4 : SpanFeatureComponent (atomOwner ⟨6889,by decide⟩) 131 (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6889_valid endpointValue6890_valid endpointPass6889_4
private theorem n6889_0_0j10 : SpanFeatureComponent (atomOwner ⟨6889,by decide⟩) 131 (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6889_valid endpointValue6890_valid endpointPass6889_10
theorem atomReplay6889 : Numerics.SpanFeatureBounds (atomOwner ⟨6889,by decide⟩) (atomSpan ⟨6889,by decide⟩) (atomLeft ⟨6889,by decide⟩) (atomRight ⟨6889,by decide⟩) := by
  have hs : atomSpan ⟨6889,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6889,by decide⟩ = (⟨3713154337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6889,by decide⟩ = (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6889_0_0j0
  · exact n6889_0_0j1
  · exact n6889_0_0j2
  · exact n6889_0_0j3
  · exact n6889_0_0j4
  · exact n6889_0_0j5
  · exact n6889_0_0j6
  · exact n6889_0_0j7
  · exact n6889_0_0j8
  · exact n6889_0_0j9
  · exact n6889_0_0j10
private theorem n6890_0_0j0 : SpanFeatureComponent (atomOwner ⟨6890,by decide⟩) 131 (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) (⟨4197,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6890_0_0v (by simp) n6890_0_0t0
private theorem n6890_0_0j1 : SpanFeatureComponent (atomOwner ⟨6890,by decide⟩) 131 (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) (⟨4197,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6890_0_0v (by simp) n6890_0_0t1
private theorem n6890_0_0j2 : SpanFeatureComponent (atomOwner ⟨6890,by decide⟩) 131 (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) (⟨4197,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6890_0_0v (by simp) n6890_0_0t2
private theorem n6890_0_0j3 : SpanFeatureComponent (atomOwner ⟨6890,by decide⟩) 131 (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) (⟨4197,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6890_0_0v (by simp) n6890_0_0t3
private theorem n6890_0_0j5 : SpanFeatureComponent (atomOwner ⟨6890,by decide⟩) 131 (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) (⟨4197,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6890_0_0v (by simp) n6890_0_0t5
private theorem n6890_0_0j6 : SpanFeatureComponent (atomOwner ⟨6890,by decide⟩) 131 (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) (⟨4197,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6890_0_0v (fun _ => activeSpan131) n6890_0_0t6
private theorem n6890_0_0j7 : SpanFeatureComponent (atomOwner ⟨6890,by decide⟩) 131 (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) (⟨4197,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6890_0_0v (by simp) n6890_0_0t7
private theorem n6890_0_0j8 : SpanFeatureComponent (atomOwner ⟨6890,by decide⟩) 131 (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) (⟨4197,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6890_0_0v (by simp) n6890_0_0t8
private theorem n6890_0_0j9 : SpanFeatureComponent (atomOwner ⟨6890,by decide⟩) 131 (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) (⟨4197,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6890_0_0v (by simp) n6890_0_0t9
private theorem n6890_0_0j4 : SpanFeatureComponent (atomOwner ⟨6890,by decide⟩) 131 (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) (⟨4197,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6890_valid endpointValue6891_valid endpointPass6890_4
private theorem n6890_0_0j10 : SpanFeatureComponent (atomOwner ⟨6890,by decide⟩) 131 (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) (⟨4197,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6890_valid endpointValue6891_valid endpointPass6890_10
theorem atomReplay6890 : Numerics.SpanFeatureBounds (atomOwner ⟨6890,by decide⟩) (atomSpan ⟨6890,by decide⟩) (atomLeft ⟨6890,by decide⟩) (atomRight ⟨6890,by decide⟩) := by
  have hs : atomSpan ⟨6890,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6890,by decide⟩ = (⟨29705564737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6890,by decide⟩ = (⟨4197,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6890_0_0j0
  · exact n6890_0_0j1
  · exact n6890_0_0j2
  · exact n6890_0_0j3
  · exact n6890_0_0j4
  · exact n6890_0_0j5
  · exact n6890_0_0j6
  · exact n6890_0_0j7
  · exact n6890_0_0j8
  · exact n6890_0_0j9
  · exact n6890_0_0j10
private theorem n6891_0_0j0 : SpanFeatureComponent (atomOwner ⟨6891,by decide⟩) 131 (⟨4197,6400,by decide,by decide⟩ : ℚ) (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6891_0_0v (by simp) n6891_0_0t0
private theorem n6891_0_0j1 : SpanFeatureComponent (atomOwner ⟨6891,by decide⟩) 131 (⟨4197,6400,by decide,by decide⟩ : ℚ) (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6891_0_0v (by simp) n6891_0_0t1
private theorem n6891_0_0j2 : SpanFeatureComponent (atomOwner ⟨6891,by decide⟩) 131 (⟨4197,6400,by decide,by decide⟩ : ℚ) (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6891_0_0v (by simp) n6891_0_0t2
private theorem n6891_0_0j3 : SpanFeatureComponent (atomOwner ⟨6891,by decide⟩) 131 (⟨4197,6400,by decide,by decide⟩ : ℚ) (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6891_0_0v (by simp) n6891_0_0t3
private theorem n6891_0_0j5 : SpanFeatureComponent (atomOwner ⟨6891,by decide⟩) 131 (⟨4197,6400,by decide,by decide⟩ : ℚ) (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6891_0_0v (by simp) n6891_0_0t5
private theorem n6891_0_0j6 : SpanFeatureComponent (atomOwner ⟨6891,by decide⟩) 131 (⟨4197,6400,by decide,by decide⟩ : ℚ) (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6891_0_0v (fun _ => activeSpan131) n6891_0_0t6
private theorem n6891_0_0j7 : SpanFeatureComponent (atomOwner ⟨6891,by decide⟩) 131 (⟨4197,6400,by decide,by decide⟩ : ℚ) (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6891_0_0v (by simp) n6891_0_0t7
private theorem n6891_0_0j8 : SpanFeatureComponent (atomOwner ⟨6891,by decide⟩) 131 (⟨4197,6400,by decide,by decide⟩ : ℚ) (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6891_0_0v (by simp) n6891_0_0t8
private theorem n6891_0_0j9 : SpanFeatureComponent (atomOwner ⟨6891,by decide⟩) 131 (⟨4197,6400,by decide,by decide⟩ : ℚ) (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6891_0_0v (by simp) n6891_0_0t9
private theorem n6891_0_0j4 : SpanFeatureComponent (atomOwner ⟨6891,by decide⟩) 131 (⟨4197,6400,by decide,by decide⟩ : ℚ) (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6891_valid endpointValue6892_valid endpointPass6891_4
private theorem n6891_0_0j10 : SpanFeatureComponent (atomOwner ⟨6891,by decide⟩) 131 (⟨4197,6400,by decide,by decide⟩ : ℚ) (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6891_valid endpointValue6892_valid endpointPass6891_10
theorem atomReplay6891 : Numerics.SpanFeatureBounds (atomOwner ⟨6891,by decide⟩) (atomSpan ⟨6891,by decide⟩) (atomLeft ⟨6891,by decide⟩) (atomRight ⟨6891,by decide⟩) := by
  have hs : atomSpan ⟨6891,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6891,by decide⟩ = (⟨4197,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6891,by decide⟩ = (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6891_0_0j0
  · exact n6891_0_0j1
  · exact n6891_0_0j2
  · exact n6891_0_0j3
  · exact n6891_0_0j4
  · exact n6891_0_0j5
  · exact n6891_0_0j6
  · exact n6891_0_0j7
  · exact n6891_0_0j8
  · exact n6891_0_0j9
  · exact n6891_0_0j10
private theorem n6892_0_0j0 : SpanFeatureComponent (atomOwner ⟨6892,by decide⟩) 131 (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6892_0_0v (by simp) n6892_0_0t0
private theorem n6892_0_0j1 : SpanFeatureComponent (atomOwner ⟨6892,by decide⟩) 131 (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6892_0_0v (by simp) n6892_0_0t1
private theorem n6892_0_0j2 : SpanFeatureComponent (atomOwner ⟨6892,by decide⟩) 131 (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6892_0_0v (by simp) n6892_0_0t2
private theorem n6892_0_0j3 : SpanFeatureComponent (atomOwner ⟨6892,by decide⟩) 131 (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6892_0_0v (by simp) n6892_0_0t3
private theorem n6892_0_0j5 : SpanFeatureComponent (atomOwner ⟨6892,by decide⟩) 131 (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6892_0_0v (by simp) n6892_0_0t5
private theorem n6892_0_0j6 : SpanFeatureComponent (atomOwner ⟨6892,by decide⟩) 131 (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6892_0_0v (fun _ => activeSpan131) n6892_0_0t6
private theorem n6892_0_0j7 : SpanFeatureComponent (atomOwner ⟨6892,by decide⟩) 131 (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6892_0_0v (by simp) n6892_0_0t7
private theorem n6892_0_0j8 : SpanFeatureComponent (atomOwner ⟨6892,by decide⟩) 131 (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6892_0_0v (by simp) n6892_0_0t8
private theorem n6892_0_0j9 : SpanFeatureComponent (atomOwner ⟨6892,by decide⟩) 131 (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6892_0_0v (by simp) n6892_0_0t9
private theorem n6892_0_0j4 : SpanFeatureComponent (atomOwner ⟨6892,by decide⟩) 131 (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6892_valid endpointValue6893_valid endpointPass6892_4
private theorem n6892_0_0j10 : SpanFeatureComponent (atomOwner ⟨6892,by decide⟩) 131 (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6892_valid endpointValue6893_valid endpointPass6892_10
theorem atomReplay6892 : Numerics.SpanFeatureBounds (atomOwner ⟨6892,by decide⟩) (atomSpan ⟨6892,by decide⟩) (atomLeft ⟨6892,by decide⟩) (atomRight ⟨6892,by decide⟩) := by
  have hs : atomSpan ⟨6892,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6892,by decide⟩ = (⟨29706228287,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6892,by decide⟩ = (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6892_0_0j0
  · exact n6892_0_0j1
  · exact n6892_0_0j2
  · exact n6892_0_0j3
  · exact n6892_0_0j4
  · exact n6892_0_0j5
  · exact n6892_0_0j6
  · exact n6892_0_0j7
  · exact n6892_0_0j8
  · exact n6892_0_0j9
  · exact n6892_0_0j10
private theorem n6893_0_0j0 : SpanFeatureComponent (atomOwner ⟨6893,by decide⟩) 131 (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6893_0_0v (by simp) n6893_0_0t0
private theorem n6893_0_0j1 : SpanFeatureComponent (atomOwner ⟨6893,by decide⟩) 131 (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6893_0_0v (by simp) n6893_0_0t1
private theorem n6893_0_0j2 : SpanFeatureComponent (atomOwner ⟨6893,by decide⟩) 131 (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6893_0_0v (by simp) n6893_0_0t2
private theorem n6893_0_0j3 : SpanFeatureComponent (atomOwner ⟨6893,by decide⟩) 131 (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6893_0_0v (by simp) n6893_0_0t3
private theorem n6893_0_0j5 : SpanFeatureComponent (atomOwner ⟨6893,by decide⟩) 131 (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6893_0_0v (by simp) n6893_0_0t5
private theorem n6893_0_0j6 : SpanFeatureComponent (atomOwner ⟨6893,by decide⟩) 131 (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6893_0_0v (fun _ => activeSpan131) n6893_0_0t6
private theorem n6893_0_0j7 : SpanFeatureComponent (atomOwner ⟨6893,by decide⟩) 131 (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6893_0_0v (by simp) n6893_0_0t7
private theorem n6893_0_0j8 : SpanFeatureComponent (atomOwner ⟨6893,by decide⟩) 131 (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6893_0_0v (by simp) n6893_0_0t8
private theorem n6893_0_0j9 : SpanFeatureComponent (atomOwner ⟨6893,by decide⟩) 131 (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6893_0_0v (by simp) n6893_0_0t9
private theorem n6893_0_0j4 : SpanFeatureComponent (atomOwner ⟨6893,by decide⟩) 131 (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6893_valid endpointValue6894_valid endpointPass6893_4
private theorem n6893_0_0j10 : SpanFeatureComponent (atomOwner ⟨6893,by decide⟩) 131 (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6893_valid endpointValue6894_valid endpointPass6893_10
theorem atomReplay6893 : Numerics.SpanFeatureBounds (atomOwner ⟨6893,by decide⟩) (atomSpan ⟨6893,by decide⟩) (atomLeft ⟨6893,by decide⟩) (atomRight ⟨6893,by decide⟩) := by
  have hs : atomSpan ⟨6893,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6893,by decide⟩ = (⟨3713320223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6893,by decide⟩ = (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6893_0_0j0
  · exact n6893_0_0j1
  · exact n6893_0_0j2
  · exact n6893_0_0j3
  · exact n6893_0_0j4
  · exact n6893_0_0j5
  · exact n6893_0_0j6
  · exact n6893_0_0j7
  · exact n6893_0_0j8
  · exact n6893_0_0j9
  · exact n6893_0_0j10
private theorem n6894_0_0j0 : SpanFeatureComponent (atomOwner ⟨6894,by decide⟩) 131 (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) (⟨464175503,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6894_0_0v (by simp) n6894_0_0t0
private theorem n6894_0_0j1 : SpanFeatureComponent (atomOwner ⟨6894,by decide⟩) 131 (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) (⟨464175503,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6894_0_0v (by simp) n6894_0_0t1
private theorem n6894_0_0j2 : SpanFeatureComponent (atomOwner ⟨6894,by decide⟩) 131 (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) (⟨464175503,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6894_0_0v (by simp) n6894_0_0t2
private theorem n6894_0_0j3 : SpanFeatureComponent (atomOwner ⟨6894,by decide⟩) 131 (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) (⟨464175503,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6894_0_0v (by simp) n6894_0_0t3
private theorem n6894_0_0j5 : SpanFeatureComponent (atomOwner ⟨6894,by decide⟩) 131 (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) (⟨464175503,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6894_0_0v (by simp) n6894_0_0t5
private theorem n6894_0_0j6 : SpanFeatureComponent (atomOwner ⟨6894,by decide⟩) 131 (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) (⟨464175503,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6894_0_0v (fun _ => activeSpan131) n6894_0_0t6
private theorem n6894_0_0j7 : SpanFeatureComponent (atomOwner ⟨6894,by decide⟩) 131 (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) (⟨464175503,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6894_0_0v (by simp) n6894_0_0t7
private theorem n6894_0_0j8 : SpanFeatureComponent (atomOwner ⟨6894,by decide⟩) 131 (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) (⟨464175503,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6894_0_0v (by simp) n6894_0_0t8
private theorem n6894_0_0j9 : SpanFeatureComponent (atomOwner ⟨6894,by decide⟩) 131 (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) (⟨464175503,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6894_0_0v (by simp) n6894_0_0t9
private theorem n6894_0_0j4 : SpanFeatureComponent (atomOwner ⟨6894,by decide⟩) 131 (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) (⟨464175503,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6894_valid endpointValue6895_valid endpointPass6894_4
private theorem n6894_0_0j10 : SpanFeatureComponent (atomOwner ⟨6894,by decide⟩) 131 (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) (⟨464175503,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6894_valid endpointValue6895_valid endpointPass6894_10
theorem atomReplay6894 : Numerics.SpanFeatureBounds (atomOwner ⟨6894,by decide⟩) (atomSpan ⟨6894,by decide⟩) (atomLeft ⟨6894,by decide⟩) (atomRight ⟨6894,by decide⟩) := by
  have hs : atomSpan ⟨6894,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6894,by decide⟩ = (⟨1100255423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6894,by decide⟩ = (⟨464175503,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6894_0_0j0
  · exact n6894_0_0j1
  · exact n6894_0_0j2
  · exact n6894_0_0j3
  · exact n6894_0_0j4
  · exact n6894_0_0j5
  · exact n6894_0_0j6
  · exact n6894_0_0j7
  · exact n6894_0_0j8
  · exact n6894_0_0j9
  · exact n6894_0_0j10
private theorem n6895_0_0j0 : SpanFeatureComponent (atomOwner ⟨6895,by decide⟩) 131 (⟨464175503,707788800,by decide,by decide⟩ : ℚ) (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6895_0_0v (by simp) n6895_0_0t0
private theorem n6895_0_0j1 : SpanFeatureComponent (atomOwner ⟨6895,by decide⟩) 131 (⟨464175503,707788800,by decide,by decide⟩ : ℚ) (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6895_0_0v (by simp) n6895_0_0t1
private theorem n6895_0_0j2 : SpanFeatureComponent (atomOwner ⟨6895,by decide⟩) 131 (⟨464175503,707788800,by decide,by decide⟩ : ℚ) (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6895_0_0v (by simp) n6895_0_0t2
private theorem n6895_0_0j3 : SpanFeatureComponent (atomOwner ⟨6895,by decide⟩) 131 (⟨464175503,707788800,by decide,by decide⟩ : ℚ) (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6895_0_0v (by simp) n6895_0_0t3
private theorem n6895_0_0j5 : SpanFeatureComponent (atomOwner ⟨6895,by decide⟩) 131 (⟨464175503,707788800,by decide,by decide⟩ : ℚ) (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6895_0_0v (by simp) n6895_0_0t5
private theorem n6895_0_0j6 : SpanFeatureComponent (atomOwner ⟨6895,by decide⟩) 131 (⟨464175503,707788800,by decide,by decide⟩ : ℚ) (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6895_0_0v (fun _ => activeSpan131) n6895_0_0t6
private theorem n6895_0_0j7 : SpanFeatureComponent (atomOwner ⟨6895,by decide⟩) 131 (⟨464175503,707788800,by decide,by decide⟩ : ℚ) (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6895_0_0v (by simp) n6895_0_0t7
private theorem n6895_0_0j8 : SpanFeatureComponent (atomOwner ⟨6895,by decide⟩) 131 (⟨464175503,707788800,by decide,by decide⟩ : ℚ) (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6895_0_0v (by simp) n6895_0_0t8
private theorem n6895_0_0j9 : SpanFeatureComponent (atomOwner ⟨6895,by decide⟩) 131 (⟨464175503,707788800,by decide,by decide⟩ : ℚ) (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6895_0_0v (by simp) n6895_0_0t9
private theorem n6895_0_0j4 : SpanFeatureComponent (atomOwner ⟨6895,by decide⟩) 131 (⟨464175503,707788800,by decide,by decide⟩ : ℚ) (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6895_valid endpointValue6896_valid endpointPass6895_4
private theorem n6895_0_0j10 : SpanFeatureComponent (atomOwner ⟨6895,by decide⟩) 131 (⟨464175503,707788800,by decide,by decide⟩ : ℚ) (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6895_valid endpointValue6896_valid endpointPass6895_10
theorem atomReplay6895 : Numerics.SpanFeatureBounds (atomOwner ⟨6895,by decide⟩) (atomSpan ⟨6895,by decide⟩) (atomLeft ⟨6895,by decide⟩) (atomRight ⟨6895,by decide⟩) := by
  have hs : atomSpan ⟨6895,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6895,by decide⟩ = (⟨464175503,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6895,by decide⟩ = (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6895_0_0j0
  · exact n6895_0_0j1
  · exact n6895_0_0j2
  · exact n6895_0_0j3
  · exact n6895_0_0j4
  · exact n6895_0_0j5
  · exact n6895_0_0j6
  · exact n6895_0_0j7
  · exact n6895_0_0j8
  · exact n6895_0_0j9
  · exact n6895_0_0j10
private theorem n6896_0_0j0 : SpanFeatureComponent (atomOwner ⟨6896,by decide⟩) 131 (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) (⟨137536607,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6896_0_0v (by simp) n6896_0_0t0
private theorem n6896_0_0j1 : SpanFeatureComponent (atomOwner ⟨6896,by decide⟩) 131 (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) (⟨137536607,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6896_0_0v (by simp) n6896_0_0t1
private theorem n6896_0_0j2 : SpanFeatureComponent (atomOwner ⟨6896,by decide⟩) 131 (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) (⟨137536607,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6896_0_0v (by simp) n6896_0_0t2
private theorem n6896_0_0j3 : SpanFeatureComponent (atomOwner ⟨6896,by decide⟩) 131 (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) (⟨137536607,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6896_0_0v (by simp) n6896_0_0t3
private theorem n6896_0_0j5 : SpanFeatureComponent (atomOwner ⟨6896,by decide⟩) 131 (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) (⟨137536607,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6896_0_0v (by simp) n6896_0_0t5
private theorem n6896_0_0j6 : SpanFeatureComponent (atomOwner ⟨6896,by decide⟩) 131 (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) (⟨137536607,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6896_0_0v (fun _ => activeSpan131) n6896_0_0t6
private theorem n6896_0_0j7 : SpanFeatureComponent (atomOwner ⟨6896,by decide⟩) 131 (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) (⟨137536607,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6896_0_0v (by simp) n6896_0_0t7
private theorem n6896_0_0j8 : SpanFeatureComponent (atomOwner ⟨6896,by decide⟩) 131 (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) (⟨137536607,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6896_0_0v (by simp) n6896_0_0t8
private theorem n6896_0_0j9 : SpanFeatureComponent (atomOwner ⟨6896,by decide⟩) 131 (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) (⟨137536607,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6896_0_0v (by simp) n6896_0_0t9
private theorem n6896_0_0j4 : SpanFeatureComponent (atomOwner ⟨6896,by decide⟩) 131 (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) (⟨137536607,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6896_valid endpointValue6897_valid endpointPass6896_4
private theorem n6896_0_0j10 : SpanFeatureComponent (atomOwner ⟨6896,by decide⟩) 131 (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) (⟨137536607,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6896_valid endpointValue6897_valid endpointPass6896_10
theorem atomReplay6896 : Numerics.SpanFeatureBounds (atomOwner ⟨6896,by decide⟩) (atomSpan ⟨6896,by decide⟩) (atomLeft ⟨6896,by decide⟩) (atomRight ⟨6896,by decide⟩) := by
  have hs : atomSpan ⟨6896,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6896,by decide⟩ = (⟨29707569091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6896,by decide⟩ = (⟨137536607,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6896_0_0j0
  · exact n6896_0_0j1
  · exact n6896_0_0j2
  · exact n6896_0_0j3
  · exact n6896_0_0j4
  · exact n6896_0_0j5
  · exact n6896_0_0j6
  · exact n6896_0_0j7
  · exact n6896_0_0j8
  · exact n6896_0_0j9
  · exact n6896_0_0j10
private theorem n6897_0_0j0 : SpanFeatureComponent (atomOwner ⟨6897,by decide⟩) 131 (⟨137536607,209715200,by decide,by decide⟩ : ℚ) (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6897_0_0v (by simp) n6897_0_0t0
private theorem n6897_0_0j1 : SpanFeatureComponent (atomOwner ⟨6897,by decide⟩) 131 (⟨137536607,209715200,by decide,by decide⟩ : ℚ) (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6897_0_0v (by simp) n6897_0_0t1
private theorem n6897_0_0j2 : SpanFeatureComponent (atomOwner ⟨6897,by decide⟩) 131 (⟨137536607,209715200,by decide,by decide⟩ : ℚ) (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6897_0_0v (by simp) n6897_0_0t2
private theorem n6897_0_0j3 : SpanFeatureComponent (atomOwner ⟨6897,by decide⟩) 131 (⟨137536607,209715200,by decide,by decide⟩ : ℚ) (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6897_0_0v (by simp) n6897_0_0t3
private theorem n6897_0_0j5 : SpanFeatureComponent (atomOwner ⟨6897,by decide⟩) 131 (⟨137536607,209715200,by decide,by decide⟩ : ℚ) (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6897_0_0v (by simp) n6897_0_0t5
private theorem n6897_0_0j6 : SpanFeatureComponent (atomOwner ⟨6897,by decide⟩) 131 (⟨137536607,209715200,by decide,by decide⟩ : ℚ) (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6897_0_0v (fun _ => activeSpan131) n6897_0_0t6
private theorem n6897_0_0j7 : SpanFeatureComponent (atomOwner ⟨6897,by decide⟩) 131 (⟨137536607,209715200,by decide,by decide⟩ : ℚ) (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6897_0_0v (by simp) n6897_0_0t7
private theorem n6897_0_0j8 : SpanFeatureComponent (atomOwner ⟨6897,by decide⟩) 131 (⟨137536607,209715200,by decide,by decide⟩ : ℚ) (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6897_0_0v (by simp) n6897_0_0t8
private theorem n6897_0_0j9 : SpanFeatureComponent (atomOwner ⟨6897,by decide⟩) 131 (⟨137536607,209715200,by decide,by decide⟩ : ℚ) (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6897_0_0v (by simp) n6897_0_0t9
private theorem n6897_0_0j4 : SpanFeatureComponent (atomOwner ⟨6897,by decide⟩) 131 (⟨137536607,209715200,by decide,by decide⟩ : ℚ) (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6897_valid endpointValue6898_valid endpointPass6897_4
private theorem n6897_0_0j10 : SpanFeatureComponent (atomOwner ⟨6897,by decide⟩) 131 (⟨137536607,209715200,by decide,by decide⟩ : ℚ) (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6897_valid endpointValue6898_valid endpointPass6897_10
theorem atomReplay6897 : Numerics.SpanFeatureBounds (atomOwner ⟨6897,by decide⟩) (atomSpan ⟨6897,by decide⟩) (atomLeft ⟨6897,by decide⟩) (atomRight ⟨6897,by decide⟩) := by
  have hs : atomSpan ⟨6897,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6897,by decide⟩ = (⟨137536607,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6897,by decide⟩ = (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6897_0_0j0
  · exact n6897_0_0j1
  · exact n6897_0_0j2
  · exact n6897_0_0j3
  · exact n6897_0_0j4
  · exact n6897_0_0j5
  · exact n6897_0_0j6
  · exact n6897_0_0j7
  · exact n6897_0_0j8
  · exact n6897_0_0j9
  · exact n6897_0_0j10
private theorem n6898_0_0j0 : SpanFeatureComponent (atomOwner ⟨6898,by decide⟩) 131 (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) (⟨58024583,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6898_0_0v (by simp) n6898_0_0t0
private theorem n6898_0_0j1 : SpanFeatureComponent (atomOwner ⟨6898,by decide⟩) 131 (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) (⟨58024583,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6898_0_0v (by simp) n6898_0_0t1
private theorem n6898_0_0j2 : SpanFeatureComponent (atomOwner ⟨6898,by decide⟩) 131 (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) (⟨58024583,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6898_0_0v (by simp) n6898_0_0t2
private theorem n6898_0_0j3 : SpanFeatureComponent (atomOwner ⟨6898,by decide⟩) 131 (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) (⟨58024583,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6898_0_0v (by simp) n6898_0_0t3
private theorem n6898_0_0j5 : SpanFeatureComponent (atomOwner ⟨6898,by decide⟩) 131 (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) (⟨58024583,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6898_0_0v (by simp) n6898_0_0t5
private theorem n6898_0_0j6 : SpanFeatureComponent (atomOwner ⟨6898,by decide⟩) 131 (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) (⟨58024583,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6898_0_0v (fun _ => activeSpan131) n6898_0_0t6
private theorem n6898_0_0j7 : SpanFeatureComponent (atomOwner ⟨6898,by decide⟩) 131 (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) (⟨58024583,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6898_0_0v (by simp) n6898_0_0t7
private theorem n6898_0_0j8 : SpanFeatureComponent (atomOwner ⟨6898,by decide⟩) 131 (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) (⟨58024583,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6898_0_0v (by simp) n6898_0_0t8
private theorem n6898_0_0j9 : SpanFeatureComponent (atomOwner ⟨6898,by decide⟩) 131 (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) (⟨58024583,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6898_0_0v (by simp) n6898_0_0t9
private theorem n6898_0_0j4 : SpanFeatureComponent (atomOwner ⟨6898,by decide⟩) 131 (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) (⟨58024583,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6898_valid endpointValue6899_valid endpointPass6898_4
private theorem n6898_0_0j10 : SpanFeatureComponent (atomOwner ⟨6898,by decide⟩) 131 (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) (⟨58024583,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6898_valid endpointValue6899_valid endpointPass6898_10
theorem atomReplay6898 : Numerics.SpanFeatureBounds (atomOwner ⟨6898,by decide⟩) (atomSpan ⟨6898,by decide⟩) (atomLeft ⟨6898,by decide⟩) (atomRight ⟨6898,by decide⟩) := by
  have hs : atomSpan ⟨6898,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6898,by decide⟩ = (⟨29708246249,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6898,by decide⟩ = (⟨58024583,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6898_0_0j0
  · exact n6898_0_0j1
  · exact n6898_0_0j2
  · exact n6898_0_0j3
  · exact n6898_0_0j4
  · exact n6898_0_0j5
  · exact n6898_0_0j6
  · exact n6898_0_0j7
  · exact n6898_0_0j8
  · exact n6898_0_0j9
  · exact n6898_0_0j10
private theorem n6899_0_0j0 : SpanFeatureComponent (atomOwner ⟨6899,by decide⟩) 131 (⟨58024583,88473600,by decide,by decide⟩ : ℚ) (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6899_0_0v (by simp) n6899_0_0t0
private theorem n6899_0_0j1 : SpanFeatureComponent (atomOwner ⟨6899,by decide⟩) 131 (⟨58024583,88473600,by decide,by decide⟩ : ℚ) (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6899_0_0v (by simp) n6899_0_0t1
private theorem n6899_0_0j2 : SpanFeatureComponent (atomOwner ⟨6899,by decide⟩) 131 (⟨58024583,88473600,by decide,by decide⟩ : ℚ) (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6899_0_0v (by simp) n6899_0_0t2
private theorem n6899_0_0j3 : SpanFeatureComponent (atomOwner ⟨6899,by decide⟩) 131 (⟨58024583,88473600,by decide,by decide⟩ : ℚ) (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6899_0_0v (by simp) n6899_0_0t3
private theorem n6899_0_0j5 : SpanFeatureComponent (atomOwner ⟨6899,by decide⟩) 131 (⟨58024583,88473600,by decide,by decide⟩ : ℚ) (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6899_0_0v (by simp) n6899_0_0t5
private theorem n6899_0_0j6 : SpanFeatureComponent (atomOwner ⟨6899,by decide⟩) 131 (⟨58024583,88473600,by decide,by decide⟩ : ℚ) (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6899_0_0v (fun _ => activeSpan131) n6899_0_0t6
private theorem n6899_0_0j7 : SpanFeatureComponent (atomOwner ⟨6899,by decide⟩) 131 (⟨58024583,88473600,by decide,by decide⟩ : ℚ) (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6899_0_0v (by simp) n6899_0_0t7
private theorem n6899_0_0j8 : SpanFeatureComponent (atomOwner ⟨6899,by decide⟩) 131 (⟨58024583,88473600,by decide,by decide⟩ : ℚ) (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6899_0_0v (by simp) n6899_0_0t8
private theorem n6899_0_0j9 : SpanFeatureComponent (atomOwner ⟨6899,by decide⟩) 131 (⟨58024583,88473600,by decide,by decide⟩ : ℚ) (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6899_0_0v (by simp) n6899_0_0t9
private theorem n6899_0_0j4 : SpanFeatureComponent (atomOwner ⟨6899,by decide⟩) 131 (⟨58024583,88473600,by decide,by decide⟩ : ℚ) (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6899_valid endpointValue6900_valid endpointPass6899_4
private theorem n6899_0_0j10 : SpanFeatureComponent (atomOwner ⟨6899,by decide⟩) 131 (⟨58024583,88473600,by decide,by decide⟩ : ℚ) (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6899_valid endpointValue6900_valid endpointPass6899_10
theorem atomReplay6899 : Numerics.SpanFeatureBounds (atomOwner ⟨6899,by decide⟩) (atomSpan ⟨6899,by decide⟩) (atomLeft ⟨6899,by decide⟩) (atomRight ⟨6899,by decide⟩) := by
  have hs : atomSpan ⟨6899,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6899,by decide⟩ = (⟨58024583,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6899,by decide⟩ = (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6899_0_0j0
  · exact n6899_0_0j1
  · exact n6899_0_0j2
  · exact n6899_0_0j3
  · exact n6899_0_0j4
  · exact n6899_0_0j5
  · exact n6899_0_0j6
  · exact n6899_0_0j7
  · exact n6899_0_0j8
  · exact n6899_0_0j9
  · exact n6899_0_0j10
private theorem n6900_0_0j0 : SpanFeatureComponent (atomOwner ⟨6900,by decide⟩) 131 (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6900_0_0v (by simp) n6900_0_0t0
private theorem n6900_0_0j1 : SpanFeatureComponent (atomOwner ⟨6900,by decide⟩) 131 (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6900_0_0v (by simp) n6900_0_0t1
private theorem n6900_0_0j2 : SpanFeatureComponent (atomOwner ⟨6900,by decide⟩) 131 (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6900_0_0v (by simp) n6900_0_0t2
private theorem n6900_0_0j3 : SpanFeatureComponent (atomOwner ⟨6900,by decide⟩) 131 (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6900_0_0v (by simp) n6900_0_0t3
private theorem n6900_0_0j5 : SpanFeatureComponent (atomOwner ⟨6900,by decide⟩) 131 (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6900_0_0v (by simp) n6900_0_0t5
private theorem n6900_0_0j6 : SpanFeatureComponent (atomOwner ⟨6900,by decide⟩) 131 (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6900_0_0v (fun _ => activeSpan131) n6900_0_0t6
private theorem n6900_0_0j7 : SpanFeatureComponent (atomOwner ⟨6900,by decide⟩) 131 (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6900_0_0v (by simp) n6900_0_0t7
private theorem n6900_0_0j8 : SpanFeatureComponent (atomOwner ⟨6900,by decide⟩) 131 (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6900_0_0v (by simp) n6900_0_0t8
private theorem n6900_0_0j9 : SpanFeatureComponent (atomOwner ⟨6900,by decide⟩) 131 (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6900_0_0v (by simp) n6900_0_0t9
private theorem n6900_0_0j4 : SpanFeatureComponent (atomOwner ⟨6900,by decide⟩) 131 (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6900_valid endpointValue6901_valid endpointPass6900_4
private theorem n6900_0_0j10 : SpanFeatureComponent (atomOwner ⟨6900,by decide⟩) 131 (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6900_valid endpointValue6901_valid endpointPass6900_10
theorem atomReplay6900 : Numerics.SpanFeatureBounds (atomOwner ⟨6900,by decide⟩) (atomSpan ⟨6900,by decide⟩) (atomLeft ⟨6900,by decide⟩) (atomRight ⟨6900,by decide⟩) := by
  have hs : atomSpan ⟨6900,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6900,by decide⟩ = (⟨1100330661,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6900,by decide⟩ = (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6900_0_0j0
  · exact n6900_0_0j1
  · exact n6900_0_0j2
  · exact n6900_0_0j3
  · exact n6900_0_0j4
  · exact n6900_0_0j5
  · exact n6900_0_0j6
  · exact n6900_0_0j7
  · exact n6900_0_0j8
  · exact n6900_0_0j9
  · exact n6900_0_0j10
private theorem n6901_0_0j0 : SpanFeatureComponent (atomOwner ⟨6901,by decide⟩) 131 (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6901_0_0v (by simp) n6901_0_0t0
private theorem n6901_0_0j1 : SpanFeatureComponent (atomOwner ⟨6901,by decide⟩) 131 (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6901_0_0v (by simp) n6901_0_0t1
private theorem n6901_0_0j2 : SpanFeatureComponent (atomOwner ⟨6901,by decide⟩) 131 (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6901_0_0v (by simp) n6901_0_0t2
private theorem n6901_0_0j3 : SpanFeatureComponent (atomOwner ⟨6901,by decide⟩) 131 (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6901_0_0v (by simp) n6901_0_0t3
private theorem n6901_0_0j5 : SpanFeatureComponent (atomOwner ⟨6901,by decide⟩) 131 (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6901_0_0v (by simp) n6901_0_0t5
private theorem n6901_0_0j6 : SpanFeatureComponent (atomOwner ⟨6901,by decide⟩) 131 (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6901_0_0v (fun _ => activeSpan131) n6901_0_0t6
private theorem n6901_0_0j7 : SpanFeatureComponent (atomOwner ⟨6901,by decide⟩) 131 (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6901_0_0v (by simp) n6901_0_0t7
private theorem n6901_0_0j8 : SpanFeatureComponent (atomOwner ⟨6901,by decide⟩) 131 (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6901_0_0v (by simp) n6901_0_0t8
private theorem n6901_0_0j9 : SpanFeatureComponent (atomOwner ⟨6901,by decide⟩) 131 (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6901_0_0v (by simp) n6901_0_0t9
private theorem n6901_0_0j4 : SpanFeatureComponent (atomOwner ⟨6901,by decide⟩) 131 (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6901_valid endpointValue6902_valid endpointPass6901_4
private theorem n6901_0_0j10 : SpanFeatureComponent (atomOwner ⟨6901,by decide⟩) 131 (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6901_valid endpointValue6902_valid endpointPass6901_10
theorem atomReplay6901 : Numerics.SpanFeatureBounds (atomOwner ⟨6901,by decide⟩) (atomSpan ⟨6901,by decide⟩) (atomLeft ⟨6901,by decide⟩) (atomRight ⟨6901,by decide⟩) := by
  have hs : atomSpan ⟨6901,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6901,by decide⟩ = (⟨3713658787,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6901,by decide⟩ = (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6901_0_0j0
  · exact n6901_0_0j1
  · exact n6901_0_0j2
  · exact n6901_0_0j3
  · exact n6901_0_0j4
  · exact n6901_0_0j5
  · exact n6901_0_0j6
  · exact n6901_0_0j7
  · exact n6901_0_0j8
  · exact n6901_0_0j9
  · exact n6901_0_0j10
private theorem n6902_0_0j0 : SpanFeatureComponent (atomOwner ⟨6902,by decide⟩) 131 (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) (⟨17193263,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6902_0_0v (by simp) n6902_0_0t0
private theorem n6902_0_0j1 : SpanFeatureComponent (atomOwner ⟨6902,by decide⟩) 131 (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) (⟨17193263,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6902_0_0v (by simp) n6902_0_0t1
private theorem n6902_0_0j2 : SpanFeatureComponent (atomOwner ⟨6902,by decide⟩) 131 (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) (⟨17193263,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6902_0_0v (by simp) n6902_0_0t2
private theorem n6902_0_0j3 : SpanFeatureComponent (atomOwner ⟨6902,by decide⟩) 131 (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) (⟨17193263,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6902_0_0v (by simp) n6902_0_0t3
private theorem n6902_0_0j5 : SpanFeatureComponent (atomOwner ⟨6902,by decide⟩) 131 (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) (⟨17193263,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6902_0_0v (by simp) n6902_0_0t5
private theorem n6902_0_0j6 : SpanFeatureComponent (atomOwner ⟨6902,by decide⟩) 131 (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) (⟨17193263,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6902_0_0v (fun _ => activeSpan131) n6902_0_0t6
private theorem n6902_0_0j7 : SpanFeatureComponent (atomOwner ⟨6902,by decide⟩) 131 (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) (⟨17193263,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6902_0_0v (by simp) n6902_0_0t7
private theorem n6902_0_0j8 : SpanFeatureComponent (atomOwner ⟨6902,by decide⟩) 131 (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) (⟨17193263,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6902_0_0v (by simp) n6902_0_0t8
private theorem n6902_0_0j9 : SpanFeatureComponent (atomOwner ⟨6902,by decide⟩) 131 (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) (⟨17193263,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6902_0_0v (by simp) n6902_0_0t9
private theorem n6902_0_0j4 : SpanFeatureComponent (atomOwner ⟨6902,by decide⟩) 131 (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) (⟨17193263,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6902_valid endpointValue6903_valid endpointPass6902_4
private theorem n6902_0_0j10 : SpanFeatureComponent (atomOwner ⟨6902,by decide⟩) 131 (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) (⟨17193263,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6902_valid endpointValue6903_valid endpointPass6902_10
theorem atomReplay6902 : Numerics.SpanFeatureBounds (atomOwner ⟨6902,by decide⟩) (atomSpan ⟨6902,by decide⟩) (atomLeft ⟨6902,by decide⟩) (atomRight ⟨6902,by decide⟩) := by
  have hs : atomSpan ⟨6902,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6902,by decide⟩ = (⟨29709613837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6902,by decide⟩ = (⟨17193263,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6902_0_0j0
  · exact n6902_0_0j1
  · exact n6902_0_0j2
  · exact n6902_0_0j3
  · exact n6902_0_0j4
  · exact n6902_0_0j5
  · exact n6902_0_0j6
  · exact n6902_0_0j7
  · exact n6902_0_0j8
  · exact n6902_0_0j9
  · exact n6902_0_0j10
private theorem n6903_0_0j0 : SpanFeatureComponent (atomOwner ⟨6903,by decide⟩) 131 (⟨17193263,26214400,by decide,by decide⟩ : ℚ) (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6903_0_0v (by simp) n6903_0_0t0
private theorem n6903_0_0j1 : SpanFeatureComponent (atomOwner ⟨6903,by decide⟩) 131 (⟨17193263,26214400,by decide,by decide⟩ : ℚ) (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6903_0_0v (by simp) n6903_0_0t1
private theorem n6903_0_0j2 : SpanFeatureComponent (atomOwner ⟨6903,by decide⟩) 131 (⟨17193263,26214400,by decide,by decide⟩ : ℚ) (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6903_0_0v (by simp) n6903_0_0t2
private theorem n6903_0_0j3 : SpanFeatureComponent (atomOwner ⟨6903,by decide⟩) 131 (⟨17193263,26214400,by decide,by decide⟩ : ℚ) (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6903_0_0v (by simp) n6903_0_0t3
private theorem n6903_0_0j5 : SpanFeatureComponent (atomOwner ⟨6903,by decide⟩) 131 (⟨17193263,26214400,by decide,by decide⟩ : ℚ) (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6903_0_0v (by simp) n6903_0_0t5
private theorem n6903_0_0j6 : SpanFeatureComponent (atomOwner ⟨6903,by decide⟩) 131 (⟨17193263,26214400,by decide,by decide⟩ : ℚ) (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6903_0_0v (fun _ => activeSpan131) n6903_0_0t6
private theorem n6903_0_0j7 : SpanFeatureComponent (atomOwner ⟨6903,by decide⟩) 131 (⟨17193263,26214400,by decide,by decide⟩ : ℚ) (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6903_0_0v (by simp) n6903_0_0t7
private theorem n6903_0_0j8 : SpanFeatureComponent (atomOwner ⟨6903,by decide⟩) 131 (⟨17193263,26214400,by decide,by decide⟩ : ℚ) (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6903_0_0v (by simp) n6903_0_0t8
private theorem n6903_0_0j9 : SpanFeatureComponent (atomOwner ⟨6903,by decide⟩) 131 (⟨17193263,26214400,by decide,by decide⟩ : ℚ) (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6903_0_0v (by simp) n6903_0_0t9
private theorem n6903_0_0j4 : SpanFeatureComponent (atomOwner ⟨6903,by decide⟩) 131 (⟨17193263,26214400,by decide,by decide⟩ : ℚ) (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6903_valid endpointValue6904_valid endpointPass6903_4
private theorem n6903_0_0j10 : SpanFeatureComponent (atomOwner ⟨6903,by decide⟩) 131 (⟨17193263,26214400,by decide,by decide⟩ : ℚ) (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6903_valid endpointValue6904_valid endpointPass6903_10
theorem atomReplay6903 : Numerics.SpanFeatureBounds (atomOwner ⟨6903,by decide⟩) (atomSpan ⟨6903,by decide⟩) (atomLeft ⟨6903,by decide⟩) (atomRight ⟨6903,by decide⟩) := by
  have hs : atomSpan ⟨6903,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6903,by decide⟩ = (⟨17193263,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6903,by decide⟩ = (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6903_0_0j0
  · exact n6903_0_0j1
  · exact n6903_0_0j2
  · exact n6903_0_0j3
  · exact n6903_0_0j4
  · exact n6903_0_0j5
  · exact n6903_0_0j6
  · exact n6903_0_0j7
  · exact n6903_0_0j8
  · exact n6903_0_0j9
  · exact n6903_0_0j10
private theorem n6904_0_0j0 : SpanFeatureComponent (atomOwner ⟨6904,by decide⟩) 131 (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6904_0_0v (by simp) n6904_0_0t0
private theorem n6904_0_0j1 : SpanFeatureComponent (atomOwner ⟨6904,by decide⟩) 131 (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6904_0_0v (by simp) n6904_0_0t1
private theorem n6904_0_0j2 : SpanFeatureComponent (atomOwner ⟨6904,by decide⟩) 131 (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6904_0_0v (by simp) n6904_0_0t2
private theorem n6904_0_0j3 : SpanFeatureComponent (atomOwner ⟨6904,by decide⟩) 131 (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6904_0_0v (by simp) n6904_0_0t3
private theorem n6904_0_0j5 : SpanFeatureComponent (atomOwner ⟨6904,by decide⟩) 131 (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6904_0_0v (by simp) n6904_0_0t5
private theorem n6904_0_0j6 : SpanFeatureComponent (atomOwner ⟨6904,by decide⟩) 131 (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6904_0_0v (fun _ => activeSpan131) n6904_0_0t6
private theorem n6904_0_0j7 : SpanFeatureComponent (atomOwner ⟨6904,by decide⟩) 131 (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6904_0_0v (by simp) n6904_0_0t7
private theorem n6904_0_0j8 : SpanFeatureComponent (atomOwner ⟨6904,by decide⟩) 131 (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6904_0_0v (by simp) n6904_0_0t8
private theorem n6904_0_0j9 : SpanFeatureComponent (atomOwner ⟨6904,by decide⟩) 131 (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6904_0_0v (by simp) n6904_0_0t9
private theorem n6904_0_0j4 : SpanFeatureComponent (atomOwner ⟨6904,by decide⟩) 131 (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6904_valid endpointValue6905_valid endpointPass6904_4
private theorem n6904_0_0j10 : SpanFeatureComponent (atomOwner ⟨6904,by decide⟩) 131 (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6904_valid endpointValue6905_valid endpointPass6904_10
theorem atomReplay6904 : Numerics.SpanFeatureBounds (atomOwner ⟨6904,by decide⟩) (atomSpan ⟨6904,by decide⟩) (atomLeft ⟨6904,by decide⟩) (atomRight ⟨6904,by decide⟩) := by
  have hs : atomSpan ⟨6904,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6904,by decide⟩ = (⟨29710304171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6904,by decide⟩ = (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6904_0_0j0
  · exact n6904_0_0j1
  · exact n6904_0_0j2
  · exact n6904_0_0j3
  · exact n6904_0_0j4
  · exact n6904_0_0j5
  · exact n6904_0_0j6
  · exact n6904_0_0j7
  · exact n6904_0_0j8
  · exact n6904_0_0j9
  · exact n6904_0_0j10
private theorem n6905_0_0j0 : SpanFeatureComponent (atomOwner ⟨6905,by decide⟩) 131 (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6905_0_0v (by simp) n6905_0_0t0
private theorem n6905_0_0j1 : SpanFeatureComponent (atomOwner ⟨6905,by decide⟩) 131 (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6905_0_0v (by simp) n6905_0_0t1
private theorem n6905_0_0j2 : SpanFeatureComponent (atomOwner ⟨6905,by decide⟩) 131 (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6905_0_0v (by simp) n6905_0_0t2
private theorem n6905_0_0j3 : SpanFeatureComponent (atomOwner ⟨6905,by decide⟩) 131 (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6905_0_0v (by simp) n6905_0_0t3
private theorem n6905_0_0j5 : SpanFeatureComponent (atomOwner ⟨6905,by decide⟩) 131 (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6905_0_0v (by simp) n6905_0_0t5
private theorem n6905_0_0j6 : SpanFeatureComponent (atomOwner ⟨6905,by decide⟩) 131 (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6905_0_0v (fun _ => activeSpan131) n6905_0_0t6
private theorem n6905_0_0j7 : SpanFeatureComponent (atomOwner ⟨6905,by decide⟩) 131 (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6905_0_0v (by simp) n6905_0_0t7
private theorem n6905_0_0j8 : SpanFeatureComponent (atomOwner ⟨6905,by decide⟩) 131 (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6905_0_0v (by simp) n6905_0_0t8
private theorem n6905_0_0j9 : SpanFeatureComponent (atomOwner ⟨6905,by decide⟩) 131 (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6905_0_0v (by simp) n6905_0_0t9
private theorem n6905_0_0j4 : SpanFeatureComponent (atomOwner ⟨6905,by decide⟩) 131 (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6905_valid endpointValue6906_valid endpointPass6905_4
private theorem n6905_0_0j10 : SpanFeatureComponent (atomOwner ⟨6905,by decide⟩) 131 (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6905_valid endpointValue6906_valid endpointPass6905_10
theorem atomReplay6905 : Numerics.SpanFeatureBounds (atomOwner ⟨6905,by decide⟩) (atomSpan ⟨6905,by decide⟩) (atomLeft ⟨6905,by decide⟩) (atomRight ⟨6905,by decide⟩) := by
  have hs : atomSpan ⟨6905,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6905,by decide⟩ = (⟨3713831369,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6905,by decide⟩ = (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6905_0_0j0
  · exact n6905_0_0j1
  · exact n6905_0_0j2
  · exact n6905_0_0j3
  · exact n6905_0_0j4
  · exact n6905_0_0j5
  · exact n6905_0_0j6
  · exact n6905_0_0j7
  · exact n6905_0_0j8
  · exact n6905_0_0j9
  · exact n6905_0_0j10
private theorem n6906_0_0j0 : SpanFeatureComponent (atomOwner ⟨6906,by decide⟩) 131 (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) (⟨7253747,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6906_0_0v (by simp) n6906_0_0t0
private theorem n6906_0_0j1 : SpanFeatureComponent (atomOwner ⟨6906,by decide⟩) 131 (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) (⟨7253747,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6906_0_0v (by simp) n6906_0_0t1
private theorem n6906_0_0j2 : SpanFeatureComponent (atomOwner ⟨6906,by decide⟩) 131 (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) (⟨7253747,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6906_0_0v (by simp) n6906_0_0t2
private theorem n6906_0_0j3 : SpanFeatureComponent (atomOwner ⟨6906,by decide⟩) 131 (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) (⟨7253747,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6906_0_0v (by simp) n6906_0_0t3
private theorem n6906_0_0j5 : SpanFeatureComponent (atomOwner ⟨6906,by decide⟩) 131 (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) (⟨7253747,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6906_0_0v (by simp) n6906_0_0t5
private theorem n6906_0_0j6 : SpanFeatureComponent (atomOwner ⟨6906,by decide⟩) 131 (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) (⟨7253747,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6906_0_0v (fun _ => activeSpan131) n6906_0_0t6
private theorem n6906_0_0j7 : SpanFeatureComponent (atomOwner ⟨6906,by decide⟩) 131 (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) (⟨7253747,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6906_0_0v (by simp) n6906_0_0t7
private theorem n6906_0_0j8 : SpanFeatureComponent (atomOwner ⟨6906,by decide⟩) 131 (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) (⟨7253747,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6906_0_0v (by simp) n6906_0_0t8
private theorem n6906_0_0j9 : SpanFeatureComponent (atomOwner ⟨6906,by decide⟩) 131 (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) (⟨7253747,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6906_0_0v (by simp) n6906_0_0t9
private theorem n6906_0_0j4 : SpanFeatureComponent (atomOwner ⟨6906,by decide⟩) 131 (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) (⟨7253747,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6906_valid endpointValue6907_valid endpointPass6906_4
private theorem n6906_0_0j10 : SpanFeatureComponent (atomOwner ⟨6906,by decide⟩) 131 (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) (⟨7253747,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6906_valid endpointValue6907_valid endpointPass6906_10
theorem atomReplay6906 : Numerics.SpanFeatureBounds (atomOwner ⟨6906,by decide⟩) (atomSpan ⟨6906,by decide⟩) (atomLeft ⟨6906,by decide⟩) (atomRight ⟨6906,by decide⟩) := by
  have hs : atomSpan ⟨6906,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6906,by decide⟩ = (⟨1100407363,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6906,by decide⟩ = (⟨7253747,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6906_0_0j0
  · exact n6906_0_0j1
  · exact n6906_0_0j2
  · exact n6906_0_0j3
  · exact n6906_0_0j4
  · exact n6906_0_0j5
  · exact n6906_0_0j6
  · exact n6906_0_0j7
  · exact n6906_0_0j8
  · exact n6906_0_0j9
  · exact n6906_0_0j10
private theorem n6907_0_0j0 : SpanFeatureComponent (atomOwner ⟨6907,by decide⟩) 131 (⟨7253747,11059200,by decide,by decide⟩ : ℚ) (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6907_0_0v (by simp) n6907_0_0t0
private theorem n6907_0_0j1 : SpanFeatureComponent (atomOwner ⟨6907,by decide⟩) 131 (⟨7253747,11059200,by decide,by decide⟩ : ℚ) (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6907_0_0v (by simp) n6907_0_0t1
private theorem n6907_0_0j2 : SpanFeatureComponent (atomOwner ⟨6907,by decide⟩) 131 (⟨7253747,11059200,by decide,by decide⟩ : ℚ) (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6907_0_0v (by simp) n6907_0_0t2
private theorem n6907_0_0j3 : SpanFeatureComponent (atomOwner ⟨6907,by decide⟩) 131 (⟨7253747,11059200,by decide,by decide⟩ : ℚ) (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6907_0_0v (by simp) n6907_0_0t3
private theorem n6907_0_0j5 : SpanFeatureComponent (atomOwner ⟨6907,by decide⟩) 131 (⟨7253747,11059200,by decide,by decide⟩ : ℚ) (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6907_0_0v (by simp) n6907_0_0t5
private theorem n6907_0_0j6 : SpanFeatureComponent (atomOwner ⟨6907,by decide⟩) 131 (⟨7253747,11059200,by decide,by decide⟩ : ℚ) (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6907_0_0v (fun _ => activeSpan131) n6907_0_0t6
private theorem n6907_0_0j7 : SpanFeatureComponent (atomOwner ⟨6907,by decide⟩) 131 (⟨7253747,11059200,by decide,by decide⟩ : ℚ) (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6907_0_0v (by simp) n6907_0_0t7
private theorem n6907_0_0j8 : SpanFeatureComponent (atomOwner ⟨6907,by decide⟩) 131 (⟨7253747,11059200,by decide,by decide⟩ : ℚ) (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6907_0_0v (by simp) n6907_0_0t8
private theorem n6907_0_0j9 : SpanFeatureComponent (atomOwner ⟨6907,by decide⟩) 131 (⟨7253747,11059200,by decide,by decide⟩ : ℚ) (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6907_0_0v (by simp) n6907_0_0t9
private theorem n6907_0_0j4 : SpanFeatureComponent (atomOwner ⟨6907,by decide⟩) 131 (⟨7253747,11059200,by decide,by decide⟩ : ℚ) (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6907_valid endpointValue6908_valid endpointPass6907_4
private theorem n6907_0_0j10 : SpanFeatureComponent (atomOwner ⟨6907,by decide⟩) 131 (⟨7253747,11059200,by decide,by decide⟩ : ℚ) (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6907_valid endpointValue6908_valid endpointPass6907_10
theorem atomReplay6907 : Numerics.SpanFeatureBounds (atomOwner ⟨6907,by decide⟩) (atomSpan ⟨6907,by decide⟩) (atomLeft ⟨6907,by decide⟩) (atomRight ⟨6907,by decide⟩) := by
  have hs : atomSpan ⟨6907,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6907,by decide⟩ = (⟨7253747,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6907,by decide⟩ = (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6907_0_0j0
  · exact n6907_0_0j1
  · exact n6907_0_0j2
  · exact n6907_0_0j3
  · exact n6907_0_0j4
  · exact n6907_0_0j5
  · exact n6907_0_0j6
  · exact n6907_0_0j7
  · exact n6907_0_0j8
  · exact n6907_0_0j9
  · exact n6907_0_0j10
private theorem n6908_0_0j0 : SpanFeatureComponent (atomOwner ⟨6908,by decide⟩) 131 (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) (⟨137555781,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6908_0_0v (by simp) n6908_0_0t0
private theorem n6908_0_0j1 : SpanFeatureComponent (atomOwner ⟨6908,by decide⟩) 131 (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) (⟨137555781,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6908_0_0v (by simp) n6908_0_0t1
private theorem n6908_0_0j2 : SpanFeatureComponent (atomOwner ⟨6908,by decide⟩) 131 (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) (⟨137555781,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6908_0_0v (by simp) n6908_0_0t2
private theorem n6908_0_0j3 : SpanFeatureComponent (atomOwner ⟨6908,by decide⟩) 131 (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) (⟨137555781,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6908_0_0v (by simp) n6908_0_0t3
private theorem n6908_0_0j5 : SpanFeatureComponent (atomOwner ⟨6908,by decide⟩) 131 (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) (⟨137555781,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6908_0_0v (by simp) n6908_0_0t5
private theorem n6908_0_0j6 : SpanFeatureComponent (atomOwner ⟨6908,by decide⟩) 131 (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) (⟨137555781,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6908_0_0v (fun _ => activeSpan131) n6908_0_0t6
private theorem n6908_0_0j7 : SpanFeatureComponent (atomOwner ⟨6908,by decide⟩) 131 (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) (⟨137555781,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6908_0_0v (by simp) n6908_0_0t7
private theorem n6908_0_0j8 : SpanFeatureComponent (atomOwner ⟨6908,by decide⟩) 131 (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) (⟨137555781,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6908_0_0v (by simp) n6908_0_0t8
private theorem n6908_0_0j9 : SpanFeatureComponent (atomOwner ⟨6908,by decide⟩) 131 (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) (⟨137555781,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6908_0_0v (by simp) n6908_0_0t9
private theorem n6908_0_0j4 : SpanFeatureComponent (atomOwner ⟨6908,by decide⟩) 131 (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) (⟨137555781,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6908_valid endpointValue6909_valid endpointPass6908_4
private theorem n6908_0_0j10 : SpanFeatureComponent (atomOwner ⟨6908,by decide⟩) 131 (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) (⟨137555781,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6908_valid endpointValue6909_valid endpointPass6908_10
theorem atomReplay6908 : Numerics.SpanFeatureBounds (atomOwner ⟨6908,by decide⟩) (atomSpan ⟨6908,by decide⟩) (atomLeft ⟨6908,by decide⟩) (atomRight ⟨6908,by decide⟩) := by
  have hs : atomSpan ⟨6908,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6908,by decide⟩ = (⟨29711697679,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6908,by decide⟩ = (⟨137555781,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6908_0_0j0
  · exact n6908_0_0j1
  · exact n6908_0_0j2
  · exact n6908_0_0j3
  · exact n6908_0_0j4
  · exact n6908_0_0j5
  · exact n6908_0_0j6
  · exact n6908_0_0j7
  · exact n6908_0_0j8
  · exact n6908_0_0j9
  · exact n6908_0_0j10
private theorem n6909_0_0j0 : SpanFeatureComponent (atomOwner ⟨6909,by decide⟩) 131 (⟨137555781,209715200,by decide,by decide⟩ : ℚ) (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6909_0_0v (by simp) n6909_0_0t0
private theorem n6909_0_0j1 : SpanFeatureComponent (atomOwner ⟨6909,by decide⟩) 131 (⟨137555781,209715200,by decide,by decide⟩ : ℚ) (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6909_0_0v (by simp) n6909_0_0t1
private theorem n6909_0_0j2 : SpanFeatureComponent (atomOwner ⟨6909,by decide⟩) 131 (⟨137555781,209715200,by decide,by decide⟩ : ℚ) (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6909_0_0v (by simp) n6909_0_0t2
private theorem n6909_0_0j3 : SpanFeatureComponent (atomOwner ⟨6909,by decide⟩) 131 (⟨137555781,209715200,by decide,by decide⟩ : ℚ) (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6909_0_0v (by simp) n6909_0_0t3
private theorem n6909_0_0j5 : SpanFeatureComponent (atomOwner ⟨6909,by decide⟩) 131 (⟨137555781,209715200,by decide,by decide⟩ : ℚ) (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6909_0_0v (by simp) n6909_0_0t5
private theorem n6909_0_0j6 : SpanFeatureComponent (atomOwner ⟨6909,by decide⟩) 131 (⟨137555781,209715200,by decide,by decide⟩ : ℚ) (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6909_0_0v (fun _ => activeSpan131) n6909_0_0t6
private theorem n6909_0_0j7 : SpanFeatureComponent (atomOwner ⟨6909,by decide⟩) 131 (⟨137555781,209715200,by decide,by decide⟩ : ℚ) (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6909_0_0v (by simp) n6909_0_0t7
private theorem n6909_0_0j8 : SpanFeatureComponent (atomOwner ⟨6909,by decide⟩) 131 (⟨137555781,209715200,by decide,by decide⟩ : ℚ) (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6909_0_0v (by simp) n6909_0_0t8
private theorem n6909_0_0j9 : SpanFeatureComponent (atomOwner ⟨6909,by decide⟩) 131 (⟨137555781,209715200,by decide,by decide⟩ : ℚ) (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6909_0_0v (by simp) n6909_0_0t9
private theorem n6909_0_0j4 : SpanFeatureComponent (atomOwner ⟨6909,by decide⟩) 131 (⟨137555781,209715200,by decide,by decide⟩ : ℚ) (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6909_valid endpointValue6910_valid endpointPass6909_4
private theorem n6909_0_0j10 : SpanFeatureComponent (atomOwner ⟨6909,by decide⟩) 131 (⟨137555781,209715200,by decide,by decide⟩ : ℚ) (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6909_valid endpointValue6910_valid endpointPass6909_10
theorem atomReplay6909 : Numerics.SpanFeatureBounds (atomOwner ⟨6909,by decide⟩) (atomSpan ⟨6909,by decide⟩) (atomLeft ⟨6909,by decide⟩) (atomRight ⟨6909,by decide⟩) := by
  have hs : atomSpan ⟨6909,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6909,by decide⟩ = (⟨137555781,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6909,by decide⟩ = (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6909_0_0j0
  · exact n6909_0_0j1
  · exact n6909_0_0j2
  · exact n6909_0_0j3
  · exact n6909_0_0j4
  · exact n6909_0_0j5
  · exact n6909_0_0j6
  · exact n6909_0_0j7
  · exact n6909_0_0j8
  · exact n6909_0_0j9
  · exact n6909_0_0j10
private theorem n6910_0_0j0 : SpanFeatureComponent (atomOwner ⟨6910,by decide⟩) 131 (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) (⟨464261779,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6910_0_0v (by simp) n6910_0_0t0
private theorem n6910_0_0j1 : SpanFeatureComponent (atomOwner ⟨6910,by decide⟩) 131 (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) (⟨464261779,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6910_0_0v (by simp) n6910_0_0t1
private theorem n6910_0_0j2 : SpanFeatureComponent (atomOwner ⟨6910,by decide⟩) 131 (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) (⟨464261779,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6910_0_0v (by simp) n6910_0_0t2
private theorem n6910_0_0j3 : SpanFeatureComponent (atomOwner ⟨6910,by decide⟩) 131 (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) (⟨464261779,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6910_0_0v (by simp) n6910_0_0t3
private theorem n6910_0_0j5 : SpanFeatureComponent (atomOwner ⟨6910,by decide⟩) 131 (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) (⟨464261779,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6910_0_0v (by simp) n6910_0_0t5
private theorem n6910_0_0j6 : SpanFeatureComponent (atomOwner ⟨6910,by decide⟩) 131 (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) (⟨464261779,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6910_0_0v (fun _ => activeSpan131) n6910_0_0t6
private theorem n6910_0_0j7 : SpanFeatureComponent (atomOwner ⟨6910,by decide⟩) 131 (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) (⟨464261779,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6910_0_0v (by simp) n6910_0_0t7
private theorem n6910_0_0j8 : SpanFeatureComponent (atomOwner ⟨6910,by decide⟩) 131 (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) (⟨464261779,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6910_0_0v (by simp) n6910_0_0t8
private theorem n6910_0_0j9 : SpanFeatureComponent (atomOwner ⟨6910,by decide⟩) 131 (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) (⟨464261779,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6910_0_0v (by simp) n6910_0_0t9
private theorem n6910_0_0j4 : SpanFeatureComponent (atomOwner ⟨6910,by decide⟩) 131 (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) (⟨464261779,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6910_valid endpointValue6911_valid endpointPass6910_4
private theorem n6910_0_0j10 : SpanFeatureComponent (atomOwner ⟨6910,by decide⟩) 131 (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) (⟨464261779,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6910_valid endpointValue6911_valid endpointPass6910_10
theorem atomReplay6910 : Numerics.SpanFeatureBounds (atomOwner ⟨6910,by decide⟩) (atomSpan ⟨6910,by decide⟩) (atomLeft ⟨6910,by decide⟩) (atomRight ⟨6910,by decide⟩) := by
  have hs : atomSpan ⟨6910,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6910,by decide⟩ = (⟨29712400757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6910,by decide⟩ = (⟨464261779,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6910_0_0j0
  · exact n6910_0_0j1
  · exact n6910_0_0j2
  · exact n6910_0_0j3
  · exact n6910_0_0j4
  · exact n6910_0_0j5
  · exact n6910_0_0j6
  · exact n6910_0_0j7
  · exact n6910_0_0j8
  · exact n6910_0_0j9
  · exact n6910_0_0j10
private theorem n6911_0_0j0 : SpanFeatureComponent (atomOwner ⟨6911,by decide⟩) 131 (⟨464261779,707788800,by decide,by decide⟩ : ℚ) (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6911_0_0v (by simp) n6911_0_0t0
private theorem n6911_0_0j1 : SpanFeatureComponent (atomOwner ⟨6911,by decide⟩) 131 (⟨464261779,707788800,by decide,by decide⟩ : ℚ) (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6911_0_0v (by simp) n6911_0_0t1
private theorem n6911_0_0j2 : SpanFeatureComponent (atomOwner ⟨6911,by decide⟩) 131 (⟨464261779,707788800,by decide,by decide⟩ : ℚ) (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6911_0_0v (by simp) n6911_0_0t2
private theorem n6911_0_0j3 : SpanFeatureComponent (atomOwner ⟨6911,by decide⟩) 131 (⟨464261779,707788800,by decide,by decide⟩ : ℚ) (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6911_0_0v (by simp) n6911_0_0t3
private theorem n6911_0_0j5 : SpanFeatureComponent (atomOwner ⟨6911,by decide⟩) 131 (⟨464261779,707788800,by decide,by decide⟩ : ℚ) (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6911_0_0v (by simp) n6911_0_0t5
private theorem n6911_0_0j6 : SpanFeatureComponent (atomOwner ⟨6911,by decide⟩) 131 (⟨464261779,707788800,by decide,by decide⟩ : ℚ) (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6911_0_0v (fun _ => activeSpan131) n6911_0_0t6
private theorem n6911_0_0j7 : SpanFeatureComponent (atomOwner ⟨6911,by decide⟩) 131 (⟨464261779,707788800,by decide,by decide⟩ : ℚ) (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6911_0_0v (by simp) n6911_0_0t7
private theorem n6911_0_0j8 : SpanFeatureComponent (atomOwner ⟨6911,by decide⟩) 131 (⟨464261779,707788800,by decide,by decide⟩ : ℚ) (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6911_0_0v (by simp) n6911_0_0t8
private theorem n6911_0_0j9 : SpanFeatureComponent (atomOwner ⟨6911,by decide⟩) 131 (⟨464261779,707788800,by decide,by decide⟩ : ℚ) (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6911_0_0v (by simp) n6911_0_0t9
private theorem n6911_0_0j4 : SpanFeatureComponent (atomOwner ⟨6911,by decide⟩) 131 (⟨464261779,707788800,by decide,by decide⟩ : ℚ) (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6911_valid endpointValue6912_valid endpointPass6911_4
private theorem n6911_0_0j10 : SpanFeatureComponent (atomOwner ⟨6911,by decide⟩) 131 (⟨464261779,707788800,by decide,by decide⟩ : ℚ) (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6911_valid endpointValue6912_valid endpointPass6911_10
theorem atomReplay6911 : Numerics.SpanFeatureBounds (atomOwner ⟨6911,by decide⟩) (atomSpan ⟨6911,by decide⟩) (atomLeft ⟨6911,by decide⟩) (atomRight ⟨6911,by decide⟩) := by
  have hs : atomSpan ⟨6911,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6911,by decide⟩ = (⟨464261779,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6911,by decide⟩ = (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6911_0_0j0
  · exact n6911_0_0j1
  · exact n6911_0_0j2
  · exact n6911_0_0j3
  · exact n6911_0_0j4
  · exact n6911_0_0j5
  · exact n6911_0_0j6
  · exact n6911_0_0j7
  · exact n6911_0_0j8
  · exact n6911_0_0j9
  · exact n6911_0_0j10

theorem replayPart215 : CoversIndices AtomReplayed 6880 6912 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6880 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6880
  · intro h
    exact atomReplay6881
  · intro h
    exact atomReplay6882
  · intro h
    exact atomReplay6883
  · intro h
    exact atomReplay6884
  · intro h
    exact atomReplay6885
  · intro h
    exact atomReplay6886
  · intro h
    exact atomReplay6887
  · intro h
    exact atomReplay6888
  · intro h
    exact atomReplay6889
  · intro h
    exact atomReplay6890
  · intro h
    exact atomReplay6891
  · intro h
    exact atomReplay6892
  · intro h
    exact atomReplay6893
  · intro h
    exact atomReplay6894
  · intro h
    exact atomReplay6895
  · intro h
    exact atomReplay6896
  · intro h
    exact atomReplay6897
  · intro h
    exact atomReplay6898
  · intro h
    exact atomReplay6899
  · intro h
    exact atomReplay6900
  · intro h
    exact atomReplay6901
  · intro h
    exact atomReplay6902
  · intro h
    exact atomReplay6903
  · intro h
    exact atomReplay6904
  · intro h
    exact atomReplay6905
  · intro h
    exact atomReplay6906
  · intro h
    exact atomReplay6907
  · intro h
    exact atomReplay6908
  · intro h
    exact atomReplay6909
  · intro h
    exact atomReplay6910
  · intro h
    exact atomReplay6911
end Frankl.CertificateFeature
