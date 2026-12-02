import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part192
import Frankl.CertificateFeatureReplay.Part190
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6144_0_0j0 : SpanFeatureComponent (atomOwner ⟨6144,by decide⟩) 130 (⟨136329703,209715200,by decide,by decide⟩ : ℚ) (⟨57514553,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6144_0_0v (by simp) n6144_0_0t0
private theorem n6144_0_0j1 : SpanFeatureComponent (atomOwner ⟨6144,by decide⟩) 130 (⟨136329703,209715200,by decide,by decide⟩ : ℚ) (⟨57514553,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6144_0_0v (by simp) n6144_0_0t1
private theorem n6144_0_0j2 : SpanFeatureComponent (atomOwner ⟨6144,by decide⟩) 130 (⟨136329703,209715200,by decide,by decide⟩ : ℚ) (⟨57514553,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6144_0_0v (by simp) n6144_0_0t2
private theorem n6144_0_0j3 : SpanFeatureComponent (atomOwner ⟨6144,by decide⟩) 130 (⟨136329703,209715200,by decide,by decide⟩ : ℚ) (⟨57514553,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6144_0_0v (by simp) n6144_0_0t3
private theorem n6144_0_0j5 : SpanFeatureComponent (atomOwner ⟨6144,by decide⟩) 130 (⟨136329703,209715200,by decide,by decide⟩ : ℚ) (⟨57514553,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6144_0_0v (by simp) n6144_0_0t5
private theorem n6144_0_0j6 : SpanFeatureComponent (atomOwner ⟨6144,by decide⟩) 130 (⟨136329703,209715200,by decide,by decide⟩ : ℚ) (⟨57514553,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6144_0_0v (fun _ => activeSpan130) n6144_0_0t6
private theorem n6144_0_0j7 : SpanFeatureComponent (atomOwner ⟨6144,by decide⟩) 130 (⟨136329703,209715200,by decide,by decide⟩ : ℚ) (⟨57514553,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6144_0_0v (by simp) n6144_0_0t7
private theorem n6144_0_0j8 : SpanFeatureComponent (atomOwner ⟨6144,by decide⟩) 130 (⟨136329703,209715200,by decide,by decide⟩ : ℚ) (⟨57514553,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6144_0_0v (by simp) n6144_0_0t8
private theorem n6144_0_0j9 : SpanFeatureComponent (atomOwner ⟨6144,by decide⟩) 130 (⟨136329703,209715200,by decide,by decide⟩ : ℚ) (⟨57514553,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6144_0_0v (by simp) n6144_0_0t9
private theorem n6144_0_0j4 : SpanFeatureComponent (atomOwner ⟨6144,by decide⟩) 130 (⟨136329703,209715200,by decide,by decide⟩ : ℚ) (⟨57514553,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6144_valid endpointValue6145_valid endpointPass6144_4
private theorem n6144_0_0j10 : SpanFeatureComponent (atomOwner ⟨6144,by decide⟩) 130 (⟨136329703,209715200,by decide,by decide⟩ : ℚ) (⟨57514553,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6144_valid endpointValue6145_valid endpointPass6144_10
theorem atomReplay6144 : Numerics.SpanFeatureBounds (atomOwner ⟨6144,by decide⟩) (atomSpan ⟨6144,by decide⟩) (atomLeft ⟨6144,by decide⟩) (atomRight ⟨6144,by decide⟩) := by
  have hs : atomSpan ⟨6144,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6144,by decide⟩ = (⟨136329703,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6144,by decide⟩ = (⟨57514553,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6144_0_0j0
  · exact n6144_0_0j1
  · exact n6144_0_0j2
  · exact n6144_0_0j3
  · exact n6144_0_0j4
  · exact n6144_0_0j5
  · exact n6144_0_0j6
  · exact n6144_0_0j7
  · exact n6144_0_0j8
  · exact n6144_0_0j9
  · exact n6144_0_0j10
private theorem n6145_0_0j0 : SpanFeatureComponent (atomOwner ⟨6145,by decide⟩) 130 (⟨57514553,88473600,by decide,by decide⟩ : ℚ) (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6145_0_0v (by simp) n6145_0_0t0
private theorem n6145_0_0j1 : SpanFeatureComponent (atomOwner ⟨6145,by decide⟩) 130 (⟨57514553,88473600,by decide,by decide⟩ : ℚ) (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6145_0_0v (by simp) n6145_0_0t1
private theorem n6145_0_0j2 : SpanFeatureComponent (atomOwner ⟨6145,by decide⟩) 130 (⟨57514553,88473600,by decide,by decide⟩ : ℚ) (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6145_0_0v (by simp) n6145_0_0t2
private theorem n6145_0_0j3 : SpanFeatureComponent (atomOwner ⟨6145,by decide⟩) 130 (⟨57514553,88473600,by decide,by decide⟩ : ℚ) (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6145_0_0v (by simp) n6145_0_0t3
private theorem n6145_0_0j5 : SpanFeatureComponent (atomOwner ⟨6145,by decide⟩) 130 (⟨57514553,88473600,by decide,by decide⟩ : ℚ) (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6145_0_0v (by simp) n6145_0_0t5
private theorem n6145_0_0j6 : SpanFeatureComponent (atomOwner ⟨6145,by decide⟩) 130 (⟨57514553,88473600,by decide,by decide⟩ : ℚ) (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6145_0_0v (fun _ => activeSpan130) n6145_0_0t6
private theorem n6145_0_0j7 : SpanFeatureComponent (atomOwner ⟨6145,by decide⟩) 130 (⟨57514553,88473600,by decide,by decide⟩ : ℚ) (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6145_0_0v (by simp) n6145_0_0t7
private theorem n6145_0_0j8 : SpanFeatureComponent (atomOwner ⟨6145,by decide⟩) 130 (⟨57514553,88473600,by decide,by decide⟩ : ℚ) (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6145_0_0v (by simp) n6145_0_0t8
private theorem n6145_0_0j9 : SpanFeatureComponent (atomOwner ⟨6145,by decide⟩) 130 (⟨57514553,88473600,by decide,by decide⟩ : ℚ) (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6145_0_0v (by simp) n6145_0_0t9
private theorem n6145_0_0j4 : SpanFeatureComponent (atomOwner ⟨6145,by decide⟩) 130 (⟨57514553,88473600,by decide,by decide⟩ : ℚ) (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6145_valid endpointValue6146_valid endpointPass6145_4
private theorem n6145_0_0j10 : SpanFeatureComponent (atomOwner ⟨6145,by decide⟩) 130 (⟨57514553,88473600,by decide,by decide⟩ : ℚ) (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6145_valid endpointValue6146_valid endpointPass6145_10
theorem atomReplay6145 : Numerics.SpanFeatureBounds (atomOwner ⟨6145,by decide⟩) (atomSpan ⟨6145,by decide⟩) (atomLeft ⟨6145,by decide⟩) (atomRight ⟨6145,by decide⟩) := by
  have hs : atomSpan ⟨6145,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6145,by decide⟩ = (⟨57514553,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6145,by decide⟩ = (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6145_0_0j0
  · exact n6145_0_0j1
  · exact n6145_0_0j2
  · exact n6145_0_0j3
  · exact n6145_0_0j4
  · exact n6145_0_0j5
  · exact n6145_0_0j6
  · exact n6145_0_0j7
  · exact n6145_0_0j8
  · exact n6145_0_0j9
  · exact n6145_0_0j10
private theorem n6146_0_0j0 : SpanFeatureComponent (atomOwner ⟨6146,by decide⟩) 130 (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) (⟨3408327,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6146_0_0v (by simp) n6146_0_0t0
private theorem n6146_0_0j1 : SpanFeatureComponent (atomOwner ⟨6146,by decide⟩) 130 (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) (⟨3408327,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6146_0_0v (by simp) n6146_0_0t1
private theorem n6146_0_0j2 : SpanFeatureComponent (atomOwner ⟨6146,by decide⟩) 130 (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) (⟨3408327,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6146_0_0v (by simp) n6146_0_0t2
private theorem n6146_0_0j3 : SpanFeatureComponent (atomOwner ⟨6146,by decide⟩) 130 (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) (⟨3408327,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6146_0_0v (by simp) n6146_0_0t3
private theorem n6146_0_0j5 : SpanFeatureComponent (atomOwner ⟨6146,by decide⟩) 130 (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) (⟨3408327,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6146_0_0v (by simp) n6146_0_0t5
private theorem n6146_0_0j6 : SpanFeatureComponent (atomOwner ⟨6146,by decide⟩) 130 (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) (⟨3408327,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6146_0_0v (fun _ => activeSpan130) n6146_0_0t6
private theorem n6146_0_0j7 : SpanFeatureComponent (atomOwner ⟨6146,by decide⟩) 130 (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) (⟨3408327,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6146_0_0v (by simp) n6146_0_0t7
private theorem n6146_0_0j8 : SpanFeatureComponent (atomOwner ⟨6146,by decide⟩) 130 (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) (⟨3408327,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6146_0_0v (by simp) n6146_0_0t8
private theorem n6146_0_0j9 : SpanFeatureComponent (atomOwner ⟨6146,by decide⟩) 130 (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) (⟨3408327,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6146_0_0v (by simp) n6146_0_0t9
private theorem n6146_0_0j4 : SpanFeatureComponent (atomOwner ⟨6146,by decide⟩) 130 (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) (⟨3408327,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6146_valid endpointValue6147_valid endpointPass6146_4
private theorem n6146_0_0j10 : SpanFeatureComponent (atomOwner ⟨6146,by decide⟩) 130 (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) (⟨3408327,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6146_valid endpointValue6147_valid endpointPass6146_10
theorem atomReplay6146 : Numerics.SpanFeatureBounds (atomOwner ⟨6146,by decide⟩) (atomSpan ⟨6146,by decide⟩) (atomLeft ⟨6146,by decide⟩) (atomRight ⟨6146,by decide⟩) := by
  have hs : atomSpan ⟨6146,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6146,by decide⟩ = (⟨3680961787,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6146,by decide⟩ = (⟨3408327,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6146_0_0j0
  · exact n6146_0_0j1
  · exact n6146_0_0j2
  · exact n6146_0_0j3
  · exact n6146_0_0j4
  · exact n6146_0_0j5
  · exact n6146_0_0j6
  · exact n6146_0_0j7
  · exact n6146_0_0j8
  · exact n6146_0_0j9
  · exact n6146_0_0j10
private theorem n6147_0_0j0 : SpanFeatureComponent (atomOwner ⟨6147,by decide⟩) 130 (⟨3408327,5242880,by decide,by decide⟩ : ℚ) (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6147_0_0v (by simp) n6147_0_0t0
private theorem n6147_0_0j1 : SpanFeatureComponent (atomOwner ⟨6147,by decide⟩) 130 (⟨3408327,5242880,by decide,by decide⟩ : ℚ) (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6147_0_0v (by simp) n6147_0_0t1
private theorem n6147_0_0j2 : SpanFeatureComponent (atomOwner ⟨6147,by decide⟩) 130 (⟨3408327,5242880,by decide,by decide⟩ : ℚ) (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6147_0_0v (by simp) n6147_0_0t2
private theorem n6147_0_0j3 : SpanFeatureComponent (atomOwner ⟨6147,by decide⟩) 130 (⟨3408327,5242880,by decide,by decide⟩ : ℚ) (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6147_0_0v (by simp) n6147_0_0t3
private theorem n6147_0_0j5 : SpanFeatureComponent (atomOwner ⟨6147,by decide⟩) 130 (⟨3408327,5242880,by decide,by decide⟩ : ℚ) (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6147_0_0v (by simp) n6147_0_0t5
private theorem n6147_0_0j6 : SpanFeatureComponent (atomOwner ⟨6147,by decide⟩) 130 (⟨3408327,5242880,by decide,by decide⟩ : ℚ) (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6147_0_0v (fun _ => activeSpan130) n6147_0_0t6
private theorem n6147_0_0j7 : SpanFeatureComponent (atomOwner ⟨6147,by decide⟩) 130 (⟨3408327,5242880,by decide,by decide⟩ : ℚ) (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6147_0_0v (by simp) n6147_0_0t7
private theorem n6147_0_0j8 : SpanFeatureComponent (atomOwner ⟨6147,by decide⟩) 130 (⟨3408327,5242880,by decide,by decide⟩ : ℚ) (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6147_0_0v (by simp) n6147_0_0t8
private theorem n6147_0_0j9 : SpanFeatureComponent (atomOwner ⟨6147,by decide⟩) 130 (⟨3408327,5242880,by decide,by decide⟩ : ℚ) (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6147_0_0v (by simp) n6147_0_0t9
private theorem n6147_0_0j4 : SpanFeatureComponent (atomOwner ⟨6147,by decide⟩) 130 (⟨3408327,5242880,by decide,by decide⟩ : ℚ) (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6147_valid endpointValue6148_valid endpointPass6147_4
private theorem n6147_0_0j10 : SpanFeatureComponent (atomOwner ⟨6147,by decide⟩) 130 (⟨3408327,5242880,by decide,by decide⟩ : ℚ) (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6147_valid endpointValue6148_valid endpointPass6147_10
theorem atomReplay6147 : Numerics.SpanFeatureBounds (atomOwner ⟨6147,by decide⟩) (atomSpan ⟨6147,by decide⟩) (atomLeft ⟨6147,by decide⟩) (atomRight ⟨6147,by decide⟩) := by
  have hs : atomSpan ⟨6147,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6147,by decide⟩ = (⟨3408327,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6147,by decide⟩ = (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6147_0_0j0
  · exact n6147_0_0j1
  · exact n6147_0_0j2
  · exact n6147_0_0j3
  · exact n6147_0_0j4
  · exact n6147_0_0j5
  · exact n6147_0_0j6
  · exact n6147_0_0j7
  · exact n6147_0_0j8
  · exact n6147_0_0j9
  · exact n6147_0_0j10
private theorem n6148_0_0j0 : SpanFeatureComponent (atomOwner ⟨6148,by decide⟩) 130 (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) (⟨112337,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6148_0_0v (by simp) n6148_0_0t0
private theorem n6148_0_0j1 : SpanFeatureComponent (atomOwner ⟨6148,by decide⟩) 130 (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) (⟨112337,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6148_0_0v (by simp) n6148_0_0t1
private theorem n6148_0_0j2 : SpanFeatureComponent (atomOwner ⟨6148,by decide⟩) 130 (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) (⟨112337,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6148_0_0v (by simp) n6148_0_0t2
private theorem n6148_0_0j3 : SpanFeatureComponent (atomOwner ⟨6148,by decide⟩) 130 (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) (⟨112337,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6148_0_0v (by simp) n6148_0_0t3
private theorem n6148_0_0j5 : SpanFeatureComponent (atomOwner ⟨6148,by decide⟩) 130 (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) (⟨112337,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6148_0_0v (by simp) n6148_0_0t5
private theorem n6148_0_0j6 : SpanFeatureComponent (atomOwner ⟨6148,by decide⟩) 130 (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) (⟨112337,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6148_0_0v (fun _ => activeSpan130) n6148_0_0t6
private theorem n6148_0_0j7 : SpanFeatureComponent (atomOwner ⟨6148,by decide⟩) 130 (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) (⟨112337,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6148_0_0v (by simp) n6148_0_0t7
private theorem n6148_0_0j8 : SpanFeatureComponent (atomOwner ⟨6148,by decide⟩) 130 (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) (⟨112337,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6148_0_0v (by simp) n6148_0_0t8
private theorem n6148_0_0j9 : SpanFeatureComponent (atomOwner ⟨6148,by decide⟩) 130 (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) (⟨112337,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6148_0_0v (by simp) n6148_0_0t9
private theorem n6148_0_0j4 : SpanFeatureComponent (atomOwner ⟨6148,by decide⟩) 130 (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) (⟨112337,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6148_valid endpointValue6149_valid endpointPass6148_4
private theorem n6148_0_0j10 : SpanFeatureComponent (atomOwner ⟨6148,by decide⟩) 130 (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) (⟨112337,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6148_valid endpointValue6149_valid endpointPass6148_10
theorem atomReplay6148 : Numerics.SpanFeatureBounds (atomOwner ⟨6148,by decide⟩) (atomSpan ⟨6148,by decide⟩) (atomLeft ⟨6148,by decide⟩) (atomRight ⟨6148,by decide⟩) := by
  have hs : atomSpan ⟨6148,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6148,by decide⟩ = (⟨736205101,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6148,by decide⟩ = (⟨112337,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6148_0_0j0
  · exact n6148_0_0j1
  · exact n6148_0_0j2
  · exact n6148_0_0j3
  · exact n6148_0_0j4
  · exact n6148_0_0j5
  · exact n6148_0_0j6
  · exact n6148_0_0j7
  · exact n6148_0_0j8
  · exact n6148_0_0j9
  · exact n6148_0_0j10
private theorem n6149_0_0j0 : SpanFeatureComponent (atomOwner ⟨6149,by decide⟩) 130 (⟨112337,172800,by decide,by decide⟩ : ℚ) (⟨136336781,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6149_0_0v (by simp) n6149_0_0t0
private theorem n6149_0_0j1 : SpanFeatureComponent (atomOwner ⟨6149,by decide⟩) 130 (⟨112337,172800,by decide,by decide⟩ : ℚ) (⟨136336781,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6149_0_0v (by simp) n6149_0_0t1
private theorem n6149_0_0j2 : SpanFeatureComponent (atomOwner ⟨6149,by decide⟩) 130 (⟨112337,172800,by decide,by decide⟩ : ℚ) (⟨136336781,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6149_0_0v (by simp) n6149_0_0t2
private theorem n6149_0_0j3 : SpanFeatureComponent (atomOwner ⟨6149,by decide⟩) 130 (⟨112337,172800,by decide,by decide⟩ : ℚ) (⟨136336781,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6149_0_0v (by simp) n6149_0_0t3
private theorem n6149_0_0j5 : SpanFeatureComponent (atomOwner ⟨6149,by decide⟩) 130 (⟨112337,172800,by decide,by decide⟩ : ℚ) (⟨136336781,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6149_0_0v (by simp) n6149_0_0t5
private theorem n6149_0_0j6 : SpanFeatureComponent (atomOwner ⟨6149,by decide⟩) 130 (⟨112337,172800,by decide,by decide⟩ : ℚ) (⟨136336781,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6149_0_0v (fun _ => activeSpan130) n6149_0_0t6
private theorem n6149_0_0j7 : SpanFeatureComponent (atomOwner ⟨6149,by decide⟩) 130 (⟨112337,172800,by decide,by decide⟩ : ℚ) (⟨136336781,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6149_0_0v (by simp) n6149_0_0t7
private theorem n6149_0_0j8 : SpanFeatureComponent (atomOwner ⟨6149,by decide⟩) 130 (⟨112337,172800,by decide,by decide⟩ : ℚ) (⟨136336781,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6149_0_0v (by simp) n6149_0_0t8
private theorem n6149_0_0j9 : SpanFeatureComponent (atomOwner ⟨6149,by decide⟩) 130 (⟨112337,172800,by decide,by decide⟩ : ℚ) (⟨136336781,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6149_0_0v (by simp) n6149_0_0t9
private theorem n6149_0_0j4 : SpanFeatureComponent (atomOwner ⟨6149,by decide⟩) 130 (⟨112337,172800,by decide,by decide⟩ : ℚ) (⟨136336781,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6149_valid endpointValue6150_valid endpointPass6149_4
private theorem n6149_0_0j10 : SpanFeatureComponent (atomOwner ⟨6149,by decide⟩) 130 (⟨112337,172800,by decide,by decide⟩ : ℚ) (⟨136336781,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6149_valid endpointValue6150_valid endpointPass6149_10
theorem atomReplay6149 : Numerics.SpanFeatureBounds (atomOwner ⟨6149,by decide⟩) (atomSpan ⟨6149,by decide⟩) (atomLeft ⟨6149,by decide⟩) (atomRight ⟨6149,by decide⟩) := by
  have hs : atomSpan ⟨6149,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6149,by decide⟩ = (⟨112337,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6149,by decide⟩ = (⟨136336781,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6149_0_0j0
  · exact n6149_0_0j1
  · exact n6149_0_0j2
  · exact n6149_0_0j3
  · exact n6149_0_0j4
  · exact n6149_0_0j5
  · exact n6149_0_0j6
  · exact n6149_0_0j7
  · exact n6149_0_0j8
  · exact n6149_0_0j9
  · exact n6149_0_0j10
private theorem n6150_0_0j0 : SpanFeatureComponent (atomOwner ⟨6150,by decide⟩) 130 (⟨136336781,209715200,by decide,by decide⟩ : ℚ) (⟨460141039,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6150_0_0v (by simp) n6150_0_0t0
private theorem n6150_0_0j1 : SpanFeatureComponent (atomOwner ⟨6150,by decide⟩) 130 (⟨136336781,209715200,by decide,by decide⟩ : ℚ) (⟨460141039,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6150_0_0v (by simp) n6150_0_0t1
private theorem n6150_0_0j2 : SpanFeatureComponent (atomOwner ⟨6150,by decide⟩) 130 (⟨136336781,209715200,by decide,by decide⟩ : ℚ) (⟨460141039,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6150_0_0v (by simp) n6150_0_0t2
private theorem n6150_0_0j3 : SpanFeatureComponent (atomOwner ⟨6150,by decide⟩) 130 (⟨136336781,209715200,by decide,by decide⟩ : ℚ) (⟨460141039,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6150_0_0v (by simp) n6150_0_0t3
private theorem n6150_0_0j5 : SpanFeatureComponent (atomOwner ⟨6150,by decide⟩) 130 (⟨136336781,209715200,by decide,by decide⟩ : ℚ) (⟨460141039,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6150_0_0v (by simp) n6150_0_0t5
private theorem n6150_0_0j6 : SpanFeatureComponent (atomOwner ⟨6150,by decide⟩) 130 (⟨136336781,209715200,by decide,by decide⟩ : ℚ) (⟨460141039,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6150_0_0v (fun _ => activeSpan130) n6150_0_0t6
private theorem n6150_0_0j7 : SpanFeatureComponent (atomOwner ⟨6150,by decide⟩) 130 (⟨136336781,209715200,by decide,by decide⟩ : ℚ) (⟨460141039,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6150_0_0v (by simp) n6150_0_0t7
private theorem n6150_0_0j8 : SpanFeatureComponent (atomOwner ⟨6150,by decide⟩) 130 (⟨136336781,209715200,by decide,by decide⟩ : ℚ) (⟨460141039,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6150_0_0v (by simp) n6150_0_0t8
private theorem n6150_0_0j9 : SpanFeatureComponent (atomOwner ⟨6150,by decide⟩) 130 (⟨136336781,209715200,by decide,by decide⟩ : ℚ) (⟨460141039,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6150_0_0v (by simp) n6150_0_0t9
private theorem n6150_0_0j4 : SpanFeatureComponent (atomOwner ⟨6150,by decide⟩) 130 (⟨136336781,209715200,by decide,by decide⟩ : ℚ) (⟨460141039,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6150_valid endpointValue6151_valid endpointPass6150_4
private theorem n6150_0_0j10 : SpanFeatureComponent (atomOwner ⟨6150,by decide⟩) 130 (⟨136336781,209715200,by decide,by decide⟩ : ℚ) (⟨460141039,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6150_valid endpointValue6151_valid endpointPass6150_10
theorem atomReplay6150 : Numerics.SpanFeatureBounds (atomOwner ⟨6150,by decide⟩) (atomSpan ⟨6150,by decide⟩) (atomLeft ⟨6150,by decide⟩) (atomRight ⟨6150,by decide⟩) := by
  have hs : atomSpan ⟨6150,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6150,by decide⟩ = (⟨136336781,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6150,by decide⟩ = (⟨460141039,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6150_0_0j0
  · exact n6150_0_0j1
  · exact n6150_0_0j2
  · exact n6150_0_0j3
  · exact n6150_0_0j4
  · exact n6150_0_0j5
  · exact n6150_0_0j6
  · exact n6150_0_0j7
  · exact n6150_0_0j8
  · exact n6150_0_0j9
  · exact n6150_0_0j10
private theorem n6151_0_0j0 : SpanFeatureComponent (atomOwner ⟨6151,by decide⟩) 130 (⟨460141039,707788800,by decide,by decide⟩ : ℚ) (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6151_0_0v (by simp) n6151_0_0t0
private theorem n6151_0_0j1 : SpanFeatureComponent (atomOwner ⟨6151,by decide⟩) 130 (⟨460141039,707788800,by decide,by decide⟩ : ℚ) (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6151_0_0v (by simp) n6151_0_0t1
private theorem n6151_0_0j2 : SpanFeatureComponent (atomOwner ⟨6151,by decide⟩) 130 (⟨460141039,707788800,by decide,by decide⟩ : ℚ) (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6151_0_0v (by simp) n6151_0_0t2
private theorem n6151_0_0j3 : SpanFeatureComponent (atomOwner ⟨6151,by decide⟩) 130 (⟨460141039,707788800,by decide,by decide⟩ : ℚ) (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6151_0_0v (by simp) n6151_0_0t3
private theorem n6151_0_0j5 : SpanFeatureComponent (atomOwner ⟨6151,by decide⟩) 130 (⟨460141039,707788800,by decide,by decide⟩ : ℚ) (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6151_0_0v (by simp) n6151_0_0t5
private theorem n6151_0_0j6 : SpanFeatureComponent (atomOwner ⟨6151,by decide⟩) 130 (⟨460141039,707788800,by decide,by decide⟩ : ℚ) (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6151_0_0v (fun _ => activeSpan130) n6151_0_0t6
private theorem n6151_0_0j7 : SpanFeatureComponent (atomOwner ⟨6151,by decide⟩) 130 (⟨460141039,707788800,by decide,by decide⟩ : ℚ) (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6151_0_0v (by simp) n6151_0_0t7
private theorem n6151_0_0j8 : SpanFeatureComponent (atomOwner ⟨6151,by decide⟩) 130 (⟨460141039,707788800,by decide,by decide⟩ : ℚ) (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6151_0_0v (by simp) n6151_0_0t8
private theorem n6151_0_0j9 : SpanFeatureComponent (atomOwner ⟨6151,by decide⟩) 130 (⟨460141039,707788800,by decide,by decide⟩ : ℚ) (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6151_0_0v (by simp) n6151_0_0t9
private theorem n6151_0_0j4 : SpanFeatureComponent (atomOwner ⟨6151,by decide⟩) 130 (⟨460141039,707788800,by decide,by decide⟩ : ℚ) (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6151_valid endpointValue6152_valid endpointPass6151_4
private theorem n6151_0_0j10 : SpanFeatureComponent (atomOwner ⟨6151,by decide⟩) 130 (⟨460141039,707788800,by decide,by decide⟩ : ℚ) (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6151_valid endpointValue6152_valid endpointPass6151_10
theorem atomReplay6151 : Numerics.SpanFeatureBounds (atomOwner ⟨6151,by decide⟩) (atomSpan ⟨6151,by decide⟩) (atomLeft ⟨6151,by decide⟩) (atomRight ⟨6151,by decide⟩) := by
  have hs : atomSpan ⟨6151,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6151,by decide⟩ = (⟨460141039,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6151,by decide⟩ = (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6151_0_0j0
  · exact n6151_0_0j1
  · exact n6151_0_0j2
  · exact n6151_0_0j3
  · exact n6151_0_0j4
  · exact n6151_0_0j5
  · exact n6151_0_0j6
  · exact n6151_0_0j7
  · exact n6151_0_0j8
  · exact n6151_0_0j9
  · exact n6151_0_0j10
private theorem n6152_0_0j0 : SpanFeatureComponent (atomOwner ⟨6152,by decide⟩) 130 (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) (⟨85213,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6152_0_0v (by simp) n6152_0_0t0
private theorem n6152_0_0j1 : SpanFeatureComponent (atomOwner ⟨6152,by decide⟩) 130 (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) (⟨85213,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6152_0_0v (by simp) n6152_0_0t1
private theorem n6152_0_0j2 : SpanFeatureComponent (atomOwner ⟨6152,by decide⟩) 130 (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) (⟨85213,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6152_0_0v (by simp) n6152_0_0t2
private theorem n6152_0_0j3 : SpanFeatureComponent (atomOwner ⟨6152,by decide⟩) 130 (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) (⟨85213,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6152_0_0v (by simp) n6152_0_0t3
private theorem n6152_0_0j5 : SpanFeatureComponent (atomOwner ⟨6152,by decide⟩) 130 (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) (⟨85213,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6152_0_0v (by simp) n6152_0_0t5
private theorem n6152_0_0j6 : SpanFeatureComponent (atomOwner ⟨6152,by decide⟩) 130 (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) (⟨85213,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6152_0_0v (fun _ => activeSpan130) n6152_0_0t6
private theorem n6152_0_0j7 : SpanFeatureComponent (atomOwner ⟨6152,by decide⟩) 130 (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) (⟨85213,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6152_0_0v (by simp) n6152_0_0t7
private theorem n6152_0_0j8 : SpanFeatureComponent (atomOwner ⟨6152,by decide⟩) 130 (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) (⟨85213,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6152_0_0v (by simp) n6152_0_0t8
private theorem n6152_0_0j9 : SpanFeatureComponent (atomOwner ⟨6152,by decide⟩) 130 (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) (⟨85213,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6152_0_0v (by simp) n6152_0_0t9
private theorem n6152_0_0j4 : SpanFeatureComponent (atomOwner ⟨6152,by decide⟩) 130 (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) (⟨85213,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6152_valid endpointValue6153_valid endpointPass6152_4
private theorem n6152_0_0j10 : SpanFeatureComponent (atomOwner ⟨6152,by decide⟩) 130 (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) (⟨85213,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6152_valid endpointValue6153_valid endpointPass6152_10
theorem atomReplay6152 : Numerics.SpanFeatureBounds (atomOwner ⟨6152,by decide⟩) (atomSpan ⟨6152,by decide⟩) (atomLeft ⟨6152,by decide⟩) (atomRight ⟨6152,by decide⟩) := by
  have hs : atomSpan ⟨6152,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6152,by decide⟩ = (⟨736232897,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6152,by decide⟩ = (⟨85213,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6152_0_0j0
  · exact n6152_0_0j1
  · exact n6152_0_0j2
  · exact n6152_0_0j3
  · exact n6152_0_0j4
  · exact n6152_0_0j5
  · exact n6152_0_0j6
  · exact n6152_0_0j7
  · exact n6152_0_0j8
  · exact n6152_0_0j9
  · exact n6152_0_0j10
private theorem n6153_0_0j0 : SpanFeatureComponent (atomOwner ⟨6153,by decide⟩) 130 (⟨85213,131072,by decide,by decide⟩ : ℚ) (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6153_0_0v (by simp) n6153_0_0t0
private theorem n6153_0_0j1 : SpanFeatureComponent (atomOwner ⟨6153,by decide⟩) 130 (⟨85213,131072,by decide,by decide⟩ : ℚ) (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6153_0_0v (by simp) n6153_0_0t1
private theorem n6153_0_0j2 : SpanFeatureComponent (atomOwner ⟨6153,by decide⟩) 130 (⟨85213,131072,by decide,by decide⟩ : ℚ) (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6153_0_0v (by simp) n6153_0_0t2
private theorem n6153_0_0j3 : SpanFeatureComponent (atomOwner ⟨6153,by decide⟩) 130 (⟨85213,131072,by decide,by decide⟩ : ℚ) (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6153_0_0v (by simp) n6153_0_0t3
private theorem n6153_0_0j5 : SpanFeatureComponent (atomOwner ⟨6153,by decide⟩) 130 (⟨85213,131072,by decide,by decide⟩ : ℚ) (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6153_0_0v (by simp) n6153_0_0t5
private theorem n6153_0_0j6 : SpanFeatureComponent (atomOwner ⟨6153,by decide⟩) 130 (⟨85213,131072,by decide,by decide⟩ : ℚ) (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6153_0_0v (fun _ => activeSpan130) n6153_0_0t6
private theorem n6153_0_0j7 : SpanFeatureComponent (atomOwner ⟨6153,by decide⟩) 130 (⟨85213,131072,by decide,by decide⟩ : ℚ) (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6153_0_0v (by simp) n6153_0_0t7
private theorem n6153_0_0j8 : SpanFeatureComponent (atomOwner ⟨6153,by decide⟩) 130 (⟨85213,131072,by decide,by decide⟩ : ℚ) (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6153_0_0v (by simp) n6153_0_0t8
private theorem n6153_0_0j9 : SpanFeatureComponent (atomOwner ⟨6153,by decide⟩) 130 (⟨85213,131072,by decide,by decide⟩ : ℚ) (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6153_0_0v (by simp) n6153_0_0t9
private theorem n6153_0_0j4 : SpanFeatureComponent (atomOwner ⟨6153,by decide⟩) 130 (⟨85213,131072,by decide,by decide⟩ : ℚ) (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6153_valid endpointValue6154_valid endpointPass6153_4
private theorem n6153_0_0j10 : SpanFeatureComponent (atomOwner ⟨6153,by decide⟩) 130 (⟨85213,131072,by decide,by decide⟩ : ℚ) (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6153_valid endpointValue6154_valid endpointPass6153_10
theorem atomReplay6153 : Numerics.SpanFeatureBounds (atomOwner ⟨6153,by decide⟩) (atomSpan ⟨6153,by decide⟩) (atomLeft ⟨6153,by decide⟩) (atomRight ⟨6153,by decide⟩) := by
  have hs : atomSpan ⟨6153,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6153,by decide⟩ = (⟨85213,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6153,by decide⟩ = (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6153_0_0j0
  · exact n6153_0_0j1
  · exact n6153_0_0j2
  · exact n6153_0_0j3
  · exact n6153_0_0j4
  · exact n6153_0_0j5
  · exact n6153_0_0j6
  · exact n6153_0_0j7
  · exact n6153_0_0j8
  · exact n6153_0_0j9
  · exact n6153_0_0j10
private theorem n6154_0_0j0 : SpanFeatureComponent (atomOwner ⟨6154,by decide⟩) 130 (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) (⟨460159829,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6154_0_0v (by simp) n6154_0_0t0
private theorem n6154_0_0j1 : SpanFeatureComponent (atomOwner ⟨6154,by decide⟩) 130 (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) (⟨460159829,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6154_0_0v (by simp) n6154_0_0t1
private theorem n6154_0_0j2 : SpanFeatureComponent (atomOwner ⟨6154,by decide⟩) 130 (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) (⟨460159829,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6154_0_0v (by simp) n6154_0_0t2
private theorem n6154_0_0j3 : SpanFeatureComponent (atomOwner ⟨6154,by decide⟩) 130 (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) (⟨460159829,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6154_0_0v (by simp) n6154_0_0t3
private theorem n6154_0_0j5 : SpanFeatureComponent (atomOwner ⟨6154,by decide⟩) 130 (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) (⟨460159829,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6154_0_0v (by simp) n6154_0_0t5
private theorem n6154_0_0j6 : SpanFeatureComponent (atomOwner ⟨6154,by decide⟩) 130 (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) (⟨460159829,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6154_0_0v (fun _ => activeSpan130) n6154_0_0t6
private theorem n6154_0_0j7 : SpanFeatureComponent (atomOwner ⟨6154,by decide⟩) 130 (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) (⟨460159829,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6154_0_0v (by simp) n6154_0_0t7
private theorem n6154_0_0j8 : SpanFeatureComponent (atomOwner ⟨6154,by decide⟩) 130 (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) (⟨460159829,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6154_0_0v (by simp) n6154_0_0t8
private theorem n6154_0_0j9 : SpanFeatureComponent (atomOwner ⟨6154,by decide⟩) 130 (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) (⟨460159829,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6154_0_0v (by simp) n6154_0_0t9
private theorem n6154_0_0j4 : SpanFeatureComponent (atomOwner ⟨6154,by decide⟩) 130 (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) (⟨460159829,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6154_valid endpointValue6155_valid endpointPass6154_4
private theorem n6154_0_0j10 : SpanFeatureComponent (atomOwner ⟨6154,by decide⟩) 130 (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) (⟨460159829,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6154_valid endpointValue6155_valid endpointPass6154_10
theorem atomReplay6154 : Numerics.SpanFeatureBounds (atomOwner ⟨6154,by decide⟩) (atomSpan ⟨6154,by decide⟩) (atomLeft ⟨6154,by decide⟩) (atomRight ⟨6154,by decide⟩) := by
  have hs : atomSpan ⟨6154,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6154,by decide⟩ = (⟨3681239651,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6154,by decide⟩ = (⟨460159829,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6154_0_0j0
  · exact n6154_0_0j1
  · exact n6154_0_0j2
  · exact n6154_0_0j3
  · exact n6154_0_0j4
  · exact n6154_0_0j5
  · exact n6154_0_0j6
  · exact n6154_0_0j7
  · exact n6154_0_0j8
  · exact n6154_0_0j9
  · exact n6154_0_0j10
private theorem n6155_0_0j0 : SpanFeatureComponent (atomOwner ⟨6155,by decide⟩) 130 (⟨460159829,707788800,by decide,by decide⟩ : ℚ) (⟨136345131,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6155_0_0v (by simp) n6155_0_0t0
private theorem n6155_0_0j1 : SpanFeatureComponent (atomOwner ⟨6155,by decide⟩) 130 (⟨460159829,707788800,by decide,by decide⟩ : ℚ) (⟨136345131,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6155_0_0v (by simp) n6155_0_0t1
private theorem n6155_0_0j2 : SpanFeatureComponent (atomOwner ⟨6155,by decide⟩) 130 (⟨460159829,707788800,by decide,by decide⟩ : ℚ) (⟨136345131,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6155_0_0v (by simp) n6155_0_0t2
private theorem n6155_0_0j3 : SpanFeatureComponent (atomOwner ⟨6155,by decide⟩) 130 (⟨460159829,707788800,by decide,by decide⟩ : ℚ) (⟨136345131,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6155_0_0v (by simp) n6155_0_0t3
private theorem n6155_0_0j5 : SpanFeatureComponent (atomOwner ⟨6155,by decide⟩) 130 (⟨460159829,707788800,by decide,by decide⟩ : ℚ) (⟨136345131,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6155_0_0v (by simp) n6155_0_0t5
private theorem n6155_0_0j6 : SpanFeatureComponent (atomOwner ⟨6155,by decide⟩) 130 (⟨460159829,707788800,by decide,by decide⟩ : ℚ) (⟨136345131,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6155_0_0v (fun _ => activeSpan130) n6155_0_0t6
private theorem n6155_0_0j7 : SpanFeatureComponent (atomOwner ⟨6155,by decide⟩) 130 (⟨460159829,707788800,by decide,by decide⟩ : ℚ) (⟨136345131,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6155_0_0v (by simp) n6155_0_0t7
private theorem n6155_0_0j8 : SpanFeatureComponent (atomOwner ⟨6155,by decide⟩) 130 (⟨460159829,707788800,by decide,by decide⟩ : ℚ) (⟨136345131,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6155_0_0v (by simp) n6155_0_0t8
private theorem n6155_0_0j9 : SpanFeatureComponent (atomOwner ⟨6155,by decide⟩) 130 (⟨460159829,707788800,by decide,by decide⟩ : ℚ) (⟨136345131,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6155_0_0v (by simp) n6155_0_0t9
private theorem n6155_0_0j4 : SpanFeatureComponent (atomOwner ⟨6155,by decide⟩) 130 (⟨460159829,707788800,by decide,by decide⟩ : ℚ) (⟨136345131,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6155_valid endpointValue6156_valid endpointPass6155_4
private theorem n6155_0_0j10 : SpanFeatureComponent (atomOwner ⟨6155,by decide⟩) 130 (⟨460159829,707788800,by decide,by decide⟩ : ℚ) (⟨136345131,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6155_valid endpointValue6156_valid endpointPass6155_10
theorem atomReplay6155 : Numerics.SpanFeatureBounds (atomOwner ⟨6155,by decide⟩) (atomSpan ⟨6155,by decide⟩) (atomLeft ⟨6155,by decide⟩) (atomRight ⟨6155,by decide⟩) := by
  have hs : atomSpan ⟨6155,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6155,by decide⟩ = (⟨460159829,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6155,by decide⟩ = (⟨136345131,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6155_0_0j0
  · exact n6155_0_0j1
  · exact n6155_0_0j2
  · exact n6155_0_0j3
  · exact n6155_0_0j4
  · exact n6155_0_0j5
  · exact n6155_0_0j6
  · exact n6155_0_0j7
  · exact n6155_0_0j8
  · exact n6155_0_0j9
  · exact n6155_0_0j10
private theorem n6156_0_0j0 : SpanFeatureComponent (atomOwner ⟨6156,by decide⟩) 130 (⟨136345131,209715200,by decide,by decide⟩ : ℚ) (⟨1438031,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6156_0_0v (by simp) n6156_0_0t0
private theorem n6156_0_0j1 : SpanFeatureComponent (atomOwner ⟨6156,by decide⟩) 130 (⟨136345131,209715200,by decide,by decide⟩ : ℚ) (⟨1438031,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6156_0_0v (by simp) n6156_0_0t1
private theorem n6156_0_0j2 : SpanFeatureComponent (atomOwner ⟨6156,by decide⟩) 130 (⟨136345131,209715200,by decide,by decide⟩ : ℚ) (⟨1438031,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6156_0_0v (by simp) n6156_0_0t2
private theorem n6156_0_0j3 : SpanFeatureComponent (atomOwner ⟨6156,by decide⟩) 130 (⟨136345131,209715200,by decide,by decide⟩ : ℚ) (⟨1438031,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6156_0_0v (by simp) n6156_0_0t3
private theorem n6156_0_0j5 : SpanFeatureComponent (atomOwner ⟨6156,by decide⟩) 130 (⟨136345131,209715200,by decide,by decide⟩ : ℚ) (⟨1438031,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6156_0_0v (by simp) n6156_0_0t5
private theorem n6156_0_0j6 : SpanFeatureComponent (atomOwner ⟨6156,by decide⟩) 130 (⟨136345131,209715200,by decide,by decide⟩ : ℚ) (⟨1438031,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6156_0_0v (fun _ => activeSpan130) n6156_0_0t6
private theorem n6156_0_0j7 : SpanFeatureComponent (atomOwner ⟨6156,by decide⟩) 130 (⟨136345131,209715200,by decide,by decide⟩ : ℚ) (⟨1438031,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6156_0_0v (by simp) n6156_0_0t7
private theorem n6156_0_0j8 : SpanFeatureComponent (atomOwner ⟨6156,by decide⟩) 130 (⟨136345131,209715200,by decide,by decide⟩ : ℚ) (⟨1438031,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6156_0_0v (by simp) n6156_0_0t8
private theorem n6156_0_0j9 : SpanFeatureComponent (atomOwner ⟨6156,by decide⟩) 130 (⟨136345131,209715200,by decide,by decide⟩ : ℚ) (⟨1438031,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6156_0_0v (by simp) n6156_0_0t9
private theorem n6156_0_0j4 : SpanFeatureComponent (atomOwner ⟨6156,by decide⟩) 130 (⟨136345131,209715200,by decide,by decide⟩ : ℚ) (⟨1438031,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6156_valid endpointValue6157_valid endpointPass6156_4
private theorem n6156_0_0j10 : SpanFeatureComponent (atomOwner ⟨6156,by decide⟩) 130 (⟨136345131,209715200,by decide,by decide⟩ : ℚ) (⟨1438031,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6156_valid endpointValue6157_valid endpointPass6156_10
theorem atomReplay6156 : Numerics.SpanFeatureBounds (atomOwner ⟨6156,by decide⟩) (atomSpan ⟨6156,by decide⟩) (atomLeft ⟨6156,by decide⟩) (atomRight ⟨6156,by decide⟩) := by
  have hs : atomSpan ⟨6156,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6156,by decide⟩ = (⟨136345131,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6156,by decide⟩ = (⟨1438031,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6156_0_0j0
  · exact n6156_0_0j1
  · exact n6156_0_0j2
  · exact n6156_0_0j3
  · exact n6156_0_0j4
  · exact n6156_0_0j5
  · exact n6156_0_0j6
  · exact n6156_0_0j7
  · exact n6156_0_0j8
  · exact n6156_0_0j9
  · exact n6156_0_0j10
private theorem n6157_0_0j0 : SpanFeatureComponent (atomOwner ⟨6157,by decide⟩) 130 (⟨1438031,2211840,by decide,by decide⟩ : ℚ) (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6157_0_0v (by simp) n6157_0_0t0
private theorem n6157_0_0j1 : SpanFeatureComponent (atomOwner ⟨6157,by decide⟩) 130 (⟨1438031,2211840,by decide,by decide⟩ : ℚ) (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6157_0_0v (by simp) n6157_0_0t1
private theorem n6157_0_0j2 : SpanFeatureComponent (atomOwner ⟨6157,by decide⟩) 130 (⟨1438031,2211840,by decide,by decide⟩ : ℚ) (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6157_0_0v (by simp) n6157_0_0t2
private theorem n6157_0_0j3 : SpanFeatureComponent (atomOwner ⟨6157,by decide⟩) 130 (⟨1438031,2211840,by decide,by decide⟩ : ℚ) (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6157_0_0v (by simp) n6157_0_0t3
private theorem n6157_0_0j5 : SpanFeatureComponent (atomOwner ⟨6157,by decide⟩) 130 (⟨1438031,2211840,by decide,by decide⟩ : ℚ) (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6157_0_0v (by simp) n6157_0_0t5
private theorem n6157_0_0j6 : SpanFeatureComponent (atomOwner ⟨6157,by decide⟩) 130 (⟨1438031,2211840,by decide,by decide⟩ : ℚ) (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6157_0_0v (fun _ => activeSpan130) n6157_0_0t6
private theorem n6157_0_0j7 : SpanFeatureComponent (atomOwner ⟨6157,by decide⟩) 130 (⟨1438031,2211840,by decide,by decide⟩ : ℚ) (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6157_0_0v (by simp) n6157_0_0t7
private theorem n6157_0_0j8 : SpanFeatureComponent (atomOwner ⟨6157,by decide⟩) 130 (⟨1438031,2211840,by decide,by decide⟩ : ℚ) (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6157_0_0v (by simp) n6157_0_0t8
private theorem n6157_0_0j9 : SpanFeatureComponent (atomOwner ⟨6157,by decide⟩) 130 (⟨1438031,2211840,by decide,by decide⟩ : ℚ) (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6157_0_0v (by simp) n6157_0_0t9
private theorem n6157_0_0j4 : SpanFeatureComponent (atomOwner ⟨6157,by decide⟩) 130 (⟨1438031,2211840,by decide,by decide⟩ : ℚ) (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6157_valid endpointValue6158_valid endpointPass6157_4
private theorem n6157_0_0j10 : SpanFeatureComponent (atomOwner ⟨6157,by decide⟩) 130 (⟨1438031,2211840,by decide,by decide⟩ : ℚ) (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6157_valid endpointValue6158_valid endpointPass6157_10
theorem atomReplay6157 : Numerics.SpanFeatureBounds (atomOwner ⟨6157,by decide⟩) (atomSpan ⟨6157,by decide⟩) (atomLeft ⟨6157,by decide⟩) (atomRight ⟨6157,by decide⟩) := by
  have hs : atomSpan ⟨6157,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6157,by decide⟩ = (⟨1438031,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6157,by decide⟩ = (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6157_0_0j0
  · exact n6157_0_0j1
  · exact n6157_0_0j2
  · exact n6157_0_0j3
  · exact n6157_0_0j4
  · exact n6157_0_0j5
  · exact n6157_0_0j6
  · exact n6157_0_0j7
  · exact n6157_0_0j8
  · exact n6157_0_0j9
  · exact n6157_0_0j10
private theorem n6158_0_0j0 : SpanFeatureComponent (atomOwner ⟨6158,by decide⟩) 130 (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) (⟨17043721,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6158_0_0v (by simp) n6158_0_0t0
private theorem n6158_0_0j1 : SpanFeatureComponent (atomOwner ⟨6158,by decide⟩) 130 (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) (⟨17043721,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6158_0_0v (by simp) n6158_0_0t1
private theorem n6158_0_0j2 : SpanFeatureComponent (atomOwner ⟨6158,by decide⟩) 130 (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) (⟨17043721,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6158_0_0v (by simp) n6158_0_0t2
private theorem n6158_0_0j3 : SpanFeatureComponent (atomOwner ⟨6158,by decide⟩) 130 (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) (⟨17043721,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6158_0_0v (by simp) n6158_0_0t3
private theorem n6158_0_0j5 : SpanFeatureComponent (atomOwner ⟨6158,by decide⟩) 130 (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) (⟨17043721,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6158_0_0v (by simp) n6158_0_0t5
private theorem n6158_0_0j6 : SpanFeatureComponent (atomOwner ⟨6158,by decide⟩) 130 (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) (⟨17043721,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6158_0_0v (fun _ => activeSpan130) n6158_0_0t6
private theorem n6158_0_0j7 : SpanFeatureComponent (atomOwner ⟨6158,by decide⟩) 130 (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) (⟨17043721,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6158_0_0v (by simp) n6158_0_0t7
private theorem n6158_0_0j8 : SpanFeatureComponent (atomOwner ⟨6158,by decide⟩) 130 (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) (⟨17043721,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6158_0_0v (by simp) n6158_0_0t8
private theorem n6158_0_0j9 : SpanFeatureComponent (atomOwner ⟨6158,by decide⟩) 130 (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) (⟨17043721,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6158_0_0v (by simp) n6158_0_0t9
private theorem n6158_0_0j4 : SpanFeatureComponent (atomOwner ⟨6158,by decide⟩) 130 (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) (⟨17043721,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6158_valid endpointValue6159_valid endpointPass6158_4
private theorem n6158_0_0j10 : SpanFeatureComponent (atomOwner ⟨6158,by decide⟩) 130 (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) (⟨17043721,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6158_valid endpointValue6159_valid endpointPass6158_10
theorem atomReplay6158 : Numerics.SpanFeatureBounds (atomOwner ⟨6158,by decide⟩) (atomSpan ⟨6158,by decide⟩) (atomLeft ⟨6158,by decide⟩) (atomRight ⟨6158,by decide⟩) := by
  have hs : atomSpan ⟨6158,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6158,by decide⟩ = (⟨736280219,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6158,by decide⟩ = (⟨17043721,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6158_0_0j0
  · exact n6158_0_0j1
  · exact n6158_0_0j2
  · exact n6158_0_0j3
  · exact n6158_0_0j4
  · exact n6158_0_0j5
  · exact n6158_0_0j6
  · exact n6158_0_0j7
  · exact n6158_0_0j8
  · exact n6158_0_0j9
  · exact n6158_0_0j10
private theorem n6159_0_0j0 : SpanFeatureComponent (atomOwner ⟨6159,by decide⟩) 130 (⟨17043721,26214400,by decide,by decide⟩ : ℚ) (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6159_0_0v (by simp) n6159_0_0t0
private theorem n6159_0_0j1 : SpanFeatureComponent (atomOwner ⟨6159,by decide⟩) 130 (⟨17043721,26214400,by decide,by decide⟩ : ℚ) (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6159_0_0v (by simp) n6159_0_0t1
private theorem n6159_0_0j2 : SpanFeatureComponent (atomOwner ⟨6159,by decide⟩) 130 (⟨17043721,26214400,by decide,by decide⟩ : ℚ) (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6159_0_0v (by simp) n6159_0_0t2
private theorem n6159_0_0j3 : SpanFeatureComponent (atomOwner ⟨6159,by decide⟩) 130 (⟨17043721,26214400,by decide,by decide⟩ : ℚ) (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6159_0_0v (by simp) n6159_0_0t3
private theorem n6159_0_0j5 : SpanFeatureComponent (atomOwner ⟨6159,by decide⟩) 130 (⟨17043721,26214400,by decide,by decide⟩ : ℚ) (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6159_0_0v (by simp) n6159_0_0t5
private theorem n6159_0_0j6 : SpanFeatureComponent (atomOwner ⟨6159,by decide⟩) 130 (⟨17043721,26214400,by decide,by decide⟩ : ℚ) (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6159_0_0v (fun _ => activeSpan130) n6159_0_0t6
private theorem n6159_0_0j7 : SpanFeatureComponent (atomOwner ⟨6159,by decide⟩) 130 (⟨17043721,26214400,by decide,by decide⟩ : ℚ) (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6159_0_0v (by simp) n6159_0_0t7
private theorem n6159_0_0j8 : SpanFeatureComponent (atomOwner ⟨6159,by decide⟩) 130 (⟨17043721,26214400,by decide,by decide⟩ : ℚ) (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6159_0_0v (by simp) n6159_0_0t8
private theorem n6159_0_0j9 : SpanFeatureComponent (atomOwner ⟨6159,by decide⟩) 130 (⟨17043721,26214400,by decide,by decide⟩ : ℚ) (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6159_0_0v (by simp) n6159_0_0t9
private theorem n6159_0_0j4 : SpanFeatureComponent (atomOwner ⟨6159,by decide⟩) 130 (⟨17043721,26214400,by decide,by decide⟩ : ℚ) (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6159_valid endpointValue6160_valid endpointPass6159_4
private theorem n6159_0_0j10 : SpanFeatureComponent (atomOwner ⟨6159,by decide⟩) 130 (⟨17043721,26214400,by decide,by decide⟩ : ℚ) (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6159_valid endpointValue6160_valid endpointPass6159_10
theorem atomReplay6159 : Numerics.SpanFeatureBounds (atomOwner ⟨6159,by decide⟩) (atomSpan ⟨6159,by decide⟩) (atomLeft ⟨6159,by decide⟩) (atomRight ⟨6159,by decide⟩) := by
  have hs : atomSpan ⟨6159,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6159,by decide⟩ = (⟨17043721,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6159,by decide⟩ = (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6159_0_0j0
  · exact n6159_0_0j1
  · exact n6159_0_0j2
  · exact n6159_0_0j3
  · exact n6159_0_0j4
  · exact n6159_0_0j5
  · exact n6159_0_0j6
  · exact n6159_0_0j7
  · exact n6159_0_0j8
  · exact n6159_0_0j9
  · exact n6159_0_0j10
private theorem n6160_0_0j0 : SpanFeatureComponent (atomOwner ⟨6160,by decide⟩) 130 (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) (⟨57523933,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6160_0_0v (by simp) n6160_0_0t0
private theorem n6160_0_0j1 : SpanFeatureComponent (atomOwner ⟨6160,by decide⟩) 130 (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) (⟨57523933,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6160_0_0v (by simp) n6160_0_0t1
private theorem n6160_0_0j2 : SpanFeatureComponent (atomOwner ⟨6160,by decide⟩) 130 (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) (⟨57523933,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6160_0_0v (by simp) n6160_0_0t2
private theorem n6160_0_0j3 : SpanFeatureComponent (atomOwner ⟨6160,by decide⟩) 130 (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) (⟨57523933,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6160_0_0v (by simp) n6160_0_0t3
private theorem n6160_0_0j5 : SpanFeatureComponent (atomOwner ⟨6160,by decide⟩) 130 (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) (⟨57523933,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6160_0_0v (by simp) n6160_0_0t5
private theorem n6160_0_0j6 : SpanFeatureComponent (atomOwner ⟨6160,by decide⟩) 130 (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) (⟨57523933,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6160_0_0v (fun _ => activeSpan130) n6160_0_0t6
private theorem n6160_0_0j7 : SpanFeatureComponent (atomOwner ⟨6160,by decide⟩) 130 (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) (⟨57523933,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6160_0_0v (by simp) n6160_0_0t7
private theorem n6160_0_0j8 : SpanFeatureComponent (atomOwner ⟨6160,by decide⟩) 130 (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) (⟨57523933,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6160_0_0v (by simp) n6160_0_0t8
private theorem n6160_0_0j9 : SpanFeatureComponent (atomOwner ⟨6160,by decide⟩) 130 (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) (⟨57523933,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6160_0_0v (by simp) n6160_0_0t9
private theorem n6160_0_0j4 : SpanFeatureComponent (atomOwner ⟨6160,by decide⟩) 130 (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) (⟨57523933,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6160_valid endpointValue6161_valid endpointPass6160_4
private theorem n6160_0_0j10 : SpanFeatureComponent (atomOwner ⟨6160,by decide⟩) 130 (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) (⟨57523933,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6160_valid endpointValue6161_valid endpointPass6160_10
theorem atomReplay6160 : Numerics.SpanFeatureBounds (atomOwner ⟨6160,by decide⟩) (atomSpan ⟨6160,by decide⟩) (atomLeft ⟨6160,by decide⟩) (atomRight ⟨6160,by decide⟩) := by
  have hs : atomSpan ⟨6160,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6160,by decide⟩ = (⟨3681487277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6160,by decide⟩ = (⟨57523933,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6160_0_0j0
  · exact n6160_0_0j1
  · exact n6160_0_0j2
  · exact n6160_0_0j3
  · exact n6160_0_0j4
  · exact n6160_0_0j5
  · exact n6160_0_0j6
  · exact n6160_0_0j7
  · exact n6160_0_0j8
  · exact n6160_0_0j9
  · exact n6160_0_0j10
private theorem n6161_0_0j0 : SpanFeatureComponent (atomOwner ⟨6161,by decide⟩) 130 (⟨57523933,88473600,by decide,by decide⟩ : ℚ) (⟨27270941,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6161_0_0v (by simp) n6161_0_0t0
private theorem n6161_0_0j1 : SpanFeatureComponent (atomOwner ⟨6161,by decide⟩) 130 (⟨57523933,88473600,by decide,by decide⟩ : ℚ) (⟨27270941,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6161_0_0v (by simp) n6161_0_0t1
private theorem n6161_0_0j2 : SpanFeatureComponent (atomOwner ⟨6161,by decide⟩) 130 (⟨57523933,88473600,by decide,by decide⟩ : ℚ) (⟨27270941,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6161_0_0v (by simp) n6161_0_0t2
private theorem n6161_0_0j3 : SpanFeatureComponent (atomOwner ⟨6161,by decide⟩) 130 (⟨57523933,88473600,by decide,by decide⟩ : ℚ) (⟨27270941,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6161_0_0v (by simp) n6161_0_0t3
private theorem n6161_0_0j5 : SpanFeatureComponent (atomOwner ⟨6161,by decide⟩) 130 (⟨57523933,88473600,by decide,by decide⟩ : ℚ) (⟨27270941,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6161_0_0v (by simp) n6161_0_0t5
private theorem n6161_0_0j6 : SpanFeatureComponent (atomOwner ⟨6161,by decide⟩) 130 (⟨57523933,88473600,by decide,by decide⟩ : ℚ) (⟨27270941,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6161_0_0v (fun _ => activeSpan130) n6161_0_0t6
private theorem n6161_0_0j7 : SpanFeatureComponent (atomOwner ⟨6161,by decide⟩) 130 (⟨57523933,88473600,by decide,by decide⟩ : ℚ) (⟨27270941,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6161_0_0v (by simp) n6161_0_0t7
private theorem n6161_0_0j8 : SpanFeatureComponent (atomOwner ⟨6161,by decide⟩) 130 (⟨57523933,88473600,by decide,by decide⟩ : ℚ) (⟨27270941,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6161_0_0v (by simp) n6161_0_0t8
private theorem n6161_0_0j9 : SpanFeatureComponent (atomOwner ⟨6161,by decide⟩) 130 (⟨57523933,88473600,by decide,by decide⟩ : ℚ) (⟨27270941,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6161_0_0v (by simp) n6161_0_0t9
private theorem n6161_0_0j4 : SpanFeatureComponent (atomOwner ⟨6161,by decide⟩) 130 (⟨57523933,88473600,by decide,by decide⟩ : ℚ) (⟨27270941,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6161_valid endpointValue6162_valid endpointPass6161_4
private theorem n6161_0_0j10 : SpanFeatureComponent (atomOwner ⟨6161,by decide⟩) 130 (⟨57523933,88473600,by decide,by decide⟩ : ℚ) (⟨27270941,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6161_valid endpointValue6162_valid endpointPass6161_10
theorem atomReplay6161 : Numerics.SpanFeatureBounds (atomOwner ⟨6161,by decide⟩) (atomSpan ⟨6161,by decide⟩) (atomLeft ⟨6161,by decide⟩) (atomRight ⟨6161,by decide⟩) := by
  have hs : atomSpan ⟨6161,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6161,by decide⟩ = (⟨57523933,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6161,by decide⟩ = (⟨27270941,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6161_0_0j0
  · exact n6161_0_0j1
  · exact n6161_0_0j2
  · exact n6161_0_0j3
  · exact n6161_0_0j4
  · exact n6161_0_0j5
  · exact n6161_0_0j6
  · exact n6161_0_0j7
  · exact n6161_0_0j8
  · exact n6161_0_0j9
  · exact n6161_0_0j10
private theorem n6162_0_0j0 : SpanFeatureComponent (atomOwner ⟨6162,by decide⟩) 130 (⟨27270941,41943040,by decide,by decide⟩ : ℚ) (⟨92040581,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6162_0_0v (by simp) n6162_0_0t0
private theorem n6162_0_0j1 : SpanFeatureComponent (atomOwner ⟨6162,by decide⟩) 130 (⟨27270941,41943040,by decide,by decide⟩ : ℚ) (⟨92040581,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6162_0_0v (by simp) n6162_0_0t1
private theorem n6162_0_0j2 : SpanFeatureComponent (atomOwner ⟨6162,by decide⟩) 130 (⟨27270941,41943040,by decide,by decide⟩ : ℚ) (⟨92040581,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6162_0_0v (by simp) n6162_0_0t2
private theorem n6162_0_0j3 : SpanFeatureComponent (atomOwner ⟨6162,by decide⟩) 130 (⟨27270941,41943040,by decide,by decide⟩ : ℚ) (⟨92040581,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6162_0_0v (by simp) n6162_0_0t3
private theorem n6162_0_0j5 : SpanFeatureComponent (atomOwner ⟨6162,by decide⟩) 130 (⟨27270941,41943040,by decide,by decide⟩ : ℚ) (⟨92040581,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6162_0_0v (by simp) n6162_0_0t5
private theorem n6162_0_0j6 : SpanFeatureComponent (atomOwner ⟨6162,by decide⟩) 130 (⟨27270941,41943040,by decide,by decide⟩ : ℚ) (⟨92040581,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6162_0_0v (fun _ => activeSpan130) n6162_0_0t6
private theorem n6162_0_0j7 : SpanFeatureComponent (atomOwner ⟨6162,by decide⟩) 130 (⟨27270941,41943040,by decide,by decide⟩ : ℚ) (⟨92040581,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6162_0_0v (by simp) n6162_0_0t7
private theorem n6162_0_0j8 : SpanFeatureComponent (atomOwner ⟨6162,by decide⟩) 130 (⟨27270941,41943040,by decide,by decide⟩ : ℚ) (⟨92040581,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6162_0_0v (by simp) n6162_0_0t8
private theorem n6162_0_0j9 : SpanFeatureComponent (atomOwner ⟨6162,by decide⟩) 130 (⟨27270941,41943040,by decide,by decide⟩ : ℚ) (⟨92040581,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6162_0_0v (by simp) n6162_0_0t9
private theorem n6162_0_0j4 : SpanFeatureComponent (atomOwner ⟨6162,by decide⟩) 130 (⟨27270941,41943040,by decide,by decide⟩ : ℚ) (⟨92040581,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6162_valid endpointValue6163_valid endpointPass6162_4
private theorem n6162_0_0j10 : SpanFeatureComponent (atomOwner ⟨6162,by decide⟩) 130 (⟨27270941,41943040,by decide,by decide⟩ : ℚ) (⟨92040581,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6162_valid endpointValue6163_valid endpointPass6162_10
theorem atomReplay6162 : Numerics.SpanFeatureBounds (atomOwner ⟨6162,by decide⟩) (atomSpan ⟨6162,by decide⟩) (atomLeft ⟨6162,by decide⟩) (atomRight ⟨6162,by decide⟩) := by
  have hs : atomSpan ⟨6162,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6162,by decide⟩ = (⟨27270941,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6162,by decide⟩ = (⟨92040581,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6162_0_0j0
  · exact n6162_0_0j1
  · exact n6162_0_0j2
  · exact n6162_0_0j3
  · exact n6162_0_0j4
  · exact n6162_0_0j5
  · exact n6162_0_0j6
  · exact n6162_0_0j7
  · exact n6162_0_0j8
  · exact n6162_0_0j9
  · exact n6162_0_0j10
private theorem n6163_0_0j0 : SpanFeatureComponent (atomOwner ⟨6163,by decide⟩) 130 (⟨92040581,141557760,by decide,by decide⟩ : ℚ) (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6163_0_0v (by simp) n6163_0_0t0
private theorem n6163_0_0j1 : SpanFeatureComponent (atomOwner ⟨6163,by decide⟩) 130 (⟨92040581,141557760,by decide,by decide⟩ : ℚ) (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6163_0_0v (by simp) n6163_0_0t1
private theorem n6163_0_0j2 : SpanFeatureComponent (atomOwner ⟨6163,by decide⟩) 130 (⟨92040581,141557760,by decide,by decide⟩ : ℚ) (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6163_0_0v (by simp) n6163_0_0t2
private theorem n6163_0_0j3 : SpanFeatureComponent (atomOwner ⟨6163,by decide⟩) 130 (⟨92040581,141557760,by decide,by decide⟩ : ℚ) (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6163_0_0v (by simp) n6163_0_0t3
private theorem n6163_0_0j5 : SpanFeatureComponent (atomOwner ⟨6163,by decide⟩) 130 (⟨92040581,141557760,by decide,by decide⟩ : ℚ) (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6163_0_0v (by simp) n6163_0_0t5
private theorem n6163_0_0j6 : SpanFeatureComponent (atomOwner ⟨6163,by decide⟩) 130 (⟨92040581,141557760,by decide,by decide⟩ : ℚ) (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6163_0_0v (fun _ => activeSpan130) n6163_0_0t6
private theorem n6163_0_0j7 : SpanFeatureComponent (atomOwner ⟨6163,by decide⟩) 130 (⟨92040581,141557760,by decide,by decide⟩ : ℚ) (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6163_0_0v (by simp) n6163_0_0t7
private theorem n6163_0_0j8 : SpanFeatureComponent (atomOwner ⟨6163,by decide⟩) 130 (⟨92040581,141557760,by decide,by decide⟩ : ℚ) (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6163_0_0v (by simp) n6163_0_0t8
private theorem n6163_0_0j9 : SpanFeatureComponent (atomOwner ⟨6163,by decide⟩) 130 (⟨92040581,141557760,by decide,by decide⟩ : ℚ) (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6163_0_0v (by simp) n6163_0_0t9
private theorem n6163_0_0j4 : SpanFeatureComponent (atomOwner ⟨6163,by decide⟩) 130 (⟨92040581,141557760,by decide,by decide⟩ : ℚ) (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6163_valid endpointValue6164_valid endpointPass6163_4
private theorem n6163_0_0j10 : SpanFeatureComponent (atomOwner ⟨6163,by decide⟩) 130 (⟨92040581,141557760,by decide,by decide⟩ : ℚ) (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6163_valid endpointValue6164_valid endpointPass6163_10
theorem atomReplay6163 : Numerics.SpanFeatureBounds (atomOwner ⟨6163,by decide⟩) (atomSpan ⟨6163,by decide⟩) (atomLeft ⟨6163,by decide⟩) (atomRight ⟨6163,by decide⟩) := by
  have hs : atomSpan ⟨6163,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6163,by decide⟩ = (⟨92040581,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6163,by decide⟩ = (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6163_0_0j0
  · exact n6163_0_0j1
  · exact n6163_0_0j2
  · exact n6163_0_0j3
  · exact n6163_0_0j4
  · exact n6163_0_0j5
  · exact n6163_0_0j6
  · exact n6163_0_0j7
  · exact n6163_0_0j8
  · exact n6163_0_0j9
  · exact n6163_0_0j10
private theorem n6164_0_0j0 : SpanFeatureComponent (atomOwner ⟨6164,by decide⟩) 130 (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) (⟨33291,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6164_0_0v (by simp) n6164_0_0t0
private theorem n6164_0_0j1 : SpanFeatureComponent (atomOwner ⟨6164,by decide⟩) 130 (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) (⟨33291,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6164_0_0v (by simp) n6164_0_0t1
private theorem n6164_0_0j2 : SpanFeatureComponent (atomOwner ⟨6164,by decide⟩) 130 (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) (⟨33291,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6164_0_0v (by simp) n6164_0_0t2
private theorem n6164_0_0j3 : SpanFeatureComponent (atomOwner ⟨6164,by decide⟩) 130 (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) (⟨33291,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6164_0_0v (by simp) n6164_0_0t3
private theorem n6164_0_0j5 : SpanFeatureComponent (atomOwner ⟨6164,by decide⟩) 130 (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) (⟨33291,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6164_0_0v (by simp) n6164_0_0t5
private theorem n6164_0_0j6 : SpanFeatureComponent (atomOwner ⟨6164,by decide⟩) 130 (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) (⟨33291,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6164_0_0v (fun _ => activeSpan130) n6164_0_0t6
private theorem n6164_0_0j7 : SpanFeatureComponent (atomOwner ⟨6164,by decide⟩) 130 (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) (⟨33291,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6164_0_0v (by simp) n6164_0_0t7
private theorem n6164_0_0j8 : SpanFeatureComponent (atomOwner ⟨6164,by decide⟩) 130 (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) (⟨33291,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6164_0_0v (by simp) n6164_0_0t8
private theorem n6164_0_0j9 : SpanFeatureComponent (atomOwner ⟨6164,by decide⟩) 130 (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) (⟨33291,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6164_0_0v (by simp) n6164_0_0t9
private theorem n6164_0_0j4 : SpanFeatureComponent (atomOwner ⟨6164,by decide⟩) 130 (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) (⟨33291,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6164_valid endpointValue6165_valid endpointPass6164_4
private theorem n6164_0_0j10 : SpanFeatureComponent (atomOwner ⟨6164,by decide⟩) 130 (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) (⟨33291,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6164_valid endpointValue6165_valid endpointPass6164_10
theorem atomReplay6164 : Numerics.SpanFeatureBounds (atomOwner ⟨6164,by decide⟩) (atomSpan ⟨6164,by decide⟩) (atomLeft ⟨6164,by decide⟩) (atomRight ⟨6164,by decide⟩) := by
  have hs : atomSpan ⟨6164,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6164,by decide⟩ = (⟨3681670321,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6164,by decide⟩ = (⟨33291,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6164_0_0j0
  · exact n6164_0_0j1
  · exact n6164_0_0j2
  · exact n6164_0_0j3
  · exact n6164_0_0j4
  · exact n6164_0_0j5
  · exact n6164_0_0j6
  · exact n6164_0_0j7
  · exact n6164_0_0j8
  · exact n6164_0_0j9
  · exact n6164_0_0j10
private theorem n6165_0_0j0 : SpanFeatureComponent (atomOwner ⟨6165,by decide⟩) 130 (⟨33291,51200,by decide,by decide⟩ : ℚ) (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6165_0_0v (by simp) n6165_0_0t0
private theorem n6165_0_0j1 : SpanFeatureComponent (atomOwner ⟨6165,by decide⟩) 130 (⟨33291,51200,by decide,by decide⟩ : ℚ) (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6165_0_0v (by simp) n6165_0_0t1
private theorem n6165_0_0j2 : SpanFeatureComponent (atomOwner ⟨6165,by decide⟩) 130 (⟨33291,51200,by decide,by decide⟩ : ℚ) (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6165_0_0v (by simp) n6165_0_0t2
private theorem n6165_0_0j3 : SpanFeatureComponent (atomOwner ⟨6165,by decide⟩) 130 (⟨33291,51200,by decide,by decide⟩ : ℚ) (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6165_0_0v (by simp) n6165_0_0t3
private theorem n6165_0_0j5 : SpanFeatureComponent (atomOwner ⟨6165,by decide⟩) 130 (⟨33291,51200,by decide,by decide⟩ : ℚ) (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6165_0_0v (by simp) n6165_0_0t5
private theorem n6165_0_0j6 : SpanFeatureComponent (atomOwner ⟨6165,by decide⟩) 130 (⟨33291,51200,by decide,by decide⟩ : ℚ) (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6165_0_0v (fun _ => activeSpan130) n6165_0_0t6
private theorem n6165_0_0j7 : SpanFeatureComponent (atomOwner ⟨6165,by decide⟩) 130 (⟨33291,51200,by decide,by decide⟩ : ℚ) (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6165_0_0v (by simp) n6165_0_0t7
private theorem n6165_0_0j8 : SpanFeatureComponent (atomOwner ⟨6165,by decide⟩) 130 (⟨33291,51200,by decide,by decide⟩ : ℚ) (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6165_0_0v (by simp) n6165_0_0t8
private theorem n6165_0_0j9 : SpanFeatureComponent (atomOwner ⟨6165,by decide⟩) 130 (⟨33291,51200,by decide,by decide⟩ : ℚ) (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6165_0_0v (by simp) n6165_0_0t9
private theorem n6165_0_0j4 : SpanFeatureComponent (atomOwner ⟨6165,by decide⟩) 130 (⟨33291,51200,by decide,by decide⟩ : ℚ) (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6165_valid endpointValue6166_valid endpointPass6165_4
private theorem n6165_0_0j10 : SpanFeatureComponent (atomOwner ⟨6165,by decide⟩) 130 (⟨33291,51200,by decide,by decide⟩ : ℚ) (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6165_valid endpointValue6166_valid endpointPass6165_10
theorem atomReplay6165 : Numerics.SpanFeatureBounds (atomOwner ⟨6165,by decide⟩) (atomSpan ⟨6165,by decide⟩) (atomLeft ⟨6165,by decide⟩) (atomRight ⟨6165,by decide⟩) := by
  have hs : atomSpan ⟨6165,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6165,by decide⟩ = (⟨33291,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6165,by decide⟩ = (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6165_0_0j0
  · exact n6165_0_0j1
  · exact n6165_0_0j2
  · exact n6165_0_0j3
  · exact n6165_0_0j4
  · exact n6165_0_0j5
  · exact n6165_0_0j6
  · exact n6165_0_0j7
  · exact n6165_0_0j8
  · exact n6165_0_0j9
  · exact n6165_0_0j10
private theorem n6166_0_0j0 : SpanFeatureComponent (atomOwner ⟨6166,by decide⟩) 130 (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6166_0_0v (by simp) n6166_0_0t0
private theorem n6166_0_0j1 : SpanFeatureComponent (atomOwner ⟨6166,by decide⟩) 130 (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6166_0_0v (by simp) n6166_0_0t1
private theorem n6166_0_0j2 : SpanFeatureComponent (atomOwner ⟨6166,by decide⟩) 130 (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6166_0_0v (by simp) n6166_0_0t2
private theorem n6166_0_0j3 : SpanFeatureComponent (atomOwner ⟨6166,by decide⟩) 130 (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6166_0_0v (by simp) n6166_0_0t3
private theorem n6166_0_0j5 : SpanFeatureComponent (atomOwner ⟨6166,by decide⟩) 130 (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6166_0_0v (by simp) n6166_0_0t5
private theorem n6166_0_0j6 : SpanFeatureComponent (atomOwner ⟨6166,by decide⟩) 130 (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6166_0_0v (fun _ => activeSpan130) n6166_0_0t6
private theorem n6166_0_0j7 : SpanFeatureComponent (atomOwner ⟨6166,by decide⟩) 130 (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6166_0_0v (by simp) n6166_0_0t7
private theorem n6166_0_0j8 : SpanFeatureComponent (atomOwner ⟨6166,by decide⟩) 130 (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6166_0_0v (by simp) n6166_0_0t8
private theorem n6166_0_0j9 : SpanFeatureComponent (atomOwner ⟨6166,by decide⟩) 130 (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6166_0_0v (by simp) n6166_0_0t9
private theorem n6166_0_0j4 : SpanFeatureComponent (atomOwner ⟨6166,by decide⟩) 130 (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6166_valid endpointValue6167_valid endpointPass6166_4
private theorem n6166_0_0j10 : SpanFeatureComponent (atomOwner ⟨6166,by decide⟩) 130 (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6166_valid endpointValue6167_valid endpointPass6166_10
theorem atomReplay6166 : Numerics.SpanFeatureBounds (atomOwner ⟨6166,by decide⟩) (atomSpan ⟨6166,by decide⟩) (atomLeft ⟨6166,by decide⟩) (atomRight ⟨6166,by decide⟩) := by
  have hs : atomSpan ⟨6166,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6166,by decide⟩ = (⟨3681767087,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6166,by decide⟩ = (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6166_0_0j0
  · exact n6166_0_0j1
  · exact n6166_0_0j2
  · exact n6166_0_0j3
  · exact n6166_0_0j4
  · exact n6166_0_0j5
  · exact n6166_0_0j6
  · exact n6166_0_0j7
  · exact n6166_0_0j8
  · exact n6166_0_0j9
  · exact n6166_0_0j10
private theorem n6167_0_0j0 : SpanFeatureComponent (atomOwner ⟨6167,by decide⟩) 130 (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) (⟨92045419,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6167_0_0v (by simp) n6167_0_0t0
private theorem n6167_0_0j1 : SpanFeatureComponent (atomOwner ⟨6167,by decide⟩) 130 (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) (⟨92045419,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6167_0_0v (by simp) n6167_0_0t1
private theorem n6167_0_0j2 : SpanFeatureComponent (atomOwner ⟨6167,by decide⟩) 130 (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) (⟨92045419,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6167_0_0v (by simp) n6167_0_0t2
private theorem n6167_0_0j3 : SpanFeatureComponent (atomOwner ⟨6167,by decide⟩) 130 (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) (⟨92045419,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6167_0_0v (by simp) n6167_0_0t3
private theorem n6167_0_0j5 : SpanFeatureComponent (atomOwner ⟨6167,by decide⟩) 130 (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) (⟨92045419,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6167_0_0v (by simp) n6167_0_0t5
private theorem n6167_0_0j6 : SpanFeatureComponent (atomOwner ⟨6167,by decide⟩) 130 (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) (⟨92045419,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6167_0_0v (fun _ => activeSpan130) n6167_0_0t6
private theorem n6167_0_0j7 : SpanFeatureComponent (atomOwner ⟨6167,by decide⟩) 130 (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) (⟨92045419,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6167_0_0v (by simp) n6167_0_0t7
private theorem n6167_0_0j8 : SpanFeatureComponent (atomOwner ⟨6167,by decide⟩) 130 (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) (⟨92045419,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6167_0_0v (by simp) n6167_0_0t8
private theorem n6167_0_0j9 : SpanFeatureComponent (atomOwner ⟨6167,by decide⟩) 130 (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) (⟨92045419,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6167_0_0v (by simp) n6167_0_0t9
private theorem n6167_0_0j4 : SpanFeatureComponent (atomOwner ⟨6167,by decide⟩) 130 (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) (⟨92045419,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6167_valid endpointValue6168_valid endpointPass6167_4
private theorem n6167_0_0j10 : SpanFeatureComponent (atomOwner ⟨6167,by decide⟩) 130 (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) (⟨92045419,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6167_valid endpointValue6168_valid endpointPass6167_10
theorem atomReplay6167 : Numerics.SpanFeatureBounds (atomOwner ⟨6167,by decide⟩) (atomSpan ⟨6167,by decide⟩) (atomLeft ⟨6167,by decide⟩) (atomRight ⟨6167,by decide⟩) := by
  have hs : atomSpan ⟨6167,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6167,by decide⟩ = (⟨1090901279,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6167,by decide⟩ = (⟨92045419,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6167_0_0j0
  · exact n6167_0_0j1
  · exact n6167_0_0j2
  · exact n6167_0_0j3
  · exact n6167_0_0j4
  · exact n6167_0_0j5
  · exact n6167_0_0j6
  · exact n6167_0_0j7
  · exact n6167_0_0j8
  · exact n6167_0_0j9
  · exact n6167_0_0j10
private theorem n6168_0_0j0 : SpanFeatureComponent (atomOwner ⟨6168,by decide⟩) 130 (⟨92045419,141557760,by decide,by decide⟩ : ℚ) (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6168_0_0v (by simp) n6168_0_0t0
private theorem n6168_0_0j1 : SpanFeatureComponent (atomOwner ⟨6168,by decide⟩) 130 (⟨92045419,141557760,by decide,by decide⟩ : ℚ) (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6168_0_0v (by simp) n6168_0_0t1
private theorem n6168_0_0j2 : SpanFeatureComponent (atomOwner ⟨6168,by decide⟩) 130 (⟨92045419,141557760,by decide,by decide⟩ : ℚ) (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6168_0_0v (by simp) n6168_0_0t2
private theorem n6168_0_0j3 : SpanFeatureComponent (atomOwner ⟨6168,by decide⟩) 130 (⟨92045419,141557760,by decide,by decide⟩ : ℚ) (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6168_0_0v (by simp) n6168_0_0t3
private theorem n6168_0_0j5 : SpanFeatureComponent (atomOwner ⟨6168,by decide⟩) 130 (⟨92045419,141557760,by decide,by decide⟩ : ℚ) (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6168_0_0v (by simp) n6168_0_0t5
private theorem n6168_0_0j6 : SpanFeatureComponent (atomOwner ⟨6168,by decide⟩) 130 (⟨92045419,141557760,by decide,by decide⟩ : ℚ) (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6168_0_0v (fun _ => activeSpan130) n6168_0_0t6
private theorem n6168_0_0j7 : SpanFeatureComponent (atomOwner ⟨6168,by decide⟩) 130 (⟨92045419,141557760,by decide,by decide⟩ : ℚ) (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6168_0_0v (by simp) n6168_0_0t7
private theorem n6168_0_0j8 : SpanFeatureComponent (atomOwner ⟨6168,by decide⟩) 130 (⟨92045419,141557760,by decide,by decide⟩ : ℚ) (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6168_0_0v (by simp) n6168_0_0t8
private theorem n6168_0_0j9 : SpanFeatureComponent (atomOwner ⟨6168,by decide⟩) 130 (⟨92045419,141557760,by decide,by decide⟩ : ℚ) (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6168_0_0v (by simp) n6168_0_0t9
private theorem n6168_0_0j4 : SpanFeatureComponent (atomOwner ⟨6168,by decide⟩) 130 (⟨92045419,141557760,by decide,by decide⟩ : ℚ) (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6168_valid endpointValue6169_valid endpointPass6168_4
private theorem n6168_0_0j10 : SpanFeatureComponent (atomOwner ⟨6168,by decide⟩) 130 (⟨92045419,141557760,by decide,by decide⟩ : ℚ) (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6168_valid endpointValue6169_valid endpointPass6168_10
theorem atomReplay6168 : Numerics.SpanFeatureBounds (atomOwner ⟨6168,by decide⟩) (atomSpan ⟨6168,by decide⟩) (atomLeft ⟨6168,by decide⟩) (atomRight ⟨6168,by decide⟩) := by
  have hs : atomSpan ⟨6168,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6168,by decide⟩ = (⟨92045419,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6168,by decide⟩ = (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6168_0_0j0
  · exact n6168_0_0j1
  · exact n6168_0_0j2
  · exact n6168_0_0j3
  · exact n6168_0_0j4
  · exact n6168_0_0j5
  · exact n6168_0_0j6
  · exact n6168_0_0j7
  · exact n6168_0_0j8
  · exact n6168_0_0j9
  · exact n6168_0_0j10
private theorem n6169_0_0j0 : SpanFeatureComponent (atomOwner ⟨6169,by decide⟩) 130 (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) (⟨27273091,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6169_0_0v (by simp) n6169_0_0t0
private theorem n6169_0_0j1 : SpanFeatureComponent (atomOwner ⟨6169,by decide⟩) 130 (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) (⟨27273091,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6169_0_0v (by simp) n6169_0_0t1
private theorem n6169_0_0j2 : SpanFeatureComponent (atomOwner ⟨6169,by decide⟩) 130 (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) (⟨27273091,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6169_0_0v (by simp) n6169_0_0t2
private theorem n6169_0_0j3 : SpanFeatureComponent (atomOwner ⟨6169,by decide⟩) 130 (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) (⟨27273091,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6169_0_0v (by simp) n6169_0_0t3
private theorem n6169_0_0j5 : SpanFeatureComponent (atomOwner ⟨6169,by decide⟩) 130 (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) (⟨27273091,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6169_0_0v (by simp) n6169_0_0t5
private theorem n6169_0_0j6 : SpanFeatureComponent (atomOwner ⟨6169,by decide⟩) 130 (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) (⟨27273091,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6169_0_0v (fun _ => activeSpan130) n6169_0_0t6
private theorem n6169_0_0j7 : SpanFeatureComponent (atomOwner ⟨6169,by decide⟩) 130 (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) (⟨27273091,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6169_0_0v (by simp) n6169_0_0t7
private theorem n6169_0_0j8 : SpanFeatureComponent (atomOwner ⟨6169,by decide⟩) 130 (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) (⟨27273091,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6169_0_0v (by simp) n6169_0_0t8
private theorem n6169_0_0j9 : SpanFeatureComponent (atomOwner ⟨6169,by decide⟩) 130 (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) (⟨27273091,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6169_0_0v (by simp) n6169_0_0t9
private theorem n6169_0_0j4 : SpanFeatureComponent (atomOwner ⟨6169,by decide⟩) 130 (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) (⟨27273091,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6169_valid endpointValue6170_valid endpointPass6169_4
private theorem n6169_0_0j10 : SpanFeatureComponent (atomOwner ⟨6169,by decide⟩) 130 (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) (⟨27273091,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6169_valid endpointValue6170_valid endpointPass6169_10
theorem atomReplay6169 : Numerics.SpanFeatureBounds (atomOwner ⟨6169,by decide⟩) (atomSpan ⟨6169,by decide⟩) (atomLeft ⟨6169,by decide⟩) (atomRight ⟨6169,by decide⟩) := by
  have hs : atomSpan ⟨6169,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6169,by decide⟩ = (⟨29454735331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6169,by decide⟩ = (⟨27273091,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6169_0_0j0
  · exact n6169_0_0j1
  · exact n6169_0_0j2
  · exact n6169_0_0j3
  · exact n6169_0_0j4
  · exact n6169_0_0j5
  · exact n6169_0_0j6
  · exact n6169_0_0j7
  · exact n6169_0_0j8
  · exact n6169_0_0j9
  · exact n6169_0_0j10
private theorem n6170_0_0j0 : SpanFeatureComponent (atomOwner ⟨6170,by decide⟩) 130 (⟨27273091,41943040,by decide,by decide⟩ : ℚ) (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6170_0_0v (by simp) n6170_0_0t0
private theorem n6170_0_0j1 : SpanFeatureComponent (atomOwner ⟨6170,by decide⟩) 130 (⟨27273091,41943040,by decide,by decide⟩ : ℚ) (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6170_0_0v (by simp) n6170_0_0t1
private theorem n6170_0_0j2 : SpanFeatureComponent (atomOwner ⟨6170,by decide⟩) 130 (⟨27273091,41943040,by decide,by decide⟩ : ℚ) (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6170_0_0v (by simp) n6170_0_0t2
private theorem n6170_0_0j3 : SpanFeatureComponent (atomOwner ⟨6170,by decide⟩) 130 (⟨27273091,41943040,by decide,by decide⟩ : ℚ) (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6170_0_0v (by simp) n6170_0_0t3
private theorem n6170_0_0j5 : SpanFeatureComponent (atomOwner ⟨6170,by decide⟩) 130 (⟨27273091,41943040,by decide,by decide⟩ : ℚ) (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6170_0_0v (by simp) n6170_0_0t5
private theorem n6170_0_0j6 : SpanFeatureComponent (atomOwner ⟨6170,by decide⟩) 130 (⟨27273091,41943040,by decide,by decide⟩ : ℚ) (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6170_0_0v (fun _ => activeSpan130) n6170_0_0t6
private theorem n6170_0_0j7 : SpanFeatureComponent (atomOwner ⟨6170,by decide⟩) 130 (⟨27273091,41943040,by decide,by decide⟩ : ℚ) (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6170_0_0v (by simp) n6170_0_0t7
private theorem n6170_0_0j8 : SpanFeatureComponent (atomOwner ⟨6170,by decide⟩) 130 (⟨27273091,41943040,by decide,by decide⟩ : ℚ) (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6170_0_0v (by simp) n6170_0_0t8
private theorem n6170_0_0j9 : SpanFeatureComponent (atomOwner ⟨6170,by decide⟩) 130 (⟨27273091,41943040,by decide,by decide⟩ : ℚ) (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6170_0_0v (by simp) n6170_0_0t9
private theorem n6170_0_0j4 : SpanFeatureComponent (atomOwner ⟨6170,by decide⟩) 130 (⟨27273091,41943040,by decide,by decide⟩ : ℚ) (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6170_valid endpointValue6171_valid endpointPass6170_4
private theorem n6170_0_0j10 : SpanFeatureComponent (atomOwner ⟨6170,by decide⟩) 130 (⟨27273091,41943040,by decide,by decide⟩ : ℚ) (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6170_valid endpointValue6171_valid endpointPass6170_10
theorem atomReplay6170 : Numerics.SpanFeatureBounds (atomOwner ⟨6170,by decide⟩) (atomSpan ⟨6170,by decide⟩) (atomLeft ⟨6170,by decide⟩) (atomRight ⟨6170,by decide⟩) := by
  have hs : atomSpan ⟨6170,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6170,by decide⟩ = (⟨27273091,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6170,by decide⟩ = (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6170_0_0j0
  · exact n6170_0_0j1
  · exact n6170_0_0j2
  · exact n6170_0_0j3
  · exact n6170_0_0j4
  · exact n6170_0_0j5
  · exact n6170_0_0j6
  · exact n6170_0_0j7
  · exact n6170_0_0j8
  · exact n6170_0_0j9
  · exact n6170_0_0j10
private theorem n6171_0_0j0 : SpanFeatureComponent (atomOwner ⟨6171,by decide⟩) 130 (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) (⟨57529979,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6171_0_0v (by simp) n6171_0_0t0
private theorem n6171_0_0j1 : SpanFeatureComponent (atomOwner ⟨6171,by decide⟩) 130 (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) (⟨57529979,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6171_0_0v (by simp) n6171_0_0t1
private theorem n6171_0_0j2 : SpanFeatureComponent (atomOwner ⟨6171,by decide⟩) 130 (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) (⟨57529979,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6171_0_0v (by simp) n6171_0_0t2
private theorem n6171_0_0j3 : SpanFeatureComponent (atomOwner ⟨6171,by decide⟩) 130 (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) (⟨57529979,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6171_0_0v (by simp) n6171_0_0t3
private theorem n6171_0_0j5 : SpanFeatureComponent (atomOwner ⟨6171,by decide⟩) 130 (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) (⟨57529979,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6171_0_0v (by simp) n6171_0_0t5
private theorem n6171_0_0j6 : SpanFeatureComponent (atomOwner ⟨6171,by decide⟩) 130 (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) (⟨57529979,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6171_0_0v (fun _ => activeSpan130) n6171_0_0t6
private theorem n6171_0_0j7 : SpanFeatureComponent (atomOwner ⟨6171,by decide⟩) 130 (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) (⟨57529979,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6171_0_0v (by simp) n6171_0_0t7
private theorem n6171_0_0j8 : SpanFeatureComponent (atomOwner ⟨6171,by decide⟩) 130 (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) (⟨57529979,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6171_0_0v (by simp) n6171_0_0t8
private theorem n6171_0_0j9 : SpanFeatureComponent (atomOwner ⟨6171,by decide⟩) 130 (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) (⟨57529979,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6171_0_0v (by simp) n6171_0_0t9
private theorem n6171_0_0j4 : SpanFeatureComponent (atomOwner ⟨6171,by decide⟩) 130 (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) (⟨57529979,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6171_valid endpointValue6172_valid endpointPass6171_4
private theorem n6171_0_0j10 : SpanFeatureComponent (atomOwner ⟨6171,by decide⟩) 130 (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) (⟨57529979,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6171_valid endpointValue6172_valid endpointPass6171_10
theorem atomReplay6171 : Numerics.SpanFeatureBounds (atomOwner ⟨6171,by decide⟩) (atomSpan ⟨6171,by decide⟩) (atomLeft ⟨6171,by decide⟩) (atomRight ⟨6171,by decide⟩) := by
  have hs : atomSpan ⟨6171,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6171,by decide⟩ = (⟨29455142921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6171,by decide⟩ = (⟨57529979,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6171_0_0j0
  · exact n6171_0_0j1
  · exact n6171_0_0j2
  · exact n6171_0_0j3
  · exact n6171_0_0j4
  · exact n6171_0_0j5
  · exact n6171_0_0j6
  · exact n6171_0_0j7
  · exact n6171_0_0j8
  · exact n6171_0_0j9
  · exact n6171_0_0j10
private theorem n6172_0_0j0 : SpanFeatureComponent (atomOwner ⟨6172,by decide⟩) 130 (⟨57529979,88473600,by decide,by decide⟩ : ℚ) (⟨218189313,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6172_0_0v (by simp) n6172_0_0t0
private theorem n6172_0_0j1 : SpanFeatureComponent (atomOwner ⟨6172,by decide⟩) 130 (⟨57529979,88473600,by decide,by decide⟩ : ℚ) (⟨218189313,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6172_0_0v (by simp) n6172_0_0t1
private theorem n6172_0_0j2 : SpanFeatureComponent (atomOwner ⟨6172,by decide⟩) 130 (⟨57529979,88473600,by decide,by decide⟩ : ℚ) (⟨218189313,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6172_0_0v (by simp) n6172_0_0t2
private theorem n6172_0_0j3 : SpanFeatureComponent (atomOwner ⟨6172,by decide⟩) 130 (⟨57529979,88473600,by decide,by decide⟩ : ℚ) (⟨218189313,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6172_0_0v (by simp) n6172_0_0t3
private theorem n6172_0_0j5 : SpanFeatureComponent (atomOwner ⟨6172,by decide⟩) 130 (⟨57529979,88473600,by decide,by decide⟩ : ℚ) (⟨218189313,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6172_0_0v (by simp) n6172_0_0t5
private theorem n6172_0_0j6 : SpanFeatureComponent (atomOwner ⟨6172,by decide⟩) 130 (⟨57529979,88473600,by decide,by decide⟩ : ℚ) (⟨218189313,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6172_0_0v (fun _ => activeSpan130) n6172_0_0t6
private theorem n6172_0_0j7 : SpanFeatureComponent (atomOwner ⟨6172,by decide⟩) 130 (⟨57529979,88473600,by decide,by decide⟩ : ℚ) (⟨218189313,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6172_0_0v (by simp) n6172_0_0t7
private theorem n6172_0_0j8 : SpanFeatureComponent (atomOwner ⟨6172,by decide⟩) 130 (⟨57529979,88473600,by decide,by decide⟩ : ℚ) (⟨218189313,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6172_0_0v (by simp) n6172_0_0t8
private theorem n6172_0_0j9 : SpanFeatureComponent (atomOwner ⟨6172,by decide⟩) 130 (⟨57529979,88473600,by decide,by decide⟩ : ℚ) (⟨218189313,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6172_0_0v (by simp) n6172_0_0t9
private theorem n6172_0_0j4 : SpanFeatureComponent (atomOwner ⟨6172,by decide⟩) 130 (⟨57529979,88473600,by decide,by decide⟩ : ℚ) (⟨218189313,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6172_valid endpointValue6173_valid endpointPass6172_4
private theorem n6172_0_0j10 : SpanFeatureComponent (atomOwner ⟨6172,by decide⟩) 130 (⟨57529979,88473600,by decide,by decide⟩ : ℚ) (⟨218189313,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6172_valid endpointValue6173_valid endpointPass6172_10
theorem atomReplay6172 : Numerics.SpanFeatureBounds (atomOwner ⟨6172,by decide⟩) (atomSpan ⟨6172,by decide⟩) (atomLeft ⟨6172,by decide⟩) (atomRight ⟨6172,by decide⟩) := by
  have hs : atomSpan ⟨6172,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6172,by decide⟩ = (⟨57529979,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6172,by decide⟩ = (⟨218189313,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6172_0_0j0
  · exact n6172_0_0j1
  · exact n6172_0_0j2
  · exact n6172_0_0j3
  · exact n6172_0_0j4
  · exact n6172_0_0j5
  · exact n6172_0_0j6
  · exact n6172_0_0j7
  · exact n6172_0_0j8
  · exact n6172_0_0j9
  · exact n6172_0_0j10
private theorem n6173_0_0j0 : SpanFeatureComponent (atomOwner ⟨6173,by decide⟩) 130 (⟨218189313,335544320,by decide,by decide⟩ : ℚ) (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6173_0_0v (by simp) n6173_0_0t0
private theorem n6173_0_0j1 : SpanFeatureComponent (atomOwner ⟨6173,by decide⟩) 130 (⟨218189313,335544320,by decide,by decide⟩ : ℚ) (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6173_0_0v (by simp) n6173_0_0t1
private theorem n6173_0_0j2 : SpanFeatureComponent (atomOwner ⟨6173,by decide⟩) 130 (⟨218189313,335544320,by decide,by decide⟩ : ℚ) (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6173_0_0v (by simp) n6173_0_0t2
private theorem n6173_0_0j3 : SpanFeatureComponent (atomOwner ⟨6173,by decide⟩) 130 (⟨218189313,335544320,by decide,by decide⟩ : ℚ) (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6173_0_0v (by simp) n6173_0_0t3
private theorem n6173_0_0j5 : SpanFeatureComponent (atomOwner ⟨6173,by decide⟩) 130 (⟨218189313,335544320,by decide,by decide⟩ : ℚ) (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6173_0_0v (by simp) n6173_0_0t5
private theorem n6173_0_0j6 : SpanFeatureComponent (atomOwner ⟨6173,by decide⟩) 130 (⟨218189313,335544320,by decide,by decide⟩ : ℚ) (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6173_0_0v (fun _ => activeSpan130) n6173_0_0t6
private theorem n6173_0_0j7 : SpanFeatureComponent (atomOwner ⟨6173,by decide⟩) 130 (⟨218189313,335544320,by decide,by decide⟩ : ℚ) (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6173_0_0v (by simp) n6173_0_0t7
private theorem n6173_0_0j8 : SpanFeatureComponent (atomOwner ⟨6173,by decide⟩) 130 (⟨218189313,335544320,by decide,by decide⟩ : ℚ) (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6173_0_0v (by simp) n6173_0_0t8
private theorem n6173_0_0j9 : SpanFeatureComponent (atomOwner ⟨6173,by decide⟩) 130 (⟨218189313,335544320,by decide,by decide⟩ : ℚ) (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6173_0_0v (by simp) n6173_0_0t9
private theorem n6173_0_0j4 : SpanFeatureComponent (atomOwner ⟨6173,by decide⟩) 130 (⟨218189313,335544320,by decide,by decide⟩ : ℚ) (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6173_valid endpointValue6174_valid endpointPass6173_4
private theorem n6173_0_0j10 : SpanFeatureComponent (atomOwner ⟨6173,by decide⟩) 130 (⟨218189313,335544320,by decide,by decide⟩ : ℚ) (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6173_valid endpointValue6174_valid endpointPass6173_10
theorem atomReplay6173 : Numerics.SpanFeatureBounds (atomOwner ⟨6173,by decide⟩) (atomSpan ⟨6173,by decide⟩) (atomLeft ⟨6173,by decide⟩) (atomRight ⟨6173,by decide⟩) := by
  have hs : atomSpan ⟨6173,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6173,by decide⟩ = (⟨218189313,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6173,by decide⟩ = (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6173_0_0j0
  · exact n6173_0_0j1
  · exact n6173_0_0j2
  · exact n6173_0_0j3
  · exact n6173_0_0j4
  · exact n6173_0_0j5
  · exact n6173_0_0j6
  · exact n6173_0_0j7
  · exact n6173_0_0j8
  · exact n6173_0_0j9
  · exact n6173_0_0j10
private theorem n6174_0_0j0 : SpanFeatureComponent (atomOwner ⟨6174,by decide⟩) 130 (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6174_0_0v (by simp) n6174_0_0t0
private theorem n6174_0_0j1 : SpanFeatureComponent (atomOwner ⟨6174,by decide⟩) 130 (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6174_0_0v (by simp) n6174_0_0t1
private theorem n6174_0_0j2 : SpanFeatureComponent (atomOwner ⟨6174,by decide⟩) 130 (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6174_0_0v (by simp) n6174_0_0t2
private theorem n6174_0_0j3 : SpanFeatureComponent (atomOwner ⟨6174,by decide⟩) 130 (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6174_0_0v (by simp) n6174_0_0t3
private theorem n6174_0_0j5 : SpanFeatureComponent (atomOwner ⟨6174,by decide⟩) 130 (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6174_0_0v (by simp) n6174_0_0t5
private theorem n6174_0_0j6 : SpanFeatureComponent (atomOwner ⟨6174,by decide⟩) 130 (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6174_0_0v (fun _ => activeSpan130) n6174_0_0t6
private theorem n6174_0_0j7 : SpanFeatureComponent (atomOwner ⟨6174,by decide⟩) 130 (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6174_0_0v (by simp) n6174_0_0t7
private theorem n6174_0_0j8 : SpanFeatureComponent (atomOwner ⟨6174,by decide⟩) 130 (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6174_0_0v (by simp) n6174_0_0t8
private theorem n6174_0_0j9 : SpanFeatureComponent (atomOwner ⟨6174,by decide⟩) 130 (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6174_0_0v (by simp) n6174_0_0t9
private theorem n6174_0_0j4 : SpanFeatureComponent (atomOwner ⟨6174,by decide⟩) 130 (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6174_valid endpointValue6175_valid endpointPass6174_4
private theorem n6174_0_0j10 : SpanFeatureComponent (atomOwner ⟨6174,by decide⟩) 130 (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6174_valid endpointValue6175_valid endpointPass6174_10
theorem atomReplay6174 : Numerics.SpanFeatureBounds (atomOwner ⟨6174,by decide⟩) (atomSpan ⟨6174,by decide⟩) (atomLeft ⟨6174,by decide⟩) (atomRight ⟨6174,by decide⟩) := by
  have hs : atomSpan ⟨6174,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6174,by decide⟩ = (⟨3681970867,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6174,by decide⟩ = (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6174_0_0j0
  · exact n6174_0_0j1
  · exact n6174_0_0j2
  · exact n6174_0_0j3
  · exact n6174_0_0j4
  · exact n6174_0_0j5
  · exact n6174_0_0j6
  · exact n6174_0_0j7
  · exact n6174_0_0j8
  · exact n6174_0_0j9
  · exact n6174_0_0j10
private theorem n6175_0_0j0 : SpanFeatureComponent (atomOwner ⟨6175,by decide⟩) 130 (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) (⟨17046407,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6175_0_0v (by simp) n6175_0_0t0
private theorem n6175_0_0j1 : SpanFeatureComponent (atomOwner ⟨6175,by decide⟩) 130 (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) (⟨17046407,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6175_0_0v (by simp) n6175_0_0t1
private theorem n6175_0_0j2 : SpanFeatureComponent (atomOwner ⟨6175,by decide⟩) 130 (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) (⟨17046407,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6175_0_0v (by simp) n6175_0_0t2
private theorem n6175_0_0j3 : SpanFeatureComponent (atomOwner ⟨6175,by decide⟩) 130 (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) (⟨17046407,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6175_0_0v (by simp) n6175_0_0t3
private theorem n6175_0_0j5 : SpanFeatureComponent (atomOwner ⟨6175,by decide⟩) 130 (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) (⟨17046407,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6175_0_0v (by simp) n6175_0_0t5
private theorem n6175_0_0j6 : SpanFeatureComponent (atomOwner ⟨6175,by decide⟩) 130 (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) (⟨17046407,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6175_0_0v (fun _ => activeSpan130) n6175_0_0t6
private theorem n6175_0_0j7 : SpanFeatureComponent (atomOwner ⟨6175,by decide⟩) 130 (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) (⟨17046407,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6175_0_0v (by simp) n6175_0_0t7
private theorem n6175_0_0j8 : SpanFeatureComponent (atomOwner ⟨6175,by decide⟩) 130 (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) (⟨17046407,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6175_0_0v (by simp) n6175_0_0t8
private theorem n6175_0_0j9 : SpanFeatureComponent (atomOwner ⟨6175,by decide⟩) 130 (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) (⟨17046407,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6175_0_0v (by simp) n6175_0_0t9
private theorem n6175_0_0j4 : SpanFeatureComponent (atomOwner ⟨6175,by decide⟩) 130 (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) (⟨17046407,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6175_valid endpointValue6176_valid endpointPass6175_4
private theorem n6175_0_0j10 : SpanFeatureComponent (atomOwner ⟨6175,by decide⟩) 130 (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) (⟨17046407,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6175_valid endpointValue6176_valid endpointPass6175_10
theorem atomReplay6175 : Numerics.SpanFeatureBounds (atomOwner ⟨6175,by decide⟩) (atomSpan ⟨6175,by decide⟩) (atomLeft ⟨6175,by decide⟩) (atomRight ⟨6175,by decide⟩) := by
  have hs : atomSpan ⟨6175,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6175,by decide⟩ = (⟨5891195657,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6175,by decide⟩ = (⟨17046407,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6175_0_0j0
  · exact n6175_0_0j1
  · exact n6175_0_0j2
  · exact n6175_0_0j3
  · exact n6175_0_0j4
  · exact n6175_0_0j5
  · exact n6175_0_0j6
  · exact n6175_0_0j7
  · exact n6175_0_0j8
  · exact n6175_0_0j9
  · exact n6175_0_0j10

theorem replayPart192 : CoversIndices AtomReplayed 6144 6176 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6144 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6144
  · intro h
    exact atomReplay6145
  · intro h
    exact atomReplay6146
  · intro h
    exact atomReplay6147
  · intro h
    exact atomReplay6148
  · intro h
    exact atomReplay6149
  · intro h
    exact atomReplay6150
  · intro h
    exact atomReplay6151
  · intro h
    exact atomReplay6152
  · intro h
    exact atomReplay6153
  · intro h
    exact atomReplay6154
  · intro h
    exact atomReplay6155
  · intro h
    exact atomReplay6156
  · intro h
    exact atomReplay6157
  · intro h
    exact atomReplay6158
  · intro h
    exact atomReplay6159
  · intro h
    exact atomReplay6160
  · intro h
    exact atomReplay6161
  · intro h
    exact atomReplay6162
  · intro h
    exact atomReplay6163
  · intro h
    exact atomReplay6164
  · intro h
    exact atomReplay6165
  · intro h
    exact atomReplay6166
  · intro h
    exact atomReplay6167
  · intro h
    exact atomReplay6168
  · intro h
    exact atomReplay6169
  · intro h
    exact atomReplay6170
  · intro h
    exact atomReplay6171
  · intro h
    exact atomReplay6172
  · intro h
    exact atomReplay6173
  · intro h
    exact atomReplay6174
  · intro h
    exact atomReplay6175
end Frankl.CertificateFeature
