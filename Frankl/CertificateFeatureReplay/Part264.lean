import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part264
import Frankl.CertificateFeatureReplay.Part262
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8448_0_0j0 : SpanFeatureComponent (atomOwner ⟨8448,by decide⟩) 133 (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) (⟨140354463,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8448_0_0v (by simp) n8448_0_0t0
private theorem n8448_0_0j1 : SpanFeatureComponent (atomOwner ⟨8448,by decide⟩) 133 (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) (⟨140354463,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8448_0_0v (by simp) n8448_0_0t1
private theorem n8448_0_0j2 : SpanFeatureComponent (atomOwner ⟨8448,by decide⟩) 133 (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) (⟨140354463,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8448_0_0v (by simp) n8448_0_0t2
private theorem n8448_0_0j3 : SpanFeatureComponent (atomOwner ⟨8448,by decide⟩) 133 (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) (⟨140354463,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8448_0_0v (by simp) n8448_0_0t3
private theorem n8448_0_0j5 : SpanFeatureComponent (atomOwner ⟨8448,by decide⟩) 133 (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) (⟨140354463,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8448_0_0v (by simp) n8448_0_0t5
private theorem n8448_0_0j6 : SpanFeatureComponent (atomOwner ⟨8448,by decide⟩) 133 (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) (⟨140354463,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8448_0_0v (fun _ => activeSpan133) n8448_0_0t6
private theorem n8448_0_0j7 : SpanFeatureComponent (atomOwner ⟨8448,by decide⟩) 133 (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) (⟨140354463,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8448_0_0v (by simp) n8448_0_0t7
private theorem n8448_0_0j8 : SpanFeatureComponent (atomOwner ⟨8448,by decide⟩) 133 (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) (⟨140354463,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8448_0_0v (by simp) n8448_0_0t8
private theorem n8448_0_0j9 : SpanFeatureComponent (atomOwner ⟨8448,by decide⟩) 133 (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) (⟨140354463,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8448_0_0v (by simp) n8448_0_0t9
private theorem n8448_0_0j4 : SpanFeatureComponent (atomOwner ⟨8448,by decide⟩) 133 (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) (⟨140354463,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8448_valid endpointValue8449_valid endpointPass8448_4
private theorem n8448_0_0j10 : SpanFeatureComponent (atomOwner ⟨8448,by decide⟩) 133 (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) (⟨140354463,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8448_valid endpointValue8449_valid endpointPass8448_10
theorem atomReplay8448 : Numerics.SpanFeatureBounds (atomOwner ⟨8448,by decide⟩) (atomSpan ⟨8448,by decide⟩) (atomLeft ⟨8448,by decide⟩) (atomRight ⟨8448,by decide⟩) := by
  have hs : atomSpan ⟨8448,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8448,by decide⟩ = (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8448,by decide⟩ = (⟨140354463,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8448_0_0j0
  · exact n8448_0_0j1
  · exact n8448_0_0j2
  · exact n8448_0_0j3
  · exact n8448_0_0j4
  · exact n8448_0_0j5
  · exact n8448_0_0j6
  · exact n8448_0_0j7
  · exact n8448_0_0j8
  · exact n8448_0_0j9
  · exact n8448_0_0j10
private theorem n8449_0_0j0 : SpanFeatureComponent (atomOwner ⟨8449,by decide⟩) 133 (⟨140354463,209715200,by decide,by decide⟩ : ℚ) (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8449_0_0v (by simp) n8449_0_0t0
private theorem n8449_0_0j1 : SpanFeatureComponent (atomOwner ⟨8449,by decide⟩) 133 (⟨140354463,209715200,by decide,by decide⟩ : ℚ) (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8449_0_0v (by simp) n8449_0_0t1
private theorem n8449_0_0j2 : SpanFeatureComponent (atomOwner ⟨8449,by decide⟩) 133 (⟨140354463,209715200,by decide,by decide⟩ : ℚ) (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8449_0_0v (by simp) n8449_0_0t2
private theorem n8449_0_0j3 : SpanFeatureComponent (atomOwner ⟨8449,by decide⟩) 133 (⟨140354463,209715200,by decide,by decide⟩ : ℚ) (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8449_0_0v (by simp) n8449_0_0t3
private theorem n8449_0_0j5 : SpanFeatureComponent (atomOwner ⟨8449,by decide⟩) 133 (⟨140354463,209715200,by decide,by decide⟩ : ℚ) (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8449_0_0v (by simp) n8449_0_0t5
private theorem n8449_0_0j6 : SpanFeatureComponent (atomOwner ⟨8449,by decide⟩) 133 (⟨140354463,209715200,by decide,by decide⟩ : ℚ) (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8449_0_0v (fun _ => activeSpan133) n8449_0_0t6
private theorem n8449_0_0j7 : SpanFeatureComponent (atomOwner ⟨8449,by decide⟩) 133 (⟨140354463,209715200,by decide,by decide⟩ : ℚ) (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8449_0_0v (by simp) n8449_0_0t7
private theorem n8449_0_0j8 : SpanFeatureComponent (atomOwner ⟨8449,by decide⟩) 133 (⟨140354463,209715200,by decide,by decide⟩ : ℚ) (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8449_0_0v (by simp) n8449_0_0t8
private theorem n8449_0_0j9 : SpanFeatureComponent (atomOwner ⟨8449,by decide⟩) 133 (⟨140354463,209715200,by decide,by decide⟩ : ℚ) (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8449_0_0v (by simp) n8449_0_0t9
private theorem n8449_0_0j4 : SpanFeatureComponent (atomOwner ⟨8449,by decide⟩) 133 (⟨140354463,209715200,by decide,by decide⟩ : ℚ) (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8449_valid endpointValue8450_valid endpointPass8449_4
private theorem n8449_0_0j10 : SpanFeatureComponent (atomOwner ⟨8449,by decide⟩) 133 (⟨140354463,209715200,by decide,by decide⟩ : ℚ) (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8449_valid endpointValue8450_valid endpointPass8449_10
theorem atomReplay8449 : Numerics.SpanFeatureBounds (atomOwner ⟨8449,by decide⟩) (atomSpan ⟨8449,by decide⟩) (atomLeft ⟨8449,by decide⟩) (atomRight ⟨8449,by decide⟩) := by
  have hs : atomSpan ⟨8449,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8449,by decide⟩ = (⟨140354463,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8449,by decide⟩ = (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8449_0_0j0
  · exact n8449_0_0j1
  · exact n8449_0_0j2
  · exact n8449_0_0j3
  · exact n8449_0_0j4
  · exact n8449_0_0j5
  · exact n8449_0_0j6
  · exact n8449_0_0j7
  · exact n8449_0_0j8
  · exact n8449_0_0j9
  · exact n8449_0_0j10
private theorem n8450_0_0j0 : SpanFeatureComponent (atomOwner ⟨8450,by decide⟩) 133 (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) (⟨59213303,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8450_0_0v (by simp) n8450_0_0t0
private theorem n8450_0_0j1 : SpanFeatureComponent (atomOwner ⟨8450,by decide⟩) 133 (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) (⟨59213303,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8450_0_0v (by simp) n8450_0_0t1
private theorem n8450_0_0j2 : SpanFeatureComponent (atomOwner ⟨8450,by decide⟩) 133 (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) (⟨59213303,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8450_0_0v (by simp) n8450_0_0t2
private theorem n8450_0_0j3 : SpanFeatureComponent (atomOwner ⟨8450,by decide⟩) 133 (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) (⟨59213303,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8450_0_0v (by simp) n8450_0_0t3
private theorem n8450_0_0j5 : SpanFeatureComponent (atomOwner ⟨8450,by decide⟩) 133 (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) (⟨59213303,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8450_0_0v (by simp) n8450_0_0t5
private theorem n8450_0_0j6 : SpanFeatureComponent (atomOwner ⟨8450,by decide⟩) 133 (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) (⟨59213303,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8450_0_0v (fun _ => activeSpan133) n8450_0_0t6
private theorem n8450_0_0j7 : SpanFeatureComponent (atomOwner ⟨8450,by decide⟩) 133 (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) (⟨59213303,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8450_0_0v (by simp) n8450_0_0t7
private theorem n8450_0_0j8 : SpanFeatureComponent (atomOwner ⟨8450,by decide⟩) 133 (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) (⟨59213303,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8450_0_0v (by simp) n8450_0_0t8
private theorem n8450_0_0j9 : SpanFeatureComponent (atomOwner ⟨8450,by decide⟩) 133 (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) (⟨59213303,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8450_0_0v (by simp) n8450_0_0t9
private theorem n8450_0_0j4 : SpanFeatureComponent (atomOwner ⟨8450,by decide⟩) 133 (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) (⟨59213303,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8450_valid endpointValue8451_valid endpointPass8450_4
private theorem n8450_0_0j10 : SpanFeatureComponent (atomOwner ⟨8450,by decide⟩) 133 (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) (⟨59213303,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8450_valid endpointValue8451_valid endpointPass8450_10
theorem atomReplay8450 : Numerics.SpanFeatureBounds (atomOwner ⟨8450,by decide⟩) (atomSpan ⟨8450,by decide⟩) (atomLeft ⟨8450,by decide⟩) (atomRight ⟨8450,by decide⟩) := by
  have hs : atomSpan ⟨8450,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8450,by decide⟩ = (⟨30316888169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8450,by decide⟩ = (⟨59213303,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8450_0_0j0
  · exact n8450_0_0j1
  · exact n8450_0_0j2
  · exact n8450_0_0j3
  · exact n8450_0_0j4
  · exact n8450_0_0j5
  · exact n8450_0_0j6
  · exact n8450_0_0j7
  · exact n8450_0_0j8
  · exact n8450_0_0j9
  · exact n8450_0_0j10
private theorem n8451_0_0j0 : SpanFeatureComponent (atomOwner ⟨8451,by decide⟩) 133 (⟨59213303,88473600,by decide,by decide⟩ : ℚ) (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8451_0_0v (by simp) n8451_0_0t0
private theorem n8451_0_0j1 : SpanFeatureComponent (atomOwner ⟨8451,by decide⟩) 133 (⟨59213303,88473600,by decide,by decide⟩ : ℚ) (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8451_0_0v (by simp) n8451_0_0t1
private theorem n8451_0_0j2 : SpanFeatureComponent (atomOwner ⟨8451,by decide⟩) 133 (⟨59213303,88473600,by decide,by decide⟩ : ℚ) (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8451_0_0v (by simp) n8451_0_0t2
private theorem n8451_0_0j3 : SpanFeatureComponent (atomOwner ⟨8451,by decide⟩) 133 (⟨59213303,88473600,by decide,by decide⟩ : ℚ) (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8451_0_0v (by simp) n8451_0_0t3
private theorem n8451_0_0j5 : SpanFeatureComponent (atomOwner ⟨8451,by decide⟩) 133 (⟨59213303,88473600,by decide,by decide⟩ : ℚ) (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8451_0_0v (by simp) n8451_0_0t5
private theorem n8451_0_0j6 : SpanFeatureComponent (atomOwner ⟨8451,by decide⟩) 133 (⟨59213303,88473600,by decide,by decide⟩ : ℚ) (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8451_0_0v (fun _ => activeSpan133) n8451_0_0t6
private theorem n8451_0_0j7 : SpanFeatureComponent (atomOwner ⟨8451,by decide⟩) 133 (⟨59213303,88473600,by decide,by decide⟩ : ℚ) (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8451_0_0v (by simp) n8451_0_0t7
private theorem n8451_0_0j8 : SpanFeatureComponent (atomOwner ⟨8451,by decide⟩) 133 (⟨59213303,88473600,by decide,by decide⟩ : ℚ) (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8451_0_0v (by simp) n8451_0_0t8
private theorem n8451_0_0j9 : SpanFeatureComponent (atomOwner ⟨8451,by decide⟩) 133 (⟨59213303,88473600,by decide,by decide⟩ : ℚ) (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8451_0_0v (by simp) n8451_0_0t9
private theorem n8451_0_0j4 : SpanFeatureComponent (atomOwner ⟨8451,by decide⟩) 133 (⟨59213303,88473600,by decide,by decide⟩ : ℚ) (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8451_valid endpointValue8452_valid endpointPass8451_4
private theorem n8451_0_0j10 : SpanFeatureComponent (atomOwner ⟨8451,by decide⟩) 133 (⟨59213303,88473600,by decide,by decide⟩ : ℚ) (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8451_valid endpointValue8452_valid endpointPass8451_10
theorem atomReplay8451 : Numerics.SpanFeatureBounds (atomOwner ⟨8451,by decide⟩) (atomSpan ⟨8451,by decide⟩) (atomLeft ⟨8451,by decide⟩) (atomRight ⟨8451,by decide⟩) := by
  have hs : atomSpan ⟨8451,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8451,by decide⟩ = (⟨59213303,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8451,by decide⟩ = (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8451_0_0j0
  · exact n8451_0_0j1
  · exact n8451_0_0j2
  · exact n8451_0_0j3
  · exact n8451_0_0j4
  · exact n8451_0_0j5
  · exact n8451_0_0j6
  · exact n8451_0_0j7
  · exact n8451_0_0j8
  · exact n8451_0_0j9
  · exact n8451_0_0j10
private theorem n8452_0_0j0 : SpanFeatureComponent (atomOwner ⟨8452,by decide⟩) 133 (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8452_0_0v (by simp) n8452_0_0t0
private theorem n8452_0_0j1 : SpanFeatureComponent (atomOwner ⟨8452,by decide⟩) 133 (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8452_0_0v (by simp) n8452_0_0t1
private theorem n8452_0_0j2 : SpanFeatureComponent (atomOwner ⟨8452,by decide⟩) 133 (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8452_0_0v (by simp) n8452_0_0t2
private theorem n8452_0_0j3 : SpanFeatureComponent (atomOwner ⟨8452,by decide⟩) 133 (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8452_0_0v (by simp) n8452_0_0t3
private theorem n8452_0_0j5 : SpanFeatureComponent (atomOwner ⟨8452,by decide⟩) 133 (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8452_0_0v (by simp) n8452_0_0t5
private theorem n8452_0_0j6 : SpanFeatureComponent (atomOwner ⟨8452,by decide⟩) 133 (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8452_0_0v (fun _ => activeSpan133) n8452_0_0t6
private theorem n8452_0_0j7 : SpanFeatureComponent (atomOwner ⟨8452,by decide⟩) 133 (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8452_0_0v (by simp) n8452_0_0t7
private theorem n8452_0_0j8 : SpanFeatureComponent (atomOwner ⟨8452,by decide⟩) 133 (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8452_0_0v (by simp) n8452_0_0t8
private theorem n8452_0_0j9 : SpanFeatureComponent (atomOwner ⟨8452,by decide⟩) 133 (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8452_0_0v (by simp) n8452_0_0t9
private theorem n8452_0_0j4 : SpanFeatureComponent (atomOwner ⟨8452,by decide⟩) 133 (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8452_valid endpointValue8453_valid endpointPass8452_4
private theorem n8452_0_0j10 : SpanFeatureComponent (atomOwner ⟨8452,by decide⟩) 133 (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8452_valid endpointValue8453_valid endpointPass8452_10
theorem atomReplay8452 : Numerics.SpanFeatureBounds (atomOwner ⟨8452,by decide⟩) (atomSpan ⟨8452,by decide⟩) (atomLeft ⟨8452,by decide⟩) (atomRight ⟨8452,by decide⟩) := by
  have hs : atomSpan ⟨8452,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8452,by decide⟩ = (⟨1122871589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8452,by decide⟩ = (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8452_0_0j0
  · exact n8452_0_0j1
  · exact n8452_0_0j2
  · exact n8452_0_0j3
  · exact n8452_0_0j4
  · exact n8452_0_0j5
  · exact n8452_0_0j6
  · exact n8452_0_0j7
  · exact n8452_0_0j8
  · exact n8452_0_0j9
  · exact n8452_0_0j10
private theorem n8453_0_0j0 : SpanFeatureComponent (atomOwner ⟨8453,by decide⟩) 133 (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8453_0_0v (by simp) n8453_0_0t0
private theorem n8453_0_0j1 : SpanFeatureComponent (atomOwner ⟨8453,by decide⟩) 133 (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8453_0_0v (by simp) n8453_0_0t1
private theorem n8453_0_0j2 : SpanFeatureComponent (atomOwner ⟨8453,by decide⟩) 133 (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8453_0_0v (by simp) n8453_0_0t2
private theorem n8453_0_0j3 : SpanFeatureComponent (atomOwner ⟨8453,by decide⟩) 133 (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8453_0_0v (by simp) n8453_0_0t3
private theorem n8453_0_0j5 : SpanFeatureComponent (atomOwner ⟨8453,by decide⟩) 133 (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8453_0_0v (by simp) n8453_0_0t5
private theorem n8453_0_0j6 : SpanFeatureComponent (atomOwner ⟨8453,by decide⟩) 133 (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8453_0_0v (fun _ => activeSpan133) n8453_0_0t6
private theorem n8453_0_0j7 : SpanFeatureComponent (atomOwner ⟨8453,by decide⟩) 133 (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8453_0_0v (by simp) n8453_0_0t7
private theorem n8453_0_0j8 : SpanFeatureComponent (atomOwner ⟨8453,by decide⟩) 133 (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8453_0_0v (by simp) n8453_0_0t8
private theorem n8453_0_0j9 : SpanFeatureComponent (atomOwner ⟨8453,by decide⟩) 133 (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8453_0_0v (by simp) n8453_0_0t9
private theorem n8453_0_0j4 : SpanFeatureComponent (atomOwner ⟨8453,by decide⟩) 133 (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8453_valid endpointValue8454_valid endpointPass8453_4
private theorem n8453_0_0j10 : SpanFeatureComponent (atomOwner ⟨8453,by decide⟩) 133 (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8453_valid endpointValue8454_valid endpointPass8453_10
theorem atomReplay8453 : Numerics.SpanFeatureBounds (atomOwner ⟨8453,by decide⟩) (atomSpan ⟨8453,by decide⟩) (atomLeft ⟨8453,by decide⟩) (atomRight ⟨8453,by decide⟩) := by
  have hs : atomSpan ⟨8453,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8453,by decide⟩ = (⟨3789731683,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8453,by decide⟩ = (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8453_0_0j0
  · exact n8453_0_0j1
  · exact n8453_0_0j2
  · exact n8453_0_0j3
  · exact n8453_0_0j4
  · exact n8453_0_0j5
  · exact n8453_0_0j6
  · exact n8453_0_0j7
  · exact n8453_0_0j8
  · exact n8453_0_0j9
  · exact n8453_0_0j10
private theorem n8454_0_0j0 : SpanFeatureComponent (atomOwner ⟨8454,by decide⟩) 133 (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) (⟨17545423,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8454_0_0v (by simp) n8454_0_0t0
private theorem n8454_0_0j1 : SpanFeatureComponent (atomOwner ⟨8454,by decide⟩) 133 (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) (⟨17545423,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8454_0_0v (by simp) n8454_0_0t1
private theorem n8454_0_0j2 : SpanFeatureComponent (atomOwner ⟨8454,by decide⟩) 133 (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) (⟨17545423,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8454_0_0v (by simp) n8454_0_0t2
private theorem n8454_0_0j3 : SpanFeatureComponent (atomOwner ⟨8454,by decide⟩) 133 (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) (⟨17545423,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8454_0_0v (by simp) n8454_0_0t3
private theorem n8454_0_0j5 : SpanFeatureComponent (atomOwner ⟨8454,by decide⟩) 133 (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) (⟨17545423,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8454_0_0v (by simp) n8454_0_0t5
private theorem n8454_0_0j6 : SpanFeatureComponent (atomOwner ⟨8454,by decide⟩) 133 (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) (⟨17545423,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8454_0_0v (fun _ => activeSpan133) n8454_0_0t6
private theorem n8454_0_0j7 : SpanFeatureComponent (atomOwner ⟨8454,by decide⟩) 133 (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) (⟨17545423,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8454_0_0v (by simp) n8454_0_0t7
private theorem n8454_0_0j8 : SpanFeatureComponent (atomOwner ⟨8454,by decide⟩) 133 (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) (⟨17545423,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8454_0_0v (by simp) n8454_0_0t8
private theorem n8454_0_0j9 : SpanFeatureComponent (atomOwner ⟨8454,by decide⟩) 133 (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) (⟨17545423,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8454_0_0v (by simp) n8454_0_0t9
private theorem n8454_0_0j4 : SpanFeatureComponent (atomOwner ⟨8454,by decide⟩) 133 (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) (⟨17545423,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8454_valid endpointValue8455_valid endpointPass8454_4
private theorem n8454_0_0j10 : SpanFeatureComponent (atomOwner ⟨8454,by decide⟩) 133 (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) (⟨17545423,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8454_valid endpointValue8455_valid endpointPass8454_10
theorem atomReplay8454 : Numerics.SpanFeatureBounds (atomOwner ⟨8454,by decide⟩) (atomSpan ⟨8454,by decide⟩) (atomLeft ⟨8454,by decide⟩) (atomRight ⟨8454,by decide⟩) := by
  have hs : atomSpan ⟨8454,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8454,by decide⟩ = (⟨30318172813,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8454,by decide⟩ = (⟨17545423,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8454_0_0j0
  · exact n8454_0_0j1
  · exact n8454_0_0j2
  · exact n8454_0_0j3
  · exact n8454_0_0j4
  · exact n8454_0_0j5
  · exact n8454_0_0j6
  · exact n8454_0_0j7
  · exact n8454_0_0j8
  · exact n8454_0_0j9
  · exact n8454_0_0j10
private theorem n8455_0_0j0 : SpanFeatureComponent (atomOwner ⟨8455,by decide⟩) 133 (⟨17545423,26214400,by decide,by decide⟩ : ℚ) (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8455_0_0v (by simp) n8455_0_0t0
private theorem n8455_0_0j1 : SpanFeatureComponent (atomOwner ⟨8455,by decide⟩) 133 (⟨17545423,26214400,by decide,by decide⟩ : ℚ) (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8455_0_0v (by simp) n8455_0_0t1
private theorem n8455_0_0j2 : SpanFeatureComponent (atomOwner ⟨8455,by decide⟩) 133 (⟨17545423,26214400,by decide,by decide⟩ : ℚ) (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8455_0_0v (by simp) n8455_0_0t2
private theorem n8455_0_0j3 : SpanFeatureComponent (atomOwner ⟨8455,by decide⟩) 133 (⟨17545423,26214400,by decide,by decide⟩ : ℚ) (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8455_0_0v (by simp) n8455_0_0t3
private theorem n8455_0_0j5 : SpanFeatureComponent (atomOwner ⟨8455,by decide⟩) 133 (⟨17545423,26214400,by decide,by decide⟩ : ℚ) (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8455_0_0v (by simp) n8455_0_0t5
private theorem n8455_0_0j6 : SpanFeatureComponent (atomOwner ⟨8455,by decide⟩) 133 (⟨17545423,26214400,by decide,by decide⟩ : ℚ) (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8455_0_0v (fun _ => activeSpan133) n8455_0_0t6
private theorem n8455_0_0j7 : SpanFeatureComponent (atomOwner ⟨8455,by decide⟩) 133 (⟨17545423,26214400,by decide,by decide⟩ : ℚ) (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8455_0_0v (by simp) n8455_0_0t7
private theorem n8455_0_0j8 : SpanFeatureComponent (atomOwner ⟨8455,by decide⟩) 133 (⟨17545423,26214400,by decide,by decide⟩ : ℚ) (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8455_0_0v (by simp) n8455_0_0t8
private theorem n8455_0_0j9 : SpanFeatureComponent (atomOwner ⟨8455,by decide⟩) 133 (⟨17545423,26214400,by decide,by decide⟩ : ℚ) (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8455_0_0v (by simp) n8455_0_0t9
private theorem n8455_0_0j4 : SpanFeatureComponent (atomOwner ⟨8455,by decide⟩) 133 (⟨17545423,26214400,by decide,by decide⟩ : ℚ) (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8455_valid endpointValue8456_valid endpointPass8455_4
private theorem n8455_0_0j10 : SpanFeatureComponent (atomOwner ⟨8455,by decide⟩) 133 (⟨17545423,26214400,by decide,by decide⟩ : ℚ) (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8455_valid endpointValue8456_valid endpointPass8455_10
theorem atomReplay8455 : Numerics.SpanFeatureBounds (atomOwner ⟨8455,by decide⟩) (atomSpan ⟨8455,by decide⟩) (atomLeft ⟨8455,by decide⟩) (atomRight ⟨8455,by decide⟩) := by
  have hs : atomSpan ⟨8455,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8455,by decide⟩ = (⟨17545423,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8455,by decide⟩ = (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8455_0_0j0
  · exact n8455_0_0j1
  · exact n8455_0_0j2
  · exact n8455_0_0j3
  · exact n8455_0_0j4
  · exact n8455_0_0j5
  · exact n8455_0_0j6
  · exact n8455_0_0j7
  · exact n8455_0_0j8
  · exact n8455_0_0j9
  · exact n8455_0_0j10
private theorem n8456_0_0j0 : SpanFeatureComponent (atomOwner ⟨8456,by decide⟩) 133 (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8456_0_0v (by simp) n8456_0_0t0
private theorem n8456_0_0j1 : SpanFeatureComponent (atomOwner ⟨8456,by decide⟩) 133 (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8456_0_0v (by simp) n8456_0_0t1
private theorem n8456_0_0j2 : SpanFeatureComponent (atomOwner ⟨8456,by decide⟩) 133 (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8456_0_0v (by simp) n8456_0_0t2
private theorem n8456_0_0j3 : SpanFeatureComponent (atomOwner ⟨8456,by decide⟩) 133 (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8456_0_0v (by simp) n8456_0_0t3
private theorem n8456_0_0j5 : SpanFeatureComponent (atomOwner ⟨8456,by decide⟩) 133 (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8456_0_0v (by simp) n8456_0_0t5
private theorem n8456_0_0j6 : SpanFeatureComponent (atomOwner ⟨8456,by decide⟩) 133 (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8456_0_0v (fun _ => activeSpan133) n8456_0_0t6
private theorem n8456_0_0j7 : SpanFeatureComponent (atomOwner ⟨8456,by decide⟩) 133 (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8456_0_0v (by simp) n8456_0_0t7
private theorem n8456_0_0j8 : SpanFeatureComponent (atomOwner ⟨8456,by decide⟩) 133 (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8456_0_0v (by simp) n8456_0_0t8
private theorem n8456_0_0j9 : SpanFeatureComponent (atomOwner ⟨8456,by decide⟩) 133 (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8456_0_0v (by simp) n8456_0_0t9
private theorem n8456_0_0j4 : SpanFeatureComponent (atomOwner ⟨8456,by decide⟩) 133 (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8456_valid endpointValue8457_valid endpointPass8456_4
private theorem n8456_0_0j10 : SpanFeatureComponent (atomOwner ⟨8456,by decide⟩) 133 (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8456_valid endpointValue8457_valid endpointPass8456_10
theorem atomReplay8456 : Numerics.SpanFeatureBounds (atomOwner ⟨8456,by decide⟩) (atomSpan ⟨8456,by decide⟩) (atomLeft ⟨8456,by decide⟩) (atomRight ⟨8456,by decide⟩) := by
  have hs : atomSpan ⟨8456,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8456,by decide⟩ = (⟨30318807851,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8456,by decide⟩ = (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8456_0_0j0
  · exact n8456_0_0j1
  · exact n8456_0_0j2
  · exact n8456_0_0j3
  · exact n8456_0_0j4
  · exact n8456_0_0j5
  · exact n8456_0_0j6
  · exact n8456_0_0j7
  · exact n8456_0_0j8
  · exact n8456_0_0j9
  · exact n8456_0_0j10
private theorem n8457_0_0j0 : SpanFeatureComponent (atomOwner ⟨8457,by decide⟩) 133 (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8457_0_0v (by simp) n8457_0_0t0
private theorem n8457_0_0j1 : SpanFeatureComponent (atomOwner ⟨8457,by decide⟩) 133 (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8457_0_0v (by simp) n8457_0_0t1
private theorem n8457_0_0j2 : SpanFeatureComponent (atomOwner ⟨8457,by decide⟩) 133 (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8457_0_0v (by simp) n8457_0_0t2
private theorem n8457_0_0j3 : SpanFeatureComponent (atomOwner ⟨8457,by decide⟩) 133 (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8457_0_0v (by simp) n8457_0_0t3
private theorem n8457_0_0j5 : SpanFeatureComponent (atomOwner ⟨8457,by decide⟩) 133 (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8457_0_0v (by simp) n8457_0_0t5
private theorem n8457_0_0j6 : SpanFeatureComponent (atomOwner ⟨8457,by decide⟩) 133 (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8457_0_0v (fun _ => activeSpan133) n8457_0_0t6
private theorem n8457_0_0j7 : SpanFeatureComponent (atomOwner ⟨8457,by decide⟩) 133 (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8457_0_0v (by simp) n8457_0_0t7
private theorem n8457_0_0j8 : SpanFeatureComponent (atomOwner ⟨8457,by decide⟩) 133 (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8457_0_0v (by simp) n8457_0_0t8
private theorem n8457_0_0j9 : SpanFeatureComponent (atomOwner ⟨8457,by decide⟩) 133 (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8457_0_0v (by simp) n8457_0_0t9
private theorem n8457_0_0j4 : SpanFeatureComponent (atomOwner ⟨8457,by decide⟩) 133 (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8457_valid endpointValue8458_valid endpointPass8457_4
private theorem n8457_0_0j10 : SpanFeatureComponent (atomOwner ⟨8457,by decide⟩) 133 (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8457_valid endpointValue8458_valid endpointPass8457_10
theorem atomReplay8457 : Numerics.SpanFeatureBounds (atomOwner ⟨8457,by decide⟩) (atomSpan ⟨8457,by decide⟩) (atomLeft ⟨8457,by decide⟩) (atomRight ⟨8457,by decide⟩) := by
  have hs : atomSpan ⟨8457,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8457,by decide⟩ = (⟨3789890441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8457,by decide⟩ = (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8457_0_0j0
  · exact n8457_0_0j1
  · exact n8457_0_0j2
  · exact n8457_0_0j3
  · exact n8457_0_0j4
  · exact n8457_0_0j5
  · exact n8457_0_0j6
  · exact n8457_0_0j7
  · exact n8457_0_0j8
  · exact n8457_0_0j9
  · exact n8457_0_0j10
private theorem n8458_0_0j0 : SpanFeatureComponent (atomOwner ⟨8458,by decide⟩) 133 (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) (⟨7402283,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8458_0_0v (by simp) n8458_0_0t0
private theorem n8458_0_0j1 : SpanFeatureComponent (atomOwner ⟨8458,by decide⟩) 133 (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) (⟨7402283,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8458_0_0v (by simp) n8458_0_0t1
private theorem n8458_0_0j2 : SpanFeatureComponent (atomOwner ⟨8458,by decide⟩) 133 (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) (⟨7402283,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8458_0_0v (by simp) n8458_0_0t2
private theorem n8458_0_0j3 : SpanFeatureComponent (atomOwner ⟨8458,by decide⟩) 133 (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) (⟨7402283,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8458_0_0v (by simp) n8458_0_0t3
private theorem n8458_0_0j5 : SpanFeatureComponent (atomOwner ⟨8458,by decide⟩) 133 (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) (⟨7402283,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8458_0_0v (by simp) n8458_0_0t5
private theorem n8458_0_0j6 : SpanFeatureComponent (atomOwner ⟨8458,by decide⟩) 133 (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) (⟨7402283,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8458_0_0v (fun _ => activeSpan133) n8458_0_0t6
private theorem n8458_0_0j7 : SpanFeatureComponent (atomOwner ⟨8458,by decide⟩) 133 (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) (⟨7402283,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8458_0_0v (by simp) n8458_0_0t7
private theorem n8458_0_0j8 : SpanFeatureComponent (atomOwner ⟨8458,by decide⟩) 133 (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) (⟨7402283,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8458_0_0v (by simp) n8458_0_0t8
private theorem n8458_0_0j9 : SpanFeatureComponent (atomOwner ⟨8458,by decide⟩) 133 (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) (⟨7402283,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8458_0_0v (by simp) n8458_0_0t9
private theorem n8458_0_0j4 : SpanFeatureComponent (atomOwner ⟨8458,by decide⟩) 133 (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) (⟨7402283,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8458_valid endpointValue8459_valid endpointPass8458_4
private theorem n8458_0_0j10 : SpanFeatureComponent (atomOwner ⟨8458,by decide⟩) 133 (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) (⟨7402283,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8458_valid endpointValue8459_valid endpointPass8458_10
theorem atomReplay8458 : Numerics.SpanFeatureBounds (atomOwner ⟨8458,by decide⟩) (atomSpan ⟨8458,by decide⟩) (atomLeft ⟨8458,by decide⟩) (atomRight ⟨8458,by decide⟩) := by
  have hs : atomSpan ⟨8458,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8458,by decide⟩ = (⟨1122942147,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8458,by decide⟩ = (⟨7402283,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8458_0_0j0
  · exact n8458_0_0j1
  · exact n8458_0_0j2
  · exact n8458_0_0j3
  · exact n8458_0_0j4
  · exact n8458_0_0j5
  · exact n8458_0_0j6
  · exact n8458_0_0j7
  · exact n8458_0_0j8
  · exact n8458_0_0j9
  · exact n8458_0_0j10
private theorem n8459_0_0j0 : SpanFeatureComponent (atomOwner ⟨8459,by decide⟩) 133 (⟨7402283,11059200,by decide,by decide⟩ : ℚ) (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8459_0_0v (by simp) n8459_0_0t0
private theorem n8459_0_0j1 : SpanFeatureComponent (atomOwner ⟨8459,by decide⟩) 133 (⟨7402283,11059200,by decide,by decide⟩ : ℚ) (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8459_0_0v (by simp) n8459_0_0t1
private theorem n8459_0_0j2 : SpanFeatureComponent (atomOwner ⟨8459,by decide⟩) 133 (⟨7402283,11059200,by decide,by decide⟩ : ℚ) (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8459_0_0v (by simp) n8459_0_0t2
private theorem n8459_0_0j3 : SpanFeatureComponent (atomOwner ⟨8459,by decide⟩) 133 (⟨7402283,11059200,by decide,by decide⟩ : ℚ) (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8459_0_0v (by simp) n8459_0_0t3
private theorem n8459_0_0j5 : SpanFeatureComponent (atomOwner ⟨8459,by decide⟩) 133 (⟨7402283,11059200,by decide,by decide⟩ : ℚ) (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8459_0_0v (by simp) n8459_0_0t5
private theorem n8459_0_0j6 : SpanFeatureComponent (atomOwner ⟨8459,by decide⟩) 133 (⟨7402283,11059200,by decide,by decide⟩ : ℚ) (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8459_0_0v (fun _ => activeSpan133) n8459_0_0t6
private theorem n8459_0_0j7 : SpanFeatureComponent (atomOwner ⟨8459,by decide⟩) 133 (⟨7402283,11059200,by decide,by decide⟩ : ℚ) (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8459_0_0v (by simp) n8459_0_0t7
private theorem n8459_0_0j8 : SpanFeatureComponent (atomOwner ⟨8459,by decide⟩) 133 (⟨7402283,11059200,by decide,by decide⟩ : ℚ) (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8459_0_0v (by simp) n8459_0_0t8
private theorem n8459_0_0j9 : SpanFeatureComponent (atomOwner ⟨8459,by decide⟩) 133 (⟨7402283,11059200,by decide,by decide⟩ : ℚ) (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8459_0_0v (by simp) n8459_0_0t9
private theorem n8459_0_0j4 : SpanFeatureComponent (atomOwner ⟨8459,by decide⟩) 133 (⟨7402283,11059200,by decide,by decide⟩ : ℚ) (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8459_valid endpointValue8460_valid endpointPass8459_4
private theorem n8459_0_0j10 : SpanFeatureComponent (atomOwner ⟨8459,by decide⟩) 133 (⟨7402283,11059200,by decide,by decide⟩ : ℚ) (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8459_valid endpointValue8460_valid endpointPass8459_10
theorem atomReplay8459 : Numerics.SpanFeatureBounds (atomOwner ⟨8459,by decide⟩) (atomSpan ⟨8459,by decide⟩) (atomLeft ⟨8459,by decide⟩) (atomRight ⟨8459,by decide⟩) := by
  have hs : atomSpan ⟨8459,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8459,by decide⟩ = (⟨7402283,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8459,by decide⟩ = (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8459_0_0j0
  · exact n8459_0_0j1
  · exact n8459_0_0j2
  · exact n8459_0_0j3
  · exact n8459_0_0j4
  · exact n8459_0_0j5
  · exact n8459_0_0j6
  · exact n8459_0_0j7
  · exact n8459_0_0j8
  · exact n8459_0_0j9
  · exact n8459_0_0j10
private theorem n8460_0_0j0 : SpanFeatureComponent (atomOwner ⟨8460,by decide⟩) 133 (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) (⟨140372101,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8460_0_0v (by simp) n8460_0_0t0
private theorem n8460_0_0j1 : SpanFeatureComponent (atomOwner ⟨8460,by decide⟩) 133 (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) (⟨140372101,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8460_0_0v (by simp) n8460_0_0t1
private theorem n8460_0_0j2 : SpanFeatureComponent (atomOwner ⟨8460,by decide⟩) 133 (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) (⟨140372101,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8460_0_0v (by simp) n8460_0_0t2
private theorem n8460_0_0j3 : SpanFeatureComponent (atomOwner ⟨8460,by decide⟩) 133 (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) (⟨140372101,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8460_0_0v (by simp) n8460_0_0t3
private theorem n8460_0_0j5 : SpanFeatureComponent (atomOwner ⟨8460,by decide⟩) 133 (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) (⟨140372101,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8460_0_0v (by simp) n8460_0_0t5
private theorem n8460_0_0j6 : SpanFeatureComponent (atomOwner ⟨8460,by decide⟩) 133 (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) (⟨140372101,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8460_0_0v (fun _ => activeSpan133) n8460_0_0t6
private theorem n8460_0_0j7 : SpanFeatureComponent (atomOwner ⟨8460,by decide⟩) 133 (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) (⟨140372101,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8460_0_0v (by simp) n8460_0_0t7
private theorem n8460_0_0j8 : SpanFeatureComponent (atomOwner ⟨8460,by decide⟩) 133 (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) (⟨140372101,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8460_0_0v (by simp) n8460_0_0t8
private theorem n8460_0_0j9 : SpanFeatureComponent (atomOwner ⟨8460,by decide⟩) 133 (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) (⟨140372101,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8460_0_0v (by simp) n8460_0_0t9
private theorem n8460_0_0j4 : SpanFeatureComponent (atomOwner ⟨8460,by decide⟩) 133 (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) (⟨140372101,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8460_valid endpointValue8461_valid endpointPass8460_4
private theorem n8460_0_0j10 : SpanFeatureComponent (atomOwner ⟨8460,by decide⟩) 133 (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) (⟨140372101,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8460_valid endpointValue8461_valid endpointPass8460_10
theorem atomReplay8460 : Numerics.SpanFeatureBounds (atomOwner ⟨8460,by decide⟩) (atomSpan ⟨8460,by decide⟩) (atomLeft ⟨8460,by decide⟩) (atomRight ⟨8460,by decide⟩) := by
  have hs : atomSpan ⟨8460,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8460,by decide⟩ = (⟨30320063119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8460,by decide⟩ = (⟨140372101,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8460_0_0j0
  · exact n8460_0_0j1
  · exact n8460_0_0j2
  · exact n8460_0_0j3
  · exact n8460_0_0j4
  · exact n8460_0_0j5
  · exact n8460_0_0j6
  · exact n8460_0_0j7
  · exact n8460_0_0j8
  · exact n8460_0_0j9
  · exact n8460_0_0j10
private theorem n8461_0_0j0 : SpanFeatureComponent (atomOwner ⟨8461,by decide⟩) 133 (⟨140372101,209715200,by decide,by decide⟩ : ℚ) (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8461_0_0v (by simp) n8461_0_0t0
private theorem n8461_0_0j1 : SpanFeatureComponent (atomOwner ⟨8461,by decide⟩) 133 (⟨140372101,209715200,by decide,by decide⟩ : ℚ) (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8461_0_0v (by simp) n8461_0_0t1
private theorem n8461_0_0j2 : SpanFeatureComponent (atomOwner ⟨8461,by decide⟩) 133 (⟨140372101,209715200,by decide,by decide⟩ : ℚ) (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8461_0_0v (by simp) n8461_0_0t2
private theorem n8461_0_0j3 : SpanFeatureComponent (atomOwner ⟨8461,by decide⟩) 133 (⟨140372101,209715200,by decide,by decide⟩ : ℚ) (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8461_0_0v (by simp) n8461_0_0t3
private theorem n8461_0_0j5 : SpanFeatureComponent (atomOwner ⟨8461,by decide⟩) 133 (⟨140372101,209715200,by decide,by decide⟩ : ℚ) (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8461_0_0v (by simp) n8461_0_0t5
private theorem n8461_0_0j6 : SpanFeatureComponent (atomOwner ⟨8461,by decide⟩) 133 (⟨140372101,209715200,by decide,by decide⟩ : ℚ) (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8461_0_0v (fun _ => activeSpan133) n8461_0_0t6
private theorem n8461_0_0j7 : SpanFeatureComponent (atomOwner ⟨8461,by decide⟩) 133 (⟨140372101,209715200,by decide,by decide⟩ : ℚ) (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8461_0_0v (by simp) n8461_0_0t7
private theorem n8461_0_0j8 : SpanFeatureComponent (atomOwner ⟨8461,by decide⟩) 133 (⟨140372101,209715200,by decide,by decide⟩ : ℚ) (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8461_0_0v (by simp) n8461_0_0t8
private theorem n8461_0_0j9 : SpanFeatureComponent (atomOwner ⟨8461,by decide⟩) 133 (⟨140372101,209715200,by decide,by decide⟩ : ℚ) (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8461_0_0v (by simp) n8461_0_0t9
private theorem n8461_0_0j4 : SpanFeatureComponent (atomOwner ⟨8461,by decide⟩) 133 (⟨140372101,209715200,by decide,by decide⟩ : ℚ) (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8461_valid endpointValue8462_valid endpointPass8461_4
private theorem n8461_0_0j10 : SpanFeatureComponent (atomOwner ⟨8461,by decide⟩) 133 (⟨140372101,209715200,by decide,by decide⟩ : ℚ) (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8461_valid endpointValue8462_valid endpointPass8461_10
theorem atomReplay8461 : Numerics.SpanFeatureBounds (atomOwner ⟨8461,by decide⟩) (atomSpan ⟨8461,by decide⟩) (atomLeft ⟨8461,by decide⟩) (atomRight ⟨8461,by decide⟩) := by
  have hs : atomSpan ⟨8461,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8461,by decide⟩ = (⟨140372101,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8461,by decide⟩ = (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8461_0_0j0
  · exact n8461_0_0j1
  · exact n8461_0_0j2
  · exact n8461_0_0j3
  · exact n8461_0_0j4
  · exact n8461_0_0j5
  · exact n8461_0_0j6
  · exact n8461_0_0j7
  · exact n8461_0_0j8
  · exact n8461_0_0j9
  · exact n8461_0_0j10
private theorem n8462_0_0j0 : SpanFeatureComponent (atomOwner ⟨8462,by decide⟩) 133 (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) (⟨473765491,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8462_0_0v (by simp) n8462_0_0t0
private theorem n8462_0_0j1 : SpanFeatureComponent (atomOwner ⟨8462,by decide⟩) 133 (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) (⟨473765491,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8462_0_0v (by simp) n8462_0_0t1
private theorem n8462_0_0j2 : SpanFeatureComponent (atomOwner ⟨8462,by decide⟩) 133 (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) (⟨473765491,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8462_0_0v (by simp) n8462_0_0t2
private theorem n8462_0_0j3 : SpanFeatureComponent (atomOwner ⟨8462,by decide⟩) 133 (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) (⟨473765491,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8462_0_0v (by simp) n8462_0_0t3
private theorem n8462_0_0j5 : SpanFeatureComponent (atomOwner ⟨8462,by decide⟩) 133 (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) (⟨473765491,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8462_0_0v (by simp) n8462_0_0t5
private theorem n8462_0_0j6 : SpanFeatureComponent (atomOwner ⟨8462,by decide⟩) 133 (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) (⟨473765491,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8462_0_0v (fun _ => activeSpan133) n8462_0_0t6
private theorem n8462_0_0j7 : SpanFeatureComponent (atomOwner ⟨8462,by decide⟩) 133 (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) (⟨473765491,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8462_0_0v (by simp) n8462_0_0t7
private theorem n8462_0_0j8 : SpanFeatureComponent (atomOwner ⟨8462,by decide⟩) 133 (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) (⟨473765491,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8462_0_0v (by simp) n8462_0_0t8
private theorem n8462_0_0j9 : SpanFeatureComponent (atomOwner ⟨8462,by decide⟩) 133 (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) (⟨473765491,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8462_0_0v (by simp) n8462_0_0t9
private theorem n8462_0_0j4 : SpanFeatureComponent (atomOwner ⟨8462,by decide⟩) 133 (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) (⟨473765491,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8462_valid endpointValue8463_valid endpointPass8462_4
private theorem n8462_0_0j10 : SpanFeatureComponent (atomOwner ⟨8462,by decide⟩) 133 (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) (⟨473765491,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8462_valid endpointValue8463_valid endpointPass8462_10
theorem atomReplay8462 : Numerics.SpanFeatureBounds (atomOwner ⟨8462,by decide⟩) (atomSpan ⟨8462,by decide⟩) (atomLeft ⟨8462,by decide⟩) (atomRight ⟨8462,by decide⟩) := by
  have hs : atomSpan ⟨8462,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8462,by decide⟩ = (⟨30320683253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8462,by decide⟩ = (⟨473765491,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8462_0_0j0
  · exact n8462_0_0j1
  · exact n8462_0_0j2
  · exact n8462_0_0j3
  · exact n8462_0_0j4
  · exact n8462_0_0j5
  · exact n8462_0_0j6
  · exact n8462_0_0j7
  · exact n8462_0_0j8
  · exact n8462_0_0j9
  · exact n8462_0_0j10
private theorem n8463_0_0j0 : SpanFeatureComponent (atomOwner ⟨8463,by decide⟩) 133 (⟨473765491,707788800,by decide,by decide⟩ : ℚ) (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8463_0_0v (by simp) n8463_0_0t0
private theorem n8463_0_0j1 : SpanFeatureComponent (atomOwner ⟨8463,by decide⟩) 133 (⟨473765491,707788800,by decide,by decide⟩ : ℚ) (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8463_0_0v (by simp) n8463_0_0t1
private theorem n8463_0_0j2 : SpanFeatureComponent (atomOwner ⟨8463,by decide⟩) 133 (⟨473765491,707788800,by decide,by decide⟩ : ℚ) (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8463_0_0v (by simp) n8463_0_0t2
private theorem n8463_0_0j3 : SpanFeatureComponent (atomOwner ⟨8463,by decide⟩) 133 (⟨473765491,707788800,by decide,by decide⟩ : ℚ) (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8463_0_0v (by simp) n8463_0_0t3
private theorem n8463_0_0j5 : SpanFeatureComponent (atomOwner ⟨8463,by decide⟩) 133 (⟨473765491,707788800,by decide,by decide⟩ : ℚ) (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8463_0_0v (by simp) n8463_0_0t5
private theorem n8463_0_0j6 : SpanFeatureComponent (atomOwner ⟨8463,by decide⟩) 133 (⟨473765491,707788800,by decide,by decide⟩ : ℚ) (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8463_0_0v (fun _ => activeSpan133) n8463_0_0t6
private theorem n8463_0_0j7 : SpanFeatureComponent (atomOwner ⟨8463,by decide⟩) 133 (⟨473765491,707788800,by decide,by decide⟩ : ℚ) (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8463_0_0v (by simp) n8463_0_0t7
private theorem n8463_0_0j8 : SpanFeatureComponent (atomOwner ⟨8463,by decide⟩) 133 (⟨473765491,707788800,by decide,by decide⟩ : ℚ) (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8463_0_0v (by simp) n8463_0_0t8
private theorem n8463_0_0j9 : SpanFeatureComponent (atomOwner ⟨8463,by decide⟩) 133 (⟨473765491,707788800,by decide,by decide⟩ : ℚ) (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8463_0_0v (by simp) n8463_0_0t9
private theorem n8463_0_0j4 : SpanFeatureComponent (atomOwner ⟨8463,by decide⟩) 133 (⟨473765491,707788800,by decide,by decide⟩ : ℚ) (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8463_valid endpointValue8464_valid endpointPass8463_4
private theorem n8463_0_0j10 : SpanFeatureComponent (atomOwner ⟨8463,by decide⟩) 133 (⟨473765491,707788800,by decide,by decide⟩ : ℚ) (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8463_valid endpointValue8464_valid endpointPass8463_10
theorem atomReplay8463 : Numerics.SpanFeatureBounds (atomOwner ⟨8463,by decide⟩) (atomSpan ⟨8463,by decide⟩) (atomLeft ⟨8463,by decide⟩) (atomRight ⟨8463,by decide⟩) := by
  have hs : atomSpan ⟨8463,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8463,by decide⟩ = (⟨473765491,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8463,by decide⟩ = (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8463_0_0j0
  · exact n8463_0_0j1
  · exact n8463_0_0j2
  · exact n8463_0_0j3
  · exact n8463_0_0j4
  · exact n8463_0_0j5
  · exact n8463_0_0j6
  · exact n8463_0_0j7
  · exact n8463_0_0j8
  · exact n8463_0_0j9
  · exact n8463_0_0j10
private theorem n8464_0_0j0 : SpanFeatureComponent (atomOwner ⟨8464,by decide⟩) 133 (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8464_0_0v (by simp) n8464_0_0t0
private theorem n8464_0_0j1 : SpanFeatureComponent (atomOwner ⟨8464,by decide⟩) 133 (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8464_0_0v (by simp) n8464_0_0t1
private theorem n8464_0_0j2 : SpanFeatureComponent (atomOwner ⟨8464,by decide⟩) 133 (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8464_0_0v (by simp) n8464_0_0t2
private theorem n8464_0_0j3 : SpanFeatureComponent (atomOwner ⟨8464,by decide⟩) 133 (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8464_0_0v (by simp) n8464_0_0t3
private theorem n8464_0_0j5 : SpanFeatureComponent (atomOwner ⟨8464,by decide⟩) 133 (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8464_0_0v (by simp) n8464_0_0t5
private theorem n8464_0_0j6 : SpanFeatureComponent (atomOwner ⟨8464,by decide⟩) 133 (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8464_0_0v (fun _ => activeSpan133) n8464_0_0t6
private theorem n8464_0_0j7 : SpanFeatureComponent (atomOwner ⟨8464,by decide⟩) 133 (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8464_0_0v (by simp) n8464_0_0t7
private theorem n8464_0_0j8 : SpanFeatureComponent (atomOwner ⟨8464,by decide⟩) 133 (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8464_0_0v (by simp) n8464_0_0t8
private theorem n8464_0_0j9 : SpanFeatureComponent (atomOwner ⟨8464,by decide⟩) 133 (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8464_0_0v (by simp) n8464_0_0t9
private theorem n8464_0_0j4 : SpanFeatureComponent (atomOwner ⟨8464,by decide⟩) 133 (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8464_valid endpointValue8465_valid endpointPass8464_4
private theorem n8464_0_0j10 : SpanFeatureComponent (atomOwner ⟨8464,by decide⟩) 133 (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8464_valid endpointValue8465_valid endpointPass8464_10
theorem atomReplay8464 : Numerics.SpanFeatureBounds (atomOwner ⟨8464,by decide⟩) (atomSpan ⟨8464,by decide⟩) (atomLeft ⟨8464,by decide⟩) (atomRight ⟨8464,by decide⟩) := by
  have hs : atomSpan ⟨8464,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8464,by decide⟩ = (⟨1123011049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8464,by decide⟩ = (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8464_0_0j0
  · exact n8464_0_0j1
  · exact n8464_0_0j2
  · exact n8464_0_0j3
  · exact n8464_0_0j4
  · exact n8464_0_0j5
  · exact n8464_0_0j6
  · exact n8464_0_0j7
  · exact n8464_0_0j8
  · exact n8464_0_0j9
  · exact n8464_0_0j10
private theorem n8465_0_0j0 : SpanFeatureComponent (atomOwner ⟨8465,by decide⟩) 133 (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8465_0_0v (by simp) n8465_0_0t0
private theorem n8465_0_0j1 : SpanFeatureComponent (atomOwner ⟨8465,by decide⟩) 133 (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8465_0_0v (by simp) n8465_0_0t1
private theorem n8465_0_0j2 : SpanFeatureComponent (atomOwner ⟨8465,by decide⟩) 133 (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8465_0_0v (by simp) n8465_0_0t2
private theorem n8465_0_0j3 : SpanFeatureComponent (atomOwner ⟨8465,by decide⟩) 133 (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8465_0_0v (by simp) n8465_0_0t3
private theorem n8465_0_0j5 : SpanFeatureComponent (atomOwner ⟨8465,by decide⟩) 133 (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8465_0_0v (by simp) n8465_0_0t5
private theorem n8465_0_0j6 : SpanFeatureComponent (atomOwner ⟨8465,by decide⟩) 133 (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8465_0_0v (fun _ => activeSpan133) n8465_0_0t6
private theorem n8465_0_0j7 : SpanFeatureComponent (atomOwner ⟨8465,by decide⟩) 133 (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8465_0_0v (by simp) n8465_0_0t7
private theorem n8465_0_0j8 : SpanFeatureComponent (atomOwner ⟨8465,by decide⟩) 133 (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8465_0_0v (by simp) n8465_0_0t8
private theorem n8465_0_0j9 : SpanFeatureComponent (atomOwner ⟨8465,by decide⟩) 133 (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8465_0_0v (by simp) n8465_0_0t9
private theorem n8465_0_0j4 : SpanFeatureComponent (atomOwner ⟨8465,by decide⟩) 133 (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8465_valid endpointValue8466_valid endpointPass8465_4
private theorem n8465_0_0j10 : SpanFeatureComponent (atomOwner ⟨8465,by decide⟩) 133 (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8465_valid endpointValue8466_valid endpointPass8465_10
theorem atomReplay8465 : Numerics.SpanFeatureBounds (atomOwner ⟨8465,by decide⟩) (atomSpan ⟨8465,by decide⟩) (atomLeft ⟨8465,by decide⟩) (atomRight ⟨8465,by decide⟩) := by
  have hs : atomSpan ⟨8465,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8465,by decide⟩ = (⟨3790200493,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8465,by decide⟩ = (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8465_0_0j0
  · exact n8465_0_0j1
  · exact n8465_0_0j2
  · exact n8465_0_0j3
  · exact n8465_0_0j4
  · exact n8465_0_0j5
  · exact n8465_0_0j6
  · exact n8465_0_0j7
  · exact n8465_0_0j8
  · exact n8465_0_0j9
  · exact n8465_0_0j10
private theorem n8466_0_0j0 : SpanFeatureComponent (atomOwner ⟨8466,by decide⟩) 133 (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) (⟨2193447,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8466_0_0v (by simp) n8466_0_0t0
private theorem n8466_0_0j1 : SpanFeatureComponent (atomOwner ⟨8466,by decide⟩) 133 (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) (⟨2193447,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8466_0_0v (by simp) n8466_0_0t1
private theorem n8466_0_0j2 : SpanFeatureComponent (atomOwner ⟨8466,by decide⟩) 133 (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) (⟨2193447,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8466_0_0v (by simp) n8466_0_0t2
private theorem n8466_0_0j3 : SpanFeatureComponent (atomOwner ⟨8466,by decide⟩) 133 (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) (⟨2193447,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8466_0_0v (by simp) n8466_0_0t3
private theorem n8466_0_0j5 : SpanFeatureComponent (atomOwner ⟨8466,by decide⟩) 133 (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) (⟨2193447,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8466_0_0v (by simp) n8466_0_0t5
private theorem n8466_0_0j6 : SpanFeatureComponent (atomOwner ⟨8466,by decide⟩) 133 (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) (⟨2193447,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8466_0_0v (fun _ => activeSpan133) n8466_0_0t6
private theorem n8466_0_0j7 : SpanFeatureComponent (atomOwner ⟨8466,by decide⟩) 133 (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) (⟨2193447,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8466_0_0v (by simp) n8466_0_0t7
private theorem n8466_0_0j8 : SpanFeatureComponent (atomOwner ⟨8466,by decide⟩) 133 (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) (⟨2193447,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8466_0_0v (by simp) n8466_0_0t8
private theorem n8466_0_0j9 : SpanFeatureComponent (atomOwner ⟨8466,by decide⟩) 133 (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) (⟨2193447,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8466_0_0v (by simp) n8466_0_0t9
private theorem n8466_0_0j4 : SpanFeatureComponent (atomOwner ⟨8466,by decide⟩) 133 (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) (⟨2193447,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8466_valid endpointValue8467_valid endpointPass8466_4
private theorem n8466_0_0j10 : SpanFeatureComponent (atomOwner ⟨8466,by decide⟩) 133 (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) (⟨2193447,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8466_valid endpointValue8467_valid endpointPass8466_10
theorem atomReplay8466 : Numerics.SpanFeatureBounds (atomOwner ⟨8466,by decide⟩) (atomSpan ⟨8466,by decide⟩) (atomLeft ⟨8466,by decide⟩) (atomRight ⟨8466,by decide⟩) := by
  have hs : atomSpan ⟨8466,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8466,by decide⟩ = (⟨30321908281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8466,by decide⟩ = (⟨2193447,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8466_0_0j0
  · exact n8466_0_0j1
  · exact n8466_0_0j2
  · exact n8466_0_0j3
  · exact n8466_0_0j4
  · exact n8466_0_0j5
  · exact n8466_0_0j6
  · exact n8466_0_0j7
  · exact n8466_0_0j8
  · exact n8466_0_0j9
  · exact n8466_0_0j10
private theorem n8467_0_0j0 : SpanFeatureComponent (atomOwner ⟨8467,by decide⟩) 133 (⟨2193447,3276800,by decide,by decide⟩ : ℚ) (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8467_0_0v (by simp) n8467_0_0t0
private theorem n8467_0_0j1 : SpanFeatureComponent (atomOwner ⟨8467,by decide⟩) 133 (⟨2193447,3276800,by decide,by decide⟩ : ℚ) (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8467_0_0v (by simp) n8467_0_0t1
private theorem n8467_0_0j2 : SpanFeatureComponent (atomOwner ⟨8467,by decide⟩) 133 (⟨2193447,3276800,by decide,by decide⟩ : ℚ) (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8467_0_0v (by simp) n8467_0_0t2
private theorem n8467_0_0j3 : SpanFeatureComponent (atomOwner ⟨8467,by decide⟩) 133 (⟨2193447,3276800,by decide,by decide⟩ : ℚ) (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8467_0_0v (by simp) n8467_0_0t3
private theorem n8467_0_0j5 : SpanFeatureComponent (atomOwner ⟨8467,by decide⟩) 133 (⟨2193447,3276800,by decide,by decide⟩ : ℚ) (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8467_0_0v (by simp) n8467_0_0t5
private theorem n8467_0_0j6 : SpanFeatureComponent (atomOwner ⟨8467,by decide⟩) 133 (⟨2193447,3276800,by decide,by decide⟩ : ℚ) (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8467_0_0v (fun _ => activeSpan133) n8467_0_0t6
private theorem n8467_0_0j7 : SpanFeatureComponent (atomOwner ⟨8467,by decide⟩) 133 (⟨2193447,3276800,by decide,by decide⟩ : ℚ) (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8467_0_0v (by simp) n8467_0_0t7
private theorem n8467_0_0j8 : SpanFeatureComponent (atomOwner ⟨8467,by decide⟩) 133 (⟨2193447,3276800,by decide,by decide⟩ : ℚ) (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8467_0_0v (by simp) n8467_0_0t8
private theorem n8467_0_0j9 : SpanFeatureComponent (atomOwner ⟨8467,by decide⟩) 133 (⟨2193447,3276800,by decide,by decide⟩ : ℚ) (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8467_0_0v (by simp) n8467_0_0t9
private theorem n8467_0_0j4 : SpanFeatureComponent (atomOwner ⟨8467,by decide⟩) 133 (⟨2193447,3276800,by decide,by decide⟩ : ℚ) (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8467_valid endpointValue8468_valid endpointPass8467_4
private theorem n8467_0_0j10 : SpanFeatureComponent (atomOwner ⟨8467,by decide⟩) 133 (⟨2193447,3276800,by decide,by decide⟩ : ℚ) (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8467_valid endpointValue8468_valid endpointPass8467_10
theorem atomReplay8467 : Numerics.SpanFeatureBounds (atomOwner ⟨8467,by decide⟩) (atomSpan ⟨8467,by decide⟩) (atomLeft ⟨8467,by decide⟩) (atomRight ⟨8467,by decide⟩) := by
  have hs : atomSpan ⟨8467,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8467,by decide⟩ = (⟨2193447,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8467,by decide⟩ = (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8467_0_0j0
  · exact n8467_0_0j1
  · exact n8467_0_0j2
  · exact n8467_0_0j3
  · exact n8467_0_0j4
  · exact n8467_0_0j5
  · exact n8467_0_0j6
  · exact n8467_0_0j7
  · exact n8467_0_0j8
  · exact n8467_0_0j9
  · exact n8467_0_0j10
private theorem n8468_0_0j0 : SpanFeatureComponent (atomOwner ⟨8468,by decide⟩) 133 (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8468_0_0v (by simp) n8468_0_0t0
private theorem n8468_0_0j1 : SpanFeatureComponent (atomOwner ⟨8468,by decide⟩) 133 (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8468_0_0v (by simp) n8468_0_0t1
private theorem n8468_0_0j2 : SpanFeatureComponent (atomOwner ⟨8468,by decide⟩) 133 (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8468_0_0v (by simp) n8468_0_0t2
private theorem n8468_0_0j3 : SpanFeatureComponent (atomOwner ⟨8468,by decide⟩) 133 (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8468_0_0v (by simp) n8468_0_0t3
private theorem n8468_0_0j5 : SpanFeatureComponent (atomOwner ⟨8468,by decide⟩) 133 (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8468_0_0v (by simp) n8468_0_0t5
private theorem n8468_0_0j6 : SpanFeatureComponent (atomOwner ⟨8468,by decide⟩) 133 (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8468_0_0v (fun _ => activeSpan133) n8468_0_0t6
private theorem n8468_0_0j7 : SpanFeatureComponent (atomOwner ⟨8468,by decide⟩) 133 (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8468_0_0v (by simp) n8468_0_0t7
private theorem n8468_0_0j8 : SpanFeatureComponent (atomOwner ⟨8468,by decide⟩) 133 (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8468_0_0v (by simp) n8468_0_0t8
private theorem n8468_0_0j9 : SpanFeatureComponent (atomOwner ⟨8468,by decide⟩) 133 (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8468_0_0v (by simp) n8468_0_0t9
private theorem n8468_0_0j4 : SpanFeatureComponent (atomOwner ⟨8468,by decide⟩) 133 (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8468_valid endpointValue8469_valid endpointPass8468_4
private theorem n8468_0_0j10 : SpanFeatureComponent (atomOwner ⟨8468,by decide⟩) 133 (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8468_valid endpointValue8469_valid endpointPass8468_10
theorem atomReplay8468 : Numerics.SpanFeatureBounds (atomOwner ⟨8468,by decide⟩) (atomSpan ⟨8468,by decide⟩) (atomLeft ⟨8468,by decide⟩) (atomRight ⟨8468,by decide⟩) := by
  have hs : atomSpan ⟨8468,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8468,by decide⟩ = (⟨30322513079,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8468,by decide⟩ = (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8468_0_0j0
  · exact n8468_0_0j1
  · exact n8468_0_0j2
  · exact n8468_0_0j3
  · exact n8468_0_0j4
  · exact n8468_0_0j5
  · exact n8468_0_0j6
  · exact n8468_0_0j7
  · exact n8468_0_0j8
  · exact n8468_0_0j9
  · exact n8468_0_0j10
private theorem n8469_0_0j0 : SpanFeatureComponent (atomOwner ⟨8469,by decide⟩) 133 (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8469_0_0v (by simp) n8469_0_0t0
private theorem n8469_0_0j1 : SpanFeatureComponent (atomOwner ⟨8469,by decide⟩) 133 (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8469_0_0v (by simp) n8469_0_0t1
private theorem n8469_0_0j2 : SpanFeatureComponent (atomOwner ⟨8469,by decide⟩) 133 (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8469_0_0v (by simp) n8469_0_0t2
private theorem n8469_0_0j3 : SpanFeatureComponent (atomOwner ⟨8469,by decide⟩) 133 (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8469_0_0v (by simp) n8469_0_0t3
private theorem n8469_0_0j5 : SpanFeatureComponent (atomOwner ⟨8469,by decide⟩) 133 (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8469_0_0v (by simp) n8469_0_0t5
private theorem n8469_0_0j6 : SpanFeatureComponent (atomOwner ⟨8469,by decide⟩) 133 (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8469_0_0v (fun _ => activeSpan133) n8469_0_0t6
private theorem n8469_0_0j7 : SpanFeatureComponent (atomOwner ⟨8469,by decide⟩) 133 (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8469_0_0v (by simp) n8469_0_0t7
private theorem n8469_0_0j8 : SpanFeatureComponent (atomOwner ⟨8469,by decide⟩) 133 (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8469_0_0v (by simp) n8469_0_0t8
private theorem n8469_0_0j9 : SpanFeatureComponent (atomOwner ⟨8469,by decide⟩) 133 (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8469_0_0v (by simp) n8469_0_0t9
private theorem n8469_0_0j4 : SpanFeatureComponent (atomOwner ⟨8469,by decide⟩) 133 (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8469_valid endpointValue8470_valid endpointPass8469_4
private theorem n8469_0_0j10 : SpanFeatureComponent (atomOwner ⟨8469,by decide⟩) 133 (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8469_valid endpointValue8470_valid endpointPass8469_10
theorem atomReplay8469 : Numerics.SpanFeatureBounds (atomOwner ⟨8469,by decide⟩) (atomSpan ⟨8469,by decide⟩) (atomLeft ⟨8469,by decide⟩) (atomRight ⟨8469,by decide⟩) := by
  have hs : atomSpan ⟨8469,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8469,by decide⟩ = (⟨3790351691,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8469,by decide⟩ = (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8469_0_0j0
  · exact n8469_0_0j1
  · exact n8469_0_0j2
  · exact n8469_0_0j3
  · exact n8469_0_0j4
  · exact n8469_0_0j5
  · exact n8469_0_0j6
  · exact n8469_0_0j7
  · exact n8469_0_0j8
  · exact n8469_0_0j9
  · exact n8469_0_0j10
private theorem n8470_0_0j0 : SpanFeatureComponent (atomOwner ⟨8470,by decide⟩) 133 (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) (⟨473803289,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8470_0_0v (by simp) n8470_0_0t0
private theorem n8470_0_0j1 : SpanFeatureComponent (atomOwner ⟨8470,by decide⟩) 133 (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) (⟨473803289,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8470_0_0v (by simp) n8470_0_0t1
private theorem n8470_0_0j2 : SpanFeatureComponent (atomOwner ⟨8470,by decide⟩) 133 (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) (⟨473803289,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8470_0_0v (by simp) n8470_0_0t2
private theorem n8470_0_0j3 : SpanFeatureComponent (atomOwner ⟨8470,by decide⟩) 133 (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) (⟨473803289,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8470_0_0v (by simp) n8470_0_0t3
private theorem n8470_0_0j5 : SpanFeatureComponent (atomOwner ⟨8470,by decide⟩) 133 (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) (⟨473803289,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8470_0_0v (by simp) n8470_0_0t5
private theorem n8470_0_0j6 : SpanFeatureComponent (atomOwner ⟨8470,by decide⟩) 133 (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) (⟨473803289,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8470_0_0v (fun _ => activeSpan133) n8470_0_0t6
private theorem n8470_0_0j7 : SpanFeatureComponent (atomOwner ⟨8470,by decide⟩) 133 (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) (⟨473803289,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8470_0_0v (by simp) n8470_0_0t7
private theorem n8470_0_0j8 : SpanFeatureComponent (atomOwner ⟨8470,by decide⟩) 133 (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) (⟨473803289,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8470_0_0v (by simp) n8470_0_0t8
private theorem n8470_0_0j9 : SpanFeatureComponent (atomOwner ⟨8470,by decide⟩) 133 (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) (⟨473803289,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8470_0_0v (by simp) n8470_0_0t9
private theorem n8470_0_0j4 : SpanFeatureComponent (atomOwner ⟨8470,by decide⟩) 133 (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) (⟨473803289,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8470_valid endpointValue8471_valid endpointPass8470_4
private theorem n8470_0_0j10 : SpanFeatureComponent (atomOwner ⟨8470,by decide⟩) 133 (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) (⟨473803289,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8470_valid endpointValue8471_valid endpointPass8470_10
theorem atomReplay8470 : Numerics.SpanFeatureBounds (atomOwner ⟨8470,by decide⟩) (atomSpan ⟨8470,by decide⟩) (atomLeft ⟨8470,by decide⟩) (atomRight ⟨8470,by decide⟩) := by
  have hs : atomSpan ⟨8470,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8470,by decide⟩ = (⟨1123078247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8470,by decide⟩ = (⟨473803289,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8470_0_0j0
  · exact n8470_0_0j1
  · exact n8470_0_0j2
  · exact n8470_0_0j3
  · exact n8470_0_0j4
  · exact n8470_0_0j5
  · exact n8470_0_0j6
  · exact n8470_0_0j7
  · exact n8470_0_0j8
  · exact n8470_0_0j9
  · exact n8470_0_0j10
private theorem n8471_0_0j0 : SpanFeatureComponent (atomOwner ⟨8471,by decide⟩) 133 (⟨473803289,707788800,by decide,by decide⟩ : ℚ) (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8471_0_0v (by simp) n8471_0_0t0
private theorem n8471_0_0j1 : SpanFeatureComponent (atomOwner ⟨8471,by decide⟩) 133 (⟨473803289,707788800,by decide,by decide⟩ : ℚ) (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8471_0_0v (by simp) n8471_0_0t1
private theorem n8471_0_0j2 : SpanFeatureComponent (atomOwner ⟨8471,by decide⟩) 133 (⟨473803289,707788800,by decide,by decide⟩ : ℚ) (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8471_0_0v (by simp) n8471_0_0t2
private theorem n8471_0_0j3 : SpanFeatureComponent (atomOwner ⟨8471,by decide⟩) 133 (⟨473803289,707788800,by decide,by decide⟩ : ℚ) (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8471_0_0v (by simp) n8471_0_0t3
private theorem n8471_0_0j5 : SpanFeatureComponent (atomOwner ⟨8471,by decide⟩) 133 (⟨473803289,707788800,by decide,by decide⟩ : ℚ) (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8471_0_0v (by simp) n8471_0_0t5
private theorem n8471_0_0j6 : SpanFeatureComponent (atomOwner ⟨8471,by decide⟩) 133 (⟨473803289,707788800,by decide,by decide⟩ : ℚ) (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8471_0_0v (fun _ => activeSpan133) n8471_0_0t6
private theorem n8471_0_0j7 : SpanFeatureComponent (atomOwner ⟨8471,by decide⟩) 133 (⟨473803289,707788800,by decide,by decide⟩ : ℚ) (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8471_0_0v (by simp) n8471_0_0t7
private theorem n8471_0_0j8 : SpanFeatureComponent (atomOwner ⟨8471,by decide⟩) 133 (⟨473803289,707788800,by decide,by decide⟩ : ℚ) (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8471_0_0v (by simp) n8471_0_0t8
private theorem n8471_0_0j9 : SpanFeatureComponent (atomOwner ⟨8471,by decide⟩) 133 (⟨473803289,707788800,by decide,by decide⟩ : ℚ) (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8471_0_0v (by simp) n8471_0_0t9
private theorem n8471_0_0j4 : SpanFeatureComponent (atomOwner ⟨8471,by decide⟩) 133 (⟨473803289,707788800,by decide,by decide⟩ : ℚ) (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8471_valid endpointValue8472_valid endpointPass8471_4
private theorem n8471_0_0j10 : SpanFeatureComponent (atomOwner ⟨8471,by decide⟩) 133 (⟨473803289,707788800,by decide,by decide⟩ : ℚ) (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8471_valid endpointValue8472_valid endpointPass8471_10
theorem atomReplay8471 : Numerics.SpanFeatureBounds (atomOwner ⟨8471,by decide⟩) (atomSpan ⟨8471,by decide⟩) (atomLeft ⟨8471,by decide⟩) (atomRight ⟨8471,by decide⟩) := by
  have hs : atomSpan ⟨8471,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8471,by decide⟩ = (⟨473803289,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8471,by decide⟩ = (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8471_0_0j0
  · exact n8471_0_0j1
  · exact n8471_0_0j2
  · exact n8471_0_0j3
  · exact n8471_0_0j4
  · exact n8471_0_0j5
  · exact n8471_0_0j6
  · exact n8471_0_0j7
  · exact n8471_0_0j8
  · exact n8471_0_0j9
  · exact n8471_0_0j10
private theorem n8472_0_0j0 : SpanFeatureComponent (atomOwner ⟨8472,by decide⟩) 133 (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) (⟨140388899,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8472_0_0v (by simp) n8472_0_0t0
private theorem n8472_0_0j1 : SpanFeatureComponent (atomOwner ⟨8472,by decide⟩) 133 (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) (⟨140388899,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8472_0_0v (by simp) n8472_0_0t1
private theorem n8472_0_0j2 : SpanFeatureComponent (atomOwner ⟨8472,by decide⟩) 133 (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) (⟨140388899,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8472_0_0v (by simp) n8472_0_0t2
private theorem n8472_0_0j3 : SpanFeatureComponent (atomOwner ⟨8472,by decide⟩) 133 (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) (⟨140388899,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8472_0_0v (by simp) n8472_0_0t3
private theorem n8472_0_0j5 : SpanFeatureComponent (atomOwner ⟨8472,by decide⟩) 133 (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) (⟨140388899,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8472_0_0v (by simp) n8472_0_0t5
private theorem n8472_0_0j6 : SpanFeatureComponent (atomOwner ⟨8472,by decide⟩) 133 (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) (⟨140388899,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8472_0_0v (fun _ => activeSpan133) n8472_0_0t6
private theorem n8472_0_0j7 : SpanFeatureComponent (atomOwner ⟨8472,by decide⟩) 133 (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) (⟨140388899,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8472_0_0v (by simp) n8472_0_0t7
private theorem n8472_0_0j8 : SpanFeatureComponent (atomOwner ⟨8472,by decide⟩) 133 (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) (⟨140388899,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8472_0_0v (by simp) n8472_0_0t8
private theorem n8472_0_0j9 : SpanFeatureComponent (atomOwner ⟨8472,by decide⟩) 133 (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) (⟨140388899,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8472_0_0v (by simp) n8472_0_0t9
private theorem n8472_0_0j4 : SpanFeatureComponent (atomOwner ⟨8472,by decide⟩) 133 (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) (⟨140388899,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8472_valid endpointValue8473_valid endpointPass8472_4
private theorem n8472_0_0j10 : SpanFeatureComponent (atomOwner ⟨8472,by decide⟩) 133 (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) (⟨140388899,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8472_valid endpointValue8473_valid endpointPass8472_10
theorem atomReplay8472 : Numerics.SpanFeatureBounds (atomOwner ⟨8472,by decide⟩) (atomSpan ⟨8472,by decide⟩) (atomLeft ⟨8472,by decide⟩) (atomRight ⟨8472,by decide⟩) := by
  have hs : atomSpan ⟨8472,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8472,by decide⟩ = (⟨30323707003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8472,by decide⟩ = (⟨140388899,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8472_0_0j0
  · exact n8472_0_0j1
  · exact n8472_0_0j2
  · exact n8472_0_0j3
  · exact n8472_0_0j4
  · exact n8472_0_0j5
  · exact n8472_0_0j6
  · exact n8472_0_0j7
  · exact n8472_0_0j8
  · exact n8472_0_0j9
  · exact n8472_0_0j10
private theorem n8473_0_0j0 : SpanFeatureComponent (atomOwner ⟨8473,by decide⟩) 133 (⟨140388899,209715200,by decide,by decide⟩ : ℚ) (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8473_0_0v (by simp) n8473_0_0t0
private theorem n8473_0_0j1 : SpanFeatureComponent (atomOwner ⟨8473,by decide⟩) 133 (⟨140388899,209715200,by decide,by decide⟩ : ℚ) (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8473_0_0v (by simp) n8473_0_0t1
private theorem n8473_0_0j2 : SpanFeatureComponent (atomOwner ⟨8473,by decide⟩) 133 (⟨140388899,209715200,by decide,by decide⟩ : ℚ) (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8473_0_0v (by simp) n8473_0_0t2
private theorem n8473_0_0j3 : SpanFeatureComponent (atomOwner ⟨8473,by decide⟩) 133 (⟨140388899,209715200,by decide,by decide⟩ : ℚ) (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8473_0_0v (by simp) n8473_0_0t3
private theorem n8473_0_0j5 : SpanFeatureComponent (atomOwner ⟨8473,by decide⟩) 133 (⟨140388899,209715200,by decide,by decide⟩ : ℚ) (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8473_0_0v (by simp) n8473_0_0t5
private theorem n8473_0_0j6 : SpanFeatureComponent (atomOwner ⟨8473,by decide⟩) 133 (⟨140388899,209715200,by decide,by decide⟩ : ℚ) (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8473_0_0v (fun _ => activeSpan133) n8473_0_0t6
private theorem n8473_0_0j7 : SpanFeatureComponent (atomOwner ⟨8473,by decide⟩) 133 (⟨140388899,209715200,by decide,by decide⟩ : ℚ) (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8473_0_0v (by simp) n8473_0_0t7
private theorem n8473_0_0j8 : SpanFeatureComponent (atomOwner ⟨8473,by decide⟩) 133 (⟨140388899,209715200,by decide,by decide⟩ : ℚ) (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8473_0_0v (by simp) n8473_0_0t8
private theorem n8473_0_0j9 : SpanFeatureComponent (atomOwner ⟨8473,by decide⟩) 133 (⟨140388899,209715200,by decide,by decide⟩ : ℚ) (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8473_0_0v (by simp) n8473_0_0t9
private theorem n8473_0_0j4 : SpanFeatureComponent (atomOwner ⟨8473,by decide⟩) 133 (⟨140388899,209715200,by decide,by decide⟩ : ℚ) (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8473_valid endpointValue8474_valid endpointPass8473_4
private theorem n8473_0_0j10 : SpanFeatureComponent (atomOwner ⟨8473,by decide⟩) 133 (⟨140388899,209715200,by decide,by decide⟩ : ℚ) (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8473_valid endpointValue8474_valid endpointPass8473_10
theorem atomReplay8473 : Numerics.SpanFeatureBounds (atomOwner ⟨8473,by decide⟩) (atomSpan ⟨8473,by decide⟩) (atomLeft ⟨8473,by decide⟩) (atomRight ⟨8473,by decide⟩) := by
  have hs : atomSpan ⟨8473,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8473,by decide⟩ = (⟨140388899,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8473,by decide⟩ = (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8473_0_0j0
  · exact n8473_0_0j1
  · exact n8473_0_0j2
  · exact n8473_0_0j3
  · exact n8473_0_0j4
  · exact n8473_0_0j5
  · exact n8473_0_0j6
  · exact n8473_0_0j7
  · exact n8473_0_0j8
  · exact n8473_0_0j9
  · exact n8473_0_0j10
private theorem n8474_0_0j0 : SpanFeatureComponent (atomOwner ⟨8474,by decide⟩) 133 (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) (⟨925433,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8474_0_0v (by simp) n8474_0_0t0
private theorem n8474_0_0j1 : SpanFeatureComponent (atomOwner ⟨8474,by decide⟩) 133 (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) (⟨925433,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8474_0_0v (by simp) n8474_0_0t1
private theorem n8474_0_0j2 : SpanFeatureComponent (atomOwner ⟨8474,by decide⟩) 133 (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) (⟨925433,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8474_0_0v (by simp) n8474_0_0t2
private theorem n8474_0_0j3 : SpanFeatureComponent (atomOwner ⟨8474,by decide⟩) 133 (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) (⟨925433,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8474_0_0v (by simp) n8474_0_0t3
private theorem n8474_0_0j5 : SpanFeatureComponent (atomOwner ⟨8474,by decide⟩) 133 (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) (⟨925433,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8474_0_0v (by simp) n8474_0_0t5
private theorem n8474_0_0j6 : SpanFeatureComponent (atomOwner ⟨8474,by decide⟩) 133 (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) (⟨925433,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8474_0_0v (fun _ => activeSpan133) n8474_0_0t6
private theorem n8474_0_0j7 : SpanFeatureComponent (atomOwner ⟨8474,by decide⟩) 133 (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) (⟨925433,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8474_0_0v (by simp) n8474_0_0t7
private theorem n8474_0_0j8 : SpanFeatureComponent (atomOwner ⟨8474,by decide⟩) 133 (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) (⟨925433,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8474_0_0v (by simp) n8474_0_0t8
private theorem n8474_0_0j9 : SpanFeatureComponent (atomOwner ⟨8474,by decide⟩) 133 (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) (⟨925433,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8474_0_0v (by simp) n8474_0_0t9
private theorem n8474_0_0j4 : SpanFeatureComponent (atomOwner ⟨8474,by decide⟩) 133 (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) (⟨925433,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8474_valid endpointValue8475_valid endpointPass8474_4
private theorem n8474_0_0j10 : SpanFeatureComponent (atomOwner ⟨8474,by decide⟩) 133 (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) (⟨925433,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8474_valid endpointValue8475_valid endpointPass8474_10
theorem atomReplay8474 : Numerics.SpanFeatureBounds (atomOwner ⟨8474,by decide⟩) (atomSpan ⟨8474,by decide⟩) (atomLeft ⟨8474,by decide⟩) (atomRight ⟨8474,by decide⟩) := by
  have hs : atomSpan ⟨8474,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8474,by decide⟩ = (⟨30324296033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8474,by decide⟩ = (⟨925433,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8474_0_0j0
  · exact n8474_0_0j1
  · exact n8474_0_0j2
  · exact n8474_0_0j3
  · exact n8474_0_0j4
  · exact n8474_0_0j5
  · exact n8474_0_0j6
  · exact n8474_0_0j7
  · exact n8474_0_0j8
  · exact n8474_0_0j9
  · exact n8474_0_0j10
private theorem n8475_0_0j0 : SpanFeatureComponent (atomOwner ⟨8475,by decide⟩) 133 (⟨925433,1382400,by decide,by decide⟩ : ℚ) (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8475_0_0v (by simp) n8475_0_0t0
private theorem n8475_0_0j1 : SpanFeatureComponent (atomOwner ⟨8475,by decide⟩) 133 (⟨925433,1382400,by decide,by decide⟩ : ℚ) (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8475_0_0v (by simp) n8475_0_0t1
private theorem n8475_0_0j2 : SpanFeatureComponent (atomOwner ⟨8475,by decide⟩) 133 (⟨925433,1382400,by decide,by decide⟩ : ℚ) (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8475_0_0v (by simp) n8475_0_0t2
private theorem n8475_0_0j3 : SpanFeatureComponent (atomOwner ⟨8475,by decide⟩) 133 (⟨925433,1382400,by decide,by decide⟩ : ℚ) (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8475_0_0v (by simp) n8475_0_0t3
private theorem n8475_0_0j5 : SpanFeatureComponent (atomOwner ⟨8475,by decide⟩) 133 (⟨925433,1382400,by decide,by decide⟩ : ℚ) (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8475_0_0v (by simp) n8475_0_0t5
private theorem n8475_0_0j6 : SpanFeatureComponent (atomOwner ⟨8475,by decide⟩) 133 (⟨925433,1382400,by decide,by decide⟩ : ℚ) (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8475_0_0v (fun _ => activeSpan133) n8475_0_0t6
private theorem n8475_0_0j7 : SpanFeatureComponent (atomOwner ⟨8475,by decide⟩) 133 (⟨925433,1382400,by decide,by decide⟩ : ℚ) (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8475_0_0v (by simp) n8475_0_0t7
private theorem n8475_0_0j8 : SpanFeatureComponent (atomOwner ⟨8475,by decide⟩) 133 (⟨925433,1382400,by decide,by decide⟩ : ℚ) (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8475_0_0v (by simp) n8475_0_0t8
private theorem n8475_0_0j9 : SpanFeatureComponent (atomOwner ⟨8475,by decide⟩) 133 (⟨925433,1382400,by decide,by decide⟩ : ℚ) (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8475_0_0v (by simp) n8475_0_0t9
private theorem n8475_0_0j4 : SpanFeatureComponent (atomOwner ⟨8475,by decide⟩) 133 (⟨925433,1382400,by decide,by decide⟩ : ℚ) (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8475_valid endpointValue8476_valid endpointPass8475_4
private theorem n8475_0_0j10 : SpanFeatureComponent (atomOwner ⟨8475,by decide⟩) 133 (⟨925433,1382400,by decide,by decide⟩ : ℚ) (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8475_valid endpointValue8476_valid endpointPass8475_10
theorem atomReplay8475 : Numerics.SpanFeatureBounds (atomOwner ⟨8475,by decide⟩) (atomSpan ⟨8475,by decide⟩) (atomLeft ⟨8475,by decide⟩) (atomRight ⟨8475,by decide⟩) := by
  have hs : atomSpan ⟨8475,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8475,by decide⟩ = (⟨925433,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8475,by decide⟩ = (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8475_0_0j0
  · exact n8475_0_0j1
  · exact n8475_0_0j2
  · exact n8475_0_0j3
  · exact n8475_0_0j4
  · exact n8475_0_0j5
  · exact n8475_0_0j6
  · exact n8475_0_0j7
  · exact n8475_0_0j8
  · exact n8475_0_0j9
  · exact n8475_0_0j10
private theorem n8476_0_0j0 : SpanFeatureComponent (atomOwner ⟨8476,by decide⟩) 133 (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8476_0_0v (by simp) n8476_0_0t0
private theorem n8476_0_0j1 : SpanFeatureComponent (atomOwner ⟨8476,by decide⟩) 133 (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8476_0_0v (by simp) n8476_0_0t1
private theorem n8476_0_0j2 : SpanFeatureComponent (atomOwner ⟨8476,by decide⟩) 133 (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8476_0_0v (by simp) n8476_0_0t2
private theorem n8476_0_0j3 : SpanFeatureComponent (atomOwner ⟨8476,by decide⟩) 133 (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8476_0_0v (by simp) n8476_0_0t3
private theorem n8476_0_0j5 : SpanFeatureComponent (atomOwner ⟨8476,by decide⟩) 133 (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8476_0_0v (by simp) n8476_0_0t5
private theorem n8476_0_0j6 : SpanFeatureComponent (atomOwner ⟨8476,by decide⟩) 133 (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8476_0_0v (fun _ => activeSpan133) n8476_0_0t6
private theorem n8476_0_0j7 : SpanFeatureComponent (atomOwner ⟨8476,by decide⟩) 133 (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8476_0_0v (by simp) n8476_0_0t7
private theorem n8476_0_0j8 : SpanFeatureComponent (atomOwner ⟨8476,by decide⟩) 133 (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8476_0_0v (by simp) n8476_0_0t8
private theorem n8476_0_0j9 : SpanFeatureComponent (atomOwner ⟨8476,by decide⟩) 133 (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8476_0_0v (by simp) n8476_0_0t9
private theorem n8476_0_0j4 : SpanFeatureComponent (atomOwner ⟨8476,by decide⟩) 133 (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8476_valid endpointValue8477_valid endpointPass8476_4
private theorem n8476_0_0j10 : SpanFeatureComponent (atomOwner ⟨8476,by decide⟩) 133 (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8476_valid endpointValue8477_valid endpointPass8476_10
theorem atomReplay8476 : Numerics.SpanFeatureBounds (atomOwner ⟨8476,by decide⟩) (atomSpan ⟨8476,by decide⟩) (atomLeft ⟨8476,by decide⟩) (atomRight ⟨8476,by decide⟩) := by
  have hs : atomSpan ⟨8476,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8476,by decide⟩ = (⟨1123143693,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8476,by decide⟩ = (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8476_0_0j0
  · exact n8476_0_0j1
  · exact n8476_0_0j2
  · exact n8476_0_0j3
  · exact n8476_0_0j4
  · exact n8476_0_0j5
  · exact n8476_0_0j6
  · exact n8476_0_0j7
  · exact n8476_0_0j8
  · exact n8476_0_0j9
  · exact n8476_0_0j10
private theorem n8477_0_0j0 : SpanFeatureComponent (atomOwner ⟨8477,by decide⟩) 133 (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8477_0_0v (by simp) n8477_0_0t0
private theorem n8477_0_0j1 : SpanFeatureComponent (atomOwner ⟨8477,by decide⟩) 133 (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8477_0_0v (by simp) n8477_0_0t1
private theorem n8477_0_0j2 : SpanFeatureComponent (atomOwner ⟨8477,by decide⟩) 133 (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8477_0_0v (by simp) n8477_0_0t2
private theorem n8477_0_0j3 : SpanFeatureComponent (atomOwner ⟨8477,by decide⟩) 133 (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8477_0_0v (by simp) n8477_0_0t3
private theorem n8477_0_0j5 : SpanFeatureComponent (atomOwner ⟨8477,by decide⟩) 133 (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8477_0_0v (by simp) n8477_0_0t5
private theorem n8477_0_0j6 : SpanFeatureComponent (atomOwner ⟨8477,by decide⟩) 133 (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8477_0_0v (fun _ => activeSpan133) n8477_0_0t6
private theorem n8477_0_0j7 : SpanFeatureComponent (atomOwner ⟨8477,by decide⟩) 133 (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8477_0_0v (by simp) n8477_0_0t7
private theorem n8477_0_0j8 : SpanFeatureComponent (atomOwner ⟨8477,by decide⟩) 133 (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8477_0_0v (by simp) n8477_0_0t8
private theorem n8477_0_0j9 : SpanFeatureComponent (atomOwner ⟨8477,by decide⟩) 133 (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8477_0_0v (by simp) n8477_0_0t9
private theorem n8477_0_0j4 : SpanFeatureComponent (atomOwner ⟨8477,by decide⟩) 133 (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8477_valid endpointValue8478_valid endpointPass8477_4
private theorem n8477_0_0j10 : SpanFeatureComponent (atomOwner ⟨8477,by decide⟩) 133 (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8477_valid endpointValue8478_valid endpointPass8477_10
theorem atomReplay8477 : Numerics.SpanFeatureBounds (atomOwner ⟨8477,by decide⟩) (atomSpan ⟨8477,by decide⟩) (atomLeft ⟨8477,by decide⟩) (atomRight ⟨8477,by decide⟩) := by
  have hs : atomSpan ⟨8477,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8477,by decide⟩ = (⟨3790646191,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8477,by decide⟩ = (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8477_0_0j0
  · exact n8477_0_0j1
  · exact n8477_0_0j2
  · exact n8477_0_0j3
  · exact n8477_0_0j4
  · exact n8477_0_0j5
  · exact n8477_0_0j6
  · exact n8477_0_0j7
  · exact n8477_0_0j8
  · exact n8477_0_0j9
  · exact n8477_0_0j10
private theorem n8478_0_0j0 : SpanFeatureComponent (atomOwner ⟨8478,by decide⟩) 133 (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) (⟨17549621,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8478_0_0v (by simp) n8478_0_0t0
private theorem n8478_0_0j1 : SpanFeatureComponent (atomOwner ⟨8478,by decide⟩) 133 (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) (⟨17549621,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8478_0_0v (by simp) n8478_0_0t1
private theorem n8478_0_0j2 : SpanFeatureComponent (atomOwner ⟨8478,by decide⟩) 133 (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) (⟨17549621,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8478_0_0v (by simp) n8478_0_0t2
private theorem n8478_0_0j3 : SpanFeatureComponent (atomOwner ⟨8478,by decide⟩) 133 (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) (⟨17549621,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8478_0_0v (by simp) n8478_0_0t3
private theorem n8478_0_0j5 : SpanFeatureComponent (atomOwner ⟨8478,by decide⟩) 133 (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) (⟨17549621,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8478_0_0v (by simp) n8478_0_0t5
private theorem n8478_0_0j6 : SpanFeatureComponent (atomOwner ⟨8478,by decide⟩) 133 (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) (⟨17549621,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8478_0_0v (fun _ => activeSpan133) n8478_0_0t6
private theorem n8478_0_0j7 : SpanFeatureComponent (atomOwner ⟨8478,by decide⟩) 133 (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) (⟨17549621,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8478_0_0v (by simp) n8478_0_0t7
private theorem n8478_0_0j8 : SpanFeatureComponent (atomOwner ⟨8478,by decide⟩) 133 (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) (⟨17549621,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8478_0_0v (by simp) n8478_0_0t8
private theorem n8478_0_0j9 : SpanFeatureComponent (atomOwner ⟨8478,by decide⟩) 133 (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) (⟨17549621,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8478_0_0v (by simp) n8478_0_0t9
private theorem n8478_0_0j4 : SpanFeatureComponent (atomOwner ⟨8478,by decide⟩) 133 (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) (⟨17549621,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8478_valid endpointValue8479_valid endpointPass8478_4
private theorem n8478_0_0j10 : SpanFeatureComponent (atomOwner ⟨8478,by decide⟩) 133 (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) (⟨17549621,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8478_valid endpointValue8479_valid endpointPass8478_10
theorem atomReplay8478 : Numerics.SpanFeatureBounds (atomOwner ⟨8478,by decide⟩) (atomSpan ⟨8478,by decide⟩) (atomLeft ⟨8478,by decide⟩) (atomRight ⟨8478,by decide⟩) := by
  have hs : atomSpan ⟨8478,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8478,by decide⟩ = (⟨30325457989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8478,by decide⟩ = (⟨17549621,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8478_0_0j0
  · exact n8478_0_0j1
  · exact n8478_0_0j2
  · exact n8478_0_0j3
  · exact n8478_0_0j4
  · exact n8478_0_0j5
  · exact n8478_0_0j6
  · exact n8478_0_0j7
  · exact n8478_0_0j8
  · exact n8478_0_0j9
  · exact n8478_0_0j10
private theorem n8479_0_0j0 : SpanFeatureComponent (atomOwner ⟨8479,by decide⟩) 133 (⟨17549621,26214400,by decide,by decide⟩ : ℚ) (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8479_0_0v (by simp) n8479_0_0t0
private theorem n8479_0_0j1 : SpanFeatureComponent (atomOwner ⟨8479,by decide⟩) 133 (⟨17549621,26214400,by decide,by decide⟩ : ℚ) (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8479_0_0v (by simp) n8479_0_0t1
private theorem n8479_0_0j2 : SpanFeatureComponent (atomOwner ⟨8479,by decide⟩) 133 (⟨17549621,26214400,by decide,by decide⟩ : ℚ) (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8479_0_0v (by simp) n8479_0_0t2
private theorem n8479_0_0j3 : SpanFeatureComponent (atomOwner ⟨8479,by decide⟩) 133 (⟨17549621,26214400,by decide,by decide⟩ : ℚ) (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8479_0_0v (by simp) n8479_0_0t3
private theorem n8479_0_0j5 : SpanFeatureComponent (atomOwner ⟨8479,by decide⟩) 133 (⟨17549621,26214400,by decide,by decide⟩ : ℚ) (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8479_0_0v (by simp) n8479_0_0t5
private theorem n8479_0_0j6 : SpanFeatureComponent (atomOwner ⟨8479,by decide⟩) 133 (⟨17549621,26214400,by decide,by decide⟩ : ℚ) (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8479_0_0v (fun _ => activeSpan133) n8479_0_0t6
private theorem n8479_0_0j7 : SpanFeatureComponent (atomOwner ⟨8479,by decide⟩) 133 (⟨17549621,26214400,by decide,by decide⟩ : ℚ) (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8479_0_0v (by simp) n8479_0_0t7
private theorem n8479_0_0j8 : SpanFeatureComponent (atomOwner ⟨8479,by decide⟩) 133 (⟨17549621,26214400,by decide,by decide⟩ : ℚ) (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8479_0_0v (by simp) n8479_0_0t8
private theorem n8479_0_0j9 : SpanFeatureComponent (atomOwner ⟨8479,by decide⟩) 133 (⟨17549621,26214400,by decide,by decide⟩ : ℚ) (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8479_0_0v (by simp) n8479_0_0t9
private theorem n8479_0_0j4 : SpanFeatureComponent (atomOwner ⟨8479,by decide⟩) 133 (⟨17549621,26214400,by decide,by decide⟩ : ℚ) (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8479_valid endpointValue8480_valid endpointPass8479_4
private theorem n8479_0_0j10 : SpanFeatureComponent (atomOwner ⟨8479,by decide⟩) 133 (⟨17549621,26214400,by decide,by decide⟩ : ℚ) (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8479_valid endpointValue8480_valid endpointPass8479_10
theorem atomReplay8479 : Numerics.SpanFeatureBounds (atomOwner ⟨8479,by decide⟩) (atomSpan ⟨8479,by decide⟩) (atomLeft ⟨8479,by decide⟩) (atomRight ⟨8479,by decide⟩) := by
  have hs : atomSpan ⟨8479,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8479,by decide⟩ = (⟨17549621,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8479,by decide⟩ = (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8479_0_0j0
  · exact n8479_0_0j1
  · exact n8479_0_0j2
  · exact n8479_0_0j3
  · exact n8479_0_0j4
  · exact n8479_0_0j5
  · exact n8479_0_0j6
  · exact n8479_0_0j7
  · exact n8479_0_0j8
  · exact n8479_0_0j9
  · exact n8479_0_0j10

theorem replayPart264 : CoversIndices AtomReplayed 8448 8480 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8448 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8448
  · intro h
    exact atomReplay8449
  · intro h
    exact atomReplay8450
  · intro h
    exact atomReplay8451
  · intro h
    exact atomReplay8452
  · intro h
    exact atomReplay8453
  · intro h
    exact atomReplay8454
  · intro h
    exact atomReplay8455
  · intro h
    exact atomReplay8456
  · intro h
    exact atomReplay8457
  · intro h
    exact atomReplay8458
  · intro h
    exact atomReplay8459
  · intro h
    exact atomReplay8460
  · intro h
    exact atomReplay8461
  · intro h
    exact atomReplay8462
  · intro h
    exact atomReplay8463
  · intro h
    exact atomReplay8464
  · intro h
    exact atomReplay8465
  · intro h
    exact atomReplay8466
  · intro h
    exact atomReplay8467
  · intro h
    exact atomReplay8468
  · intro h
    exact atomReplay8469
  · intro h
    exact atomReplay8470
  · intro h
    exact atomReplay8471
  · intro h
    exact atomReplay8472
  · intro h
    exact atomReplay8473
  · intro h
    exact atomReplay8474
  · intro h
    exact atomReplay8475
  · intro h
    exact atomReplay8476
  · intro h
    exact atomReplay8477
  · intro h
    exact atomReplay8478
  · intro h
    exact atomReplay8479
end Frankl.CertificateFeature
