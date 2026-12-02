import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part252
import Frankl.CertificateFeatureReplay.Part250
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8064_0_0j0 : SpanFeatureComponent (atomOwner ⟨8064,by decide⟩) 133 (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) (⟨139633759,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8064_0_0v (by simp) n8064_0_0t0
private theorem n8064_0_0j1 : SpanFeatureComponent (atomOwner ⟨8064,by decide⟩) 133 (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) (⟨139633759,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8064_0_0v (by simp) n8064_0_0t1
private theorem n8064_0_0j2 : SpanFeatureComponent (atomOwner ⟨8064,by decide⟩) 133 (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) (⟨139633759,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8064_0_0v (by simp) n8064_0_0t2
private theorem n8064_0_0j3 : SpanFeatureComponent (atomOwner ⟨8064,by decide⟩) 133 (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) (⟨139633759,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8064_0_0v (by simp) n8064_0_0t3
private theorem n8064_0_0j5 : SpanFeatureComponent (atomOwner ⟨8064,by decide⟩) 133 (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) (⟨139633759,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8064_0_0v (by simp) n8064_0_0t5
private theorem n8064_0_0j6 : SpanFeatureComponent (atomOwner ⟨8064,by decide⟩) 133 (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) (⟨139633759,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8064_0_0v (fun _ => activeSpan133) n8064_0_0t6
private theorem n8064_0_0j7 : SpanFeatureComponent (atomOwner ⟨8064,by decide⟩) 133 (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) (⟨139633759,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8064_0_0v (by simp) n8064_0_0t7
private theorem n8064_0_0j8 : SpanFeatureComponent (atomOwner ⟨8064,by decide⟩) 133 (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) (⟨139633759,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8064_0_0v (by simp) n8064_0_0t8
private theorem n8064_0_0j9 : SpanFeatureComponent (atomOwner ⟨8064,by decide⟩) 133 (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) (⟨139633759,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8064_0_0v (by simp) n8064_0_0t9
private theorem n8064_0_0j4 : SpanFeatureComponent (atomOwner ⟨8064,by decide⟩) 133 (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) (⟨139633759,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8064_valid endpointValue8065_valid endpointPass8064_4
private theorem n8064_0_0j10 : SpanFeatureComponent (atomOwner ⟨8064,by decide⟩) 133 (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) (⟨139633759,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8064_valid endpointValue8065_valid endpointPass8064_10
theorem atomReplay8064 : Numerics.SpanFeatureBounds (atomOwner ⟨8064,by decide⟩) (atomSpan ⟨8064,by decide⟩) (atomLeft ⟨8064,by decide⟩) (atomRight ⟨8064,by decide⟩) := by
  have hs : atomSpan ⟨8064,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8064,by decide⟩ = (⟨30160553923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8064,by decide⟩ = (⟨139633759,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8064_0_0j0
  · exact n8064_0_0j1
  · exact n8064_0_0j2
  · exact n8064_0_0j3
  · exact n8064_0_0j4
  · exact n8064_0_0j5
  · exact n8064_0_0j6
  · exact n8064_0_0j7
  · exact n8064_0_0j8
  · exact n8064_0_0j9
  · exact n8064_0_0j10
private theorem n8065_0_0j0 : SpanFeatureComponent (atomOwner ⟨8065,by decide⟩) 133 (⟨139633759,209715200,by decide,by decide⟩ : ℚ) (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8065_0_0v (by simp) n8065_0_0t0
private theorem n8065_0_0j1 : SpanFeatureComponent (atomOwner ⟨8065,by decide⟩) 133 (⟨139633759,209715200,by decide,by decide⟩ : ℚ) (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8065_0_0v (by simp) n8065_0_0t1
private theorem n8065_0_0j2 : SpanFeatureComponent (atomOwner ⟨8065,by decide⟩) 133 (⟨139633759,209715200,by decide,by decide⟩ : ℚ) (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8065_0_0v (by simp) n8065_0_0t2
private theorem n8065_0_0j3 : SpanFeatureComponent (atomOwner ⟨8065,by decide⟩) 133 (⟨139633759,209715200,by decide,by decide⟩ : ℚ) (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8065_0_0v (by simp) n8065_0_0t3
private theorem n8065_0_0j5 : SpanFeatureComponent (atomOwner ⟨8065,by decide⟩) 133 (⟨139633759,209715200,by decide,by decide⟩ : ℚ) (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8065_0_0v (by simp) n8065_0_0t5
private theorem n8065_0_0j6 : SpanFeatureComponent (atomOwner ⟨8065,by decide⟩) 133 (⟨139633759,209715200,by decide,by decide⟩ : ℚ) (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8065_0_0v (fun _ => activeSpan133) n8065_0_0t6
private theorem n8065_0_0j7 : SpanFeatureComponent (atomOwner ⟨8065,by decide⟩) 133 (⟨139633759,209715200,by decide,by decide⟩ : ℚ) (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8065_0_0v (by simp) n8065_0_0t7
private theorem n8065_0_0j8 : SpanFeatureComponent (atomOwner ⟨8065,by decide⟩) 133 (⟨139633759,209715200,by decide,by decide⟩ : ℚ) (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8065_0_0v (by simp) n8065_0_0t8
private theorem n8065_0_0j9 : SpanFeatureComponent (atomOwner ⟨8065,by decide⟩) 133 (⟨139633759,209715200,by decide,by decide⟩ : ℚ) (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8065_0_0v (by simp) n8065_0_0t9
private theorem n8065_0_0j4 : SpanFeatureComponent (atomOwner ⟨8065,by decide⟩) 133 (⟨139633759,209715200,by decide,by decide⟩ : ℚ) (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8065_valid endpointValue8066_valid endpointPass8065_4
private theorem n8065_0_0j10 : SpanFeatureComponent (atomOwner ⟨8065,by decide⟩) 133 (⟨139633759,209715200,by decide,by decide⟩ : ℚ) (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8065_valid endpointValue8066_valid endpointPass8065_10
theorem atomReplay8065 : Numerics.SpanFeatureBounds (atomOwner ⟨8065,by decide⟩) (atomSpan ⟨8065,by decide⟩) (atomLeft ⟨8065,by decide⟩) (atomRight ⟨8065,by decide⟩) := by
  have hs : atomSpan ⟨8065,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8065,by decide⟩ = (⟨139633759,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8065,by decide⟩ = (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8065_0_0j0
  · exact n8065_0_0j1
  · exact n8065_0_0j2
  · exact n8065_0_0j3
  · exact n8065_0_0j4
  · exact n8065_0_0j5
  · exact n8065_0_0j6
  · exact n8065_0_0j7
  · exact n8065_0_0j8
  · exact n8065_0_0j9
  · exact n8065_0_0j10
private theorem n8066_0_0j0 : SpanFeatureComponent (atomOwner ⟨8066,by decide⟩) 133 (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) (⟨58909319,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8066_0_0v (by simp) n8066_0_0t0
private theorem n8066_0_0j1 : SpanFeatureComponent (atomOwner ⟨8066,by decide⟩) 133 (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) (⟨58909319,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8066_0_0v (by simp) n8066_0_0t1
private theorem n8066_0_0j2 : SpanFeatureComponent (atomOwner ⟨8066,by decide⟩) 133 (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) (⟨58909319,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8066_0_0v (by simp) n8066_0_0t2
private theorem n8066_0_0j3 : SpanFeatureComponent (atomOwner ⟨8066,by decide⟩) 133 (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) (⟨58909319,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8066_0_0v (by simp) n8066_0_0t3
private theorem n8066_0_0j5 : SpanFeatureComponent (atomOwner ⟨8066,by decide⟩) 133 (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) (⟨58909319,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8066_0_0v (by simp) n8066_0_0t5
private theorem n8066_0_0j6 : SpanFeatureComponent (atomOwner ⟨8066,by decide⟩) 133 (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) (⟨58909319,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8066_0_0v (fun _ => activeSpan133) n8066_0_0t6
private theorem n8066_0_0j7 : SpanFeatureComponent (atomOwner ⟨8066,by decide⟩) 133 (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) (⟨58909319,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8066_0_0v (by simp) n8066_0_0t7
private theorem n8066_0_0j8 : SpanFeatureComponent (atomOwner ⟨8066,by decide⟩) 133 (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) (⟨58909319,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8066_0_0v (by simp) n8066_0_0t8
private theorem n8066_0_0j9 : SpanFeatureComponent (atomOwner ⟨8066,by decide⟩) 133 (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) (⟨58909319,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8066_0_0v (by simp) n8066_0_0t9
private theorem n8066_0_0j4 : SpanFeatureComponent (atomOwner ⟨8066,by decide⟩) 133 (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) (⟨58909319,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8066_valid endpointValue8067_valid endpointPass8066_4
private theorem n8066_0_0j10 : SpanFeatureComponent (atomOwner ⟨8066,by decide⟩) 133 (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) (⟨58909319,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8066_valid endpointValue8067_valid endpointPass8066_10
theorem atomReplay8066 : Numerics.SpanFeatureBounds (atomOwner ⟨8066,by decide⟩) (atomSpan ⟨8066,by decide⟩) (atomLeft ⟨8066,by decide⟩) (atomRight ⟨8066,by decide⟩) := by
  have hs : atomSpan ⟨8066,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8066,by decide⟩ = (⟨30161231081,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8066,by decide⟩ = (⟨58909319,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8066_0_0j0
  · exact n8066_0_0j1
  · exact n8066_0_0j2
  · exact n8066_0_0j3
  · exact n8066_0_0j4
  · exact n8066_0_0j5
  · exact n8066_0_0j6
  · exact n8066_0_0j7
  · exact n8066_0_0j8
  · exact n8066_0_0j9
  · exact n8066_0_0j10
private theorem n8067_0_0j0 : SpanFeatureComponent (atomOwner ⟨8067,by decide⟩) 133 (⟨58909319,88473600,by decide,by decide⟩ : ℚ) (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8067_0_0v (by simp) n8067_0_0t0
private theorem n8067_0_0j1 : SpanFeatureComponent (atomOwner ⟨8067,by decide⟩) 133 (⟨58909319,88473600,by decide,by decide⟩ : ℚ) (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8067_0_0v (by simp) n8067_0_0t1
private theorem n8067_0_0j2 : SpanFeatureComponent (atomOwner ⟨8067,by decide⟩) 133 (⟨58909319,88473600,by decide,by decide⟩ : ℚ) (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8067_0_0v (by simp) n8067_0_0t2
private theorem n8067_0_0j3 : SpanFeatureComponent (atomOwner ⟨8067,by decide⟩) 133 (⟨58909319,88473600,by decide,by decide⟩ : ℚ) (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8067_0_0v (by simp) n8067_0_0t3
private theorem n8067_0_0j5 : SpanFeatureComponent (atomOwner ⟨8067,by decide⟩) 133 (⟨58909319,88473600,by decide,by decide⟩ : ℚ) (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8067_0_0v (by simp) n8067_0_0t5
private theorem n8067_0_0j6 : SpanFeatureComponent (atomOwner ⟨8067,by decide⟩) 133 (⟨58909319,88473600,by decide,by decide⟩ : ℚ) (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8067_0_0v (fun _ => activeSpan133) n8067_0_0t6
private theorem n8067_0_0j7 : SpanFeatureComponent (atomOwner ⟨8067,by decide⟩) 133 (⟨58909319,88473600,by decide,by decide⟩ : ℚ) (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8067_0_0v (by simp) n8067_0_0t7
private theorem n8067_0_0j8 : SpanFeatureComponent (atomOwner ⟨8067,by decide⟩) 133 (⟨58909319,88473600,by decide,by decide⟩ : ℚ) (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8067_0_0v (by simp) n8067_0_0t8
private theorem n8067_0_0j9 : SpanFeatureComponent (atomOwner ⟨8067,by decide⟩) 133 (⟨58909319,88473600,by decide,by decide⟩ : ℚ) (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8067_0_0v (by simp) n8067_0_0t9
private theorem n8067_0_0j4 : SpanFeatureComponent (atomOwner ⟨8067,by decide⟩) 133 (⟨58909319,88473600,by decide,by decide⟩ : ℚ) (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8067_valid endpointValue8068_valid endpointPass8067_4
private theorem n8067_0_0j10 : SpanFeatureComponent (atomOwner ⟨8067,by decide⟩) 133 (⟨58909319,88473600,by decide,by decide⟩ : ℚ) (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8067_valid endpointValue8068_valid endpointPass8067_10
theorem atomReplay8067 : Numerics.SpanFeatureBounds (atomOwner ⟨8067,by decide⟩) (atomSpan ⟨8067,by decide⟩) (atomLeft ⟨8067,by decide⟩) (atomRight ⟨8067,by decide⟩) := by
  have hs : atomSpan ⟨8067,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8067,by decide⟩ = (⟨58909319,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8067,by decide⟩ = (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8067_0_0j0
  · exact n8067_0_0j1
  · exact n8067_0_0j2
  · exact n8067_0_0j3
  · exact n8067_0_0j4
  · exact n8067_0_0j5
  · exact n8067_0_0j6
  · exact n8067_0_0j7
  · exact n8067_0_0j8
  · exact n8067_0_0j9
  · exact n8067_0_0j10
private theorem n8068_0_0j0 : SpanFeatureComponent (atomOwner ⟨8068,by decide⟩) 133 (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8068_0_0v (by simp) n8068_0_0t0
private theorem n8068_0_0j1 : SpanFeatureComponent (atomOwner ⟨8068,by decide⟩) 133 (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8068_0_0v (by simp) n8068_0_0t1
private theorem n8068_0_0j2 : SpanFeatureComponent (atomOwner ⟨8068,by decide⟩) 133 (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8068_0_0v (by simp) n8068_0_0t2
private theorem n8068_0_0j3 : SpanFeatureComponent (atomOwner ⟨8068,by decide⟩) 133 (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8068_0_0v (by simp) n8068_0_0t3
private theorem n8068_0_0j5 : SpanFeatureComponent (atomOwner ⟨8068,by decide⟩) 133 (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8068_0_0v (by simp) n8068_0_0t5
private theorem n8068_0_0j6 : SpanFeatureComponent (atomOwner ⟨8068,by decide⟩) 133 (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8068_0_0v (fun _ => activeSpan133) n8068_0_0t6
private theorem n8068_0_0j7 : SpanFeatureComponent (atomOwner ⟨8068,by decide⟩) 133 (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8068_0_0v (by simp) n8068_0_0t7
private theorem n8068_0_0j8 : SpanFeatureComponent (atomOwner ⟨8068,by decide⟩) 133 (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8068_0_0v (by simp) n8068_0_0t8
private theorem n8068_0_0j9 : SpanFeatureComponent (atomOwner ⟨8068,by decide⟩) 133 (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8068_0_0v (by simp) n8068_0_0t9
private theorem n8068_0_0j4 : SpanFeatureComponent (atomOwner ⟨8068,by decide⟩) 133 (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8068_valid endpointValue8069_valid endpointPass8068_4
private theorem n8068_0_0j10 : SpanFeatureComponent (atomOwner ⟨8068,by decide⟩) 133 (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8068_valid endpointValue8069_valid endpointPass8068_10
theorem atomReplay8068 : Numerics.SpanFeatureBounds (atomOwner ⟨8068,by decide⟩) (atomSpan ⟨8068,by decide⟩) (atomLeft ⟨8068,by decide⟩) (atomRight ⟨8068,by decide⟩) := by
  have hs : atomSpan ⟨8068,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8068,by decide⟩ = (⟨1117107877,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8068,by decide⟩ = (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8068_0_0j0
  · exact n8068_0_0j1
  · exact n8068_0_0j2
  · exact n8068_0_0j3
  · exact n8068_0_0j4
  · exact n8068_0_0j5
  · exact n8068_0_0j6
  · exact n8068_0_0j7
  · exact n8068_0_0j8
  · exact n8068_0_0j9
  · exact n8068_0_0j10
private theorem n8069_0_0j0 : SpanFeatureComponent (atomOwner ⟨8069,by decide⟩) 133 (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8069_0_0v (by simp) n8069_0_0t0
private theorem n8069_0_0j1 : SpanFeatureComponent (atomOwner ⟨8069,by decide⟩) 133 (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8069_0_0v (by simp) n8069_0_0t1
private theorem n8069_0_0j2 : SpanFeatureComponent (atomOwner ⟨8069,by decide⟩) 133 (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8069_0_0v (by simp) n8069_0_0t2
private theorem n8069_0_0j3 : SpanFeatureComponent (atomOwner ⟨8069,by decide⟩) 133 (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8069_0_0v (by simp) n8069_0_0t3
private theorem n8069_0_0j5 : SpanFeatureComponent (atomOwner ⟨8069,by decide⟩) 133 (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8069_0_0v (by simp) n8069_0_0t5
private theorem n8069_0_0j6 : SpanFeatureComponent (atomOwner ⟨8069,by decide⟩) 133 (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8069_0_0v (fun _ => activeSpan133) n8069_0_0t6
private theorem n8069_0_0j7 : SpanFeatureComponent (atomOwner ⟨8069,by decide⟩) 133 (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8069_0_0v (by simp) n8069_0_0t7
private theorem n8069_0_0j8 : SpanFeatureComponent (atomOwner ⟨8069,by decide⟩) 133 (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8069_0_0v (by simp) n8069_0_0t8
private theorem n8069_0_0j9 : SpanFeatureComponent (atomOwner ⟨8069,by decide⟩) 133 (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8069_0_0v (by simp) n8069_0_0t9
private theorem n8069_0_0j4 : SpanFeatureComponent (atomOwner ⟨8069,by decide⟩) 133 (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8069_valid endpointValue8070_valid endpointPass8069_4
private theorem n8069_0_0j10 : SpanFeatureComponent (atomOwner ⟨8069,by decide⟩) 133 (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8069_valid endpointValue8070_valid endpointPass8069_10
theorem atomReplay8069 : Numerics.SpanFeatureBounds (atomOwner ⟨8069,by decide⟩) (atomSpan ⟨8069,by decide⟩) (atomLeft ⟨8069,by decide⟩) (atomRight ⟨8069,by decide⟩) := by
  have hs : atomSpan ⟨8069,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8069,by decide⟩ = (⟨3770281891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8069,by decide⟩ = (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8069_0_0j0
  · exact n8069_0_0j1
  · exact n8069_0_0j2
  · exact n8069_0_0j3
  · exact n8069_0_0j4
  · exact n8069_0_0j5
  · exact n8069_0_0j6
  · exact n8069_0_0j7
  · exact n8069_0_0j8
  · exact n8069_0_0j9
  · exact n8069_0_0j10
private theorem n8070_0_0j0 : SpanFeatureComponent (atomOwner ⟨8070,by decide⟩) 133 (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) (⟨17455407,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8070_0_0v (by simp) n8070_0_0t0
private theorem n8070_0_0j1 : SpanFeatureComponent (atomOwner ⟨8070,by decide⟩) 133 (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) (⟨17455407,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8070_0_0v (by simp) n8070_0_0t1
private theorem n8070_0_0j2 : SpanFeatureComponent (atomOwner ⟨8070,by decide⟩) 133 (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) (⟨17455407,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8070_0_0v (by simp) n8070_0_0t2
private theorem n8070_0_0j3 : SpanFeatureComponent (atomOwner ⟨8070,by decide⟩) 133 (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) (⟨17455407,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8070_0_0v (by simp) n8070_0_0t3
private theorem n8070_0_0j5 : SpanFeatureComponent (atomOwner ⟨8070,by decide⟩) 133 (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) (⟨17455407,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8070_0_0v (by simp) n8070_0_0t5
private theorem n8070_0_0j6 : SpanFeatureComponent (atomOwner ⟨8070,by decide⟩) 133 (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) (⟨17455407,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8070_0_0v (fun _ => activeSpan133) n8070_0_0t6
private theorem n8070_0_0j7 : SpanFeatureComponent (atomOwner ⟨8070,by decide⟩) 133 (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) (⟨17455407,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8070_0_0v (by simp) n8070_0_0t7
private theorem n8070_0_0j8 : SpanFeatureComponent (atomOwner ⟨8070,by decide⟩) 133 (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) (⟨17455407,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8070_0_0v (by simp) n8070_0_0t8
private theorem n8070_0_0j9 : SpanFeatureComponent (atomOwner ⟨8070,by decide⟩) 133 (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) (⟨17455407,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8070_0_0v (by simp) n8070_0_0t9
private theorem n8070_0_0j4 : SpanFeatureComponent (atomOwner ⟨8070,by decide⟩) 133 (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) (⟨17455407,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8070_valid endpointValue8071_valid endpointPass8070_4
private theorem n8070_0_0j10 : SpanFeatureComponent (atomOwner ⟨8070,by decide⟩) 133 (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) (⟨17455407,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8070_valid endpointValue8071_valid endpointPass8070_10
theorem atomReplay8070 : Numerics.SpanFeatureBounds (atomOwner ⟨8070,by decide⟩) (atomSpan ⟨8070,by decide⟩) (atomLeft ⟨8070,by decide⟩) (atomRight ⟨8070,by decide⟩) := by
  have hs : atomSpan ⟨8070,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8070,by decide⟩ = (⟨30162598669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8070,by decide⟩ = (⟨17455407,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8070_0_0j0
  · exact n8070_0_0j1
  · exact n8070_0_0j2
  · exact n8070_0_0j3
  · exact n8070_0_0j4
  · exact n8070_0_0j5
  · exact n8070_0_0j6
  · exact n8070_0_0j7
  · exact n8070_0_0j8
  · exact n8070_0_0j9
  · exact n8070_0_0j10
private theorem n8071_0_0j0 : SpanFeatureComponent (atomOwner ⟨8071,by decide⟩) 133 (⟨17455407,26214400,by decide,by decide⟩ : ℚ) (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8071_0_0v (by simp) n8071_0_0t0
private theorem n8071_0_0j1 : SpanFeatureComponent (atomOwner ⟨8071,by decide⟩) 133 (⟨17455407,26214400,by decide,by decide⟩ : ℚ) (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8071_0_0v (by simp) n8071_0_0t1
private theorem n8071_0_0j2 : SpanFeatureComponent (atomOwner ⟨8071,by decide⟩) 133 (⟨17455407,26214400,by decide,by decide⟩ : ℚ) (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8071_0_0v (by simp) n8071_0_0t2
private theorem n8071_0_0j3 : SpanFeatureComponent (atomOwner ⟨8071,by decide⟩) 133 (⟨17455407,26214400,by decide,by decide⟩ : ℚ) (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8071_0_0v (by simp) n8071_0_0t3
private theorem n8071_0_0j5 : SpanFeatureComponent (atomOwner ⟨8071,by decide⟩) 133 (⟨17455407,26214400,by decide,by decide⟩ : ℚ) (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8071_0_0v (by simp) n8071_0_0t5
private theorem n8071_0_0j6 : SpanFeatureComponent (atomOwner ⟨8071,by decide⟩) 133 (⟨17455407,26214400,by decide,by decide⟩ : ℚ) (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8071_0_0v (fun _ => activeSpan133) n8071_0_0t6
private theorem n8071_0_0j7 : SpanFeatureComponent (atomOwner ⟨8071,by decide⟩) 133 (⟨17455407,26214400,by decide,by decide⟩ : ℚ) (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8071_0_0v (by simp) n8071_0_0t7
private theorem n8071_0_0j8 : SpanFeatureComponent (atomOwner ⟨8071,by decide⟩) 133 (⟨17455407,26214400,by decide,by decide⟩ : ℚ) (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8071_0_0v (by simp) n8071_0_0t8
private theorem n8071_0_0j9 : SpanFeatureComponent (atomOwner ⟨8071,by decide⟩) 133 (⟨17455407,26214400,by decide,by decide⟩ : ℚ) (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8071_0_0v (by simp) n8071_0_0t9
private theorem n8071_0_0j4 : SpanFeatureComponent (atomOwner ⟨8071,by decide⟩) 133 (⟨17455407,26214400,by decide,by decide⟩ : ℚ) (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8071_valid endpointValue8072_valid endpointPass8071_4
private theorem n8071_0_0j10 : SpanFeatureComponent (atomOwner ⟨8071,by decide⟩) 133 (⟨17455407,26214400,by decide,by decide⟩ : ℚ) (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8071_valid endpointValue8072_valid endpointPass8071_10
theorem atomReplay8071 : Numerics.SpanFeatureBounds (atomOwner ⟨8071,by decide⟩) (atomSpan ⟨8071,by decide⟩) (atomLeft ⟨8071,by decide⟩) (atomRight ⟨8071,by decide⟩) := by
  have hs : atomSpan ⟨8071,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8071,by decide⟩ = (⟨17455407,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8071,by decide⟩ = (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8071_0_0j0
  · exact n8071_0_0j1
  · exact n8071_0_0j2
  · exact n8071_0_0j3
  · exact n8071_0_0j4
  · exact n8071_0_0j5
  · exact n8071_0_0j6
  · exact n8071_0_0j7
  · exact n8071_0_0j8
  · exact n8071_0_0j9
  · exact n8071_0_0j10
private theorem n8072_0_0j0 : SpanFeatureComponent (atomOwner ⟨8072,by decide⟩) 133 (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8072_0_0v (by simp) n8072_0_0t0
private theorem n8072_0_0j1 : SpanFeatureComponent (atomOwner ⟨8072,by decide⟩) 133 (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8072_0_0v (by simp) n8072_0_0t1
private theorem n8072_0_0j2 : SpanFeatureComponent (atomOwner ⟨8072,by decide⟩) 133 (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8072_0_0v (by simp) n8072_0_0t2
private theorem n8072_0_0j3 : SpanFeatureComponent (atomOwner ⟨8072,by decide⟩) 133 (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8072_0_0v (by simp) n8072_0_0t3
private theorem n8072_0_0j5 : SpanFeatureComponent (atomOwner ⟨8072,by decide⟩) 133 (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8072_0_0v (by simp) n8072_0_0t5
private theorem n8072_0_0j6 : SpanFeatureComponent (atomOwner ⟨8072,by decide⟩) 133 (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8072_0_0v (fun _ => activeSpan133) n8072_0_0t6
private theorem n8072_0_0j7 : SpanFeatureComponent (atomOwner ⟨8072,by decide⟩) 133 (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8072_0_0v (by simp) n8072_0_0t7
private theorem n8072_0_0j8 : SpanFeatureComponent (atomOwner ⟨8072,by decide⟩) 133 (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8072_0_0v (by simp) n8072_0_0t8
private theorem n8072_0_0j9 : SpanFeatureComponent (atomOwner ⟨8072,by decide⟩) 133 (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8072_0_0v (by simp) n8072_0_0t9
private theorem n8072_0_0j4 : SpanFeatureComponent (atomOwner ⟨8072,by decide⟩) 133 (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8072_valid endpointValue8073_valid endpointPass8072_4
private theorem n8072_0_0j10 : SpanFeatureComponent (atomOwner ⟨8072,by decide⟩) 133 (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8072_valid endpointValue8073_valid endpointPass8072_10
theorem atomReplay8072 : Numerics.SpanFeatureBounds (atomOwner ⟨8072,by decide⟩) (atomSpan ⟨8072,by decide⟩) (atomLeft ⟨8072,by decide⟩) (atomRight ⟨8072,by decide⟩) := by
  have hs : atomSpan ⟨8072,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8072,by decide⟩ = (⟨30163289003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8072,by decide⟩ = (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8072_0_0j0
  · exact n8072_0_0j1
  · exact n8072_0_0j2
  · exact n8072_0_0j3
  · exact n8072_0_0j4
  · exact n8072_0_0j5
  · exact n8072_0_0j6
  · exact n8072_0_0j7
  · exact n8072_0_0j8
  · exact n8072_0_0j9
  · exact n8072_0_0j10
private theorem n8073_0_0j0 : SpanFeatureComponent (atomOwner ⟨8073,by decide⟩) 133 (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8073_0_0v (by simp) n8073_0_0t0
private theorem n8073_0_0j1 : SpanFeatureComponent (atomOwner ⟨8073,by decide⟩) 133 (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8073_0_0v (by simp) n8073_0_0t1
private theorem n8073_0_0j2 : SpanFeatureComponent (atomOwner ⟨8073,by decide⟩) 133 (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8073_0_0v (by simp) n8073_0_0t2
private theorem n8073_0_0j3 : SpanFeatureComponent (atomOwner ⟨8073,by decide⟩) 133 (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8073_0_0v (by simp) n8073_0_0t3
private theorem n8073_0_0j5 : SpanFeatureComponent (atomOwner ⟨8073,by decide⟩) 133 (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8073_0_0v (by simp) n8073_0_0t5
private theorem n8073_0_0j6 : SpanFeatureComponent (atomOwner ⟨8073,by decide⟩) 133 (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8073_0_0v (fun _ => activeSpan133) n8073_0_0t6
private theorem n8073_0_0j7 : SpanFeatureComponent (atomOwner ⟨8073,by decide⟩) 133 (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8073_0_0v (by simp) n8073_0_0t7
private theorem n8073_0_0j8 : SpanFeatureComponent (atomOwner ⟨8073,by decide⟩) 133 (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8073_0_0v (by simp) n8073_0_0t8
private theorem n8073_0_0j9 : SpanFeatureComponent (atomOwner ⟨8073,by decide⟩) 133 (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8073_0_0v (by simp) n8073_0_0t9
private theorem n8073_0_0j4 : SpanFeatureComponent (atomOwner ⟨8073,by decide⟩) 133 (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8073_valid endpointValue8074_valid endpointPass8073_4
private theorem n8073_0_0j10 : SpanFeatureComponent (atomOwner ⟨8073,by decide⟩) 133 (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8073_valid endpointValue8074_valid endpointPass8073_10
theorem atomReplay8073 : Numerics.SpanFeatureBounds (atomOwner ⟨8073,by decide⟩) (atomSpan ⟨8073,by decide⟩) (atomLeft ⟨8073,by decide⟩) (atomRight ⟨8073,by decide⟩) := by
  have hs : atomSpan ⟨8073,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8073,by decide⟩ = (⟨3770454473,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8073,by decide⟩ = (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8073_0_0j0
  · exact n8073_0_0j1
  · exact n8073_0_0j2
  · exact n8073_0_0j3
  · exact n8073_0_0j4
  · exact n8073_0_0j5
  · exact n8073_0_0j6
  · exact n8073_0_0j7
  · exact n8073_0_0j8
  · exact n8073_0_0j9
  · exact n8073_0_0j10
private theorem n8074_0_0j0 : SpanFeatureComponent (atomOwner ⟨8074,by decide⟩) 133 (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) (⟨7364339,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8074_0_0v (by simp) n8074_0_0t0
private theorem n8074_0_0j1 : SpanFeatureComponent (atomOwner ⟨8074,by decide⟩) 133 (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) (⟨7364339,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8074_0_0v (by simp) n8074_0_0t1
private theorem n8074_0_0j2 : SpanFeatureComponent (atomOwner ⟨8074,by decide⟩) 133 (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) (⟨7364339,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8074_0_0v (by simp) n8074_0_0t2
private theorem n8074_0_0j3 : SpanFeatureComponent (atomOwner ⟨8074,by decide⟩) 133 (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) (⟨7364339,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8074_0_0v (by simp) n8074_0_0t3
private theorem n8074_0_0j5 : SpanFeatureComponent (atomOwner ⟨8074,by decide⟩) 133 (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) (⟨7364339,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8074_0_0v (by simp) n8074_0_0t5
private theorem n8074_0_0j6 : SpanFeatureComponent (atomOwner ⟨8074,by decide⟩) 133 (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) (⟨7364339,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8074_0_0v (fun _ => activeSpan133) n8074_0_0t6
private theorem n8074_0_0j7 : SpanFeatureComponent (atomOwner ⟨8074,by decide⟩) 133 (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) (⟨7364339,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8074_0_0v (by simp) n8074_0_0t7
private theorem n8074_0_0j8 : SpanFeatureComponent (atomOwner ⟨8074,by decide⟩) 133 (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) (⟨7364339,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8074_0_0v (by simp) n8074_0_0t8
private theorem n8074_0_0j9 : SpanFeatureComponent (atomOwner ⟨8074,by decide⟩) 133 (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) (⟨7364339,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8074_0_0v (by simp) n8074_0_0t9
private theorem n8074_0_0j4 : SpanFeatureComponent (atomOwner ⟨8074,by decide⟩) 133 (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) (⟨7364339,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8074_valid endpointValue8075_valid endpointPass8074_4
private theorem n8074_0_0j10 : SpanFeatureComponent (atomOwner ⟨8074,by decide⟩) 133 (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) (⟨7364339,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8074_valid endpointValue8075_valid endpointPass8074_10
theorem atomReplay8074 : Numerics.SpanFeatureBounds (atomOwner ⟨8074,by decide⟩) (atomSpan ⟨8074,by decide⟩) (atomLeft ⟨8074,by decide⟩) (atomRight ⟨8074,by decide⟩) := by
  have hs : atomSpan ⟨8074,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8074,by decide⟩ = (⟨1117184579,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8074,by decide⟩ = (⟨7364339,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8074_0_0j0
  · exact n8074_0_0j1
  · exact n8074_0_0j2
  · exact n8074_0_0j3
  · exact n8074_0_0j4
  · exact n8074_0_0j5
  · exact n8074_0_0j6
  · exact n8074_0_0j7
  · exact n8074_0_0j8
  · exact n8074_0_0j9
  · exact n8074_0_0j10
private theorem n8075_0_0j0 : SpanFeatureComponent (atomOwner ⟨8075,by decide⟩) 133 (⟨7364339,11059200,by decide,by decide⟩ : ℚ) (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8075_0_0v (by simp) n8075_0_0t0
private theorem n8075_0_0j1 : SpanFeatureComponent (atomOwner ⟨8075,by decide⟩) 133 (⟨7364339,11059200,by decide,by decide⟩ : ℚ) (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8075_0_0v (by simp) n8075_0_0t1
private theorem n8075_0_0j2 : SpanFeatureComponent (atomOwner ⟨8075,by decide⟩) 133 (⟨7364339,11059200,by decide,by decide⟩ : ℚ) (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8075_0_0v (by simp) n8075_0_0t2
private theorem n8075_0_0j3 : SpanFeatureComponent (atomOwner ⟨8075,by decide⟩) 133 (⟨7364339,11059200,by decide,by decide⟩ : ℚ) (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8075_0_0v (by simp) n8075_0_0t3
private theorem n8075_0_0j5 : SpanFeatureComponent (atomOwner ⟨8075,by decide⟩) 133 (⟨7364339,11059200,by decide,by decide⟩ : ℚ) (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8075_0_0v (by simp) n8075_0_0t5
private theorem n8075_0_0j6 : SpanFeatureComponent (atomOwner ⟨8075,by decide⟩) 133 (⟨7364339,11059200,by decide,by decide⟩ : ℚ) (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8075_0_0v (fun _ => activeSpan133) n8075_0_0t6
private theorem n8075_0_0j7 : SpanFeatureComponent (atomOwner ⟨8075,by decide⟩) 133 (⟨7364339,11059200,by decide,by decide⟩ : ℚ) (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8075_0_0v (by simp) n8075_0_0t7
private theorem n8075_0_0j8 : SpanFeatureComponent (atomOwner ⟨8075,by decide⟩) 133 (⟨7364339,11059200,by decide,by decide⟩ : ℚ) (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8075_0_0v (by simp) n8075_0_0t8
private theorem n8075_0_0j9 : SpanFeatureComponent (atomOwner ⟨8075,by decide⟩) 133 (⟨7364339,11059200,by decide,by decide⟩ : ℚ) (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8075_0_0v (by simp) n8075_0_0t9
private theorem n8075_0_0j4 : SpanFeatureComponent (atomOwner ⟨8075,by decide⟩) 133 (⟨7364339,11059200,by decide,by decide⟩ : ℚ) (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8075_valid endpointValue8076_valid endpointPass8075_4
private theorem n8075_0_0j10 : SpanFeatureComponent (atomOwner ⟨8075,by decide⟩) 133 (⟨7364339,11059200,by decide,by decide⟩ : ℚ) (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8075_valid endpointValue8076_valid endpointPass8075_10
theorem atomReplay8075 : Numerics.SpanFeatureBounds (atomOwner ⟨8075,by decide⟩) (atomSpan ⟨8075,by decide⟩) (atomLeft ⟨8075,by decide⟩) (atomRight ⟨8075,by decide⟩) := by
  have hs : atomSpan ⟨8075,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8075,by decide⟩ = (⟨7364339,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8075,by decide⟩ = (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8075_0_0j0
  · exact n8075_0_0j1
  · exact n8075_0_0j2
  · exact n8075_0_0j3
  · exact n8075_0_0j4
  · exact n8075_0_0j5
  · exact n8075_0_0j6
  · exact n8075_0_0j7
  · exact n8075_0_0j8
  · exact n8075_0_0j9
  · exact n8075_0_0j10
private theorem n8076_0_0j0 : SpanFeatureComponent (atomOwner ⟨8076,by decide⟩) 133 (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) (⟨139652933,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8076_0_0v (by simp) n8076_0_0t0
private theorem n8076_0_0j1 : SpanFeatureComponent (atomOwner ⟨8076,by decide⟩) 133 (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) (⟨139652933,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8076_0_0v (by simp) n8076_0_0t1
private theorem n8076_0_0j2 : SpanFeatureComponent (atomOwner ⟨8076,by decide⟩) 133 (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) (⟨139652933,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8076_0_0v (by simp) n8076_0_0t2
private theorem n8076_0_0j3 : SpanFeatureComponent (atomOwner ⟨8076,by decide⟩) 133 (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) (⟨139652933,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8076_0_0v (by simp) n8076_0_0t3
private theorem n8076_0_0j5 : SpanFeatureComponent (atomOwner ⟨8076,by decide⟩) 133 (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) (⟨139652933,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8076_0_0v (by simp) n8076_0_0t5
private theorem n8076_0_0j6 : SpanFeatureComponent (atomOwner ⟨8076,by decide⟩) 133 (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) (⟨139652933,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8076_0_0v (fun _ => activeSpan133) n8076_0_0t6
private theorem n8076_0_0j7 : SpanFeatureComponent (atomOwner ⟨8076,by decide⟩) 133 (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) (⟨139652933,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8076_0_0v (by simp) n8076_0_0t7
private theorem n8076_0_0j8 : SpanFeatureComponent (atomOwner ⟨8076,by decide⟩) 133 (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) (⟨139652933,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8076_0_0v (by simp) n8076_0_0t8
private theorem n8076_0_0j9 : SpanFeatureComponent (atomOwner ⟨8076,by decide⟩) 133 (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) (⟨139652933,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8076_0_0v (by simp) n8076_0_0t9
private theorem n8076_0_0j4 : SpanFeatureComponent (atomOwner ⟨8076,by decide⟩) 133 (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) (⟨139652933,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8076_valid endpointValue8077_valid endpointPass8076_4
private theorem n8076_0_0j10 : SpanFeatureComponent (atomOwner ⟨8076,by decide⟩) 133 (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) (⟨139652933,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8076_valid endpointValue8077_valid endpointPass8076_10
theorem atomReplay8076 : Numerics.SpanFeatureBounds (atomOwner ⟨8076,by decide⟩) (atomSpan ⟨8076,by decide⟩) (atomLeft ⟨8076,by decide⟩) (atomRight ⟨8076,by decide⟩) := by
  have hs : atomSpan ⟨8076,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8076,by decide⟩ = (⟨30164682511,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8076,by decide⟩ = (⟨139652933,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8076_0_0j0
  · exact n8076_0_0j1
  · exact n8076_0_0j2
  · exact n8076_0_0j3
  · exact n8076_0_0j4
  · exact n8076_0_0j5
  · exact n8076_0_0j6
  · exact n8076_0_0j7
  · exact n8076_0_0j8
  · exact n8076_0_0j9
  · exact n8076_0_0j10
private theorem n8077_0_0j0 : SpanFeatureComponent (atomOwner ⟨8077,by decide⟩) 133 (⟨139652933,209715200,by decide,by decide⟩ : ℚ) (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8077_0_0v (by simp) n8077_0_0t0
private theorem n8077_0_0j1 : SpanFeatureComponent (atomOwner ⟨8077,by decide⟩) 133 (⟨139652933,209715200,by decide,by decide⟩ : ℚ) (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8077_0_0v (by simp) n8077_0_0t1
private theorem n8077_0_0j2 : SpanFeatureComponent (atomOwner ⟨8077,by decide⟩) 133 (⟨139652933,209715200,by decide,by decide⟩ : ℚ) (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8077_0_0v (by simp) n8077_0_0t2
private theorem n8077_0_0j3 : SpanFeatureComponent (atomOwner ⟨8077,by decide⟩) 133 (⟨139652933,209715200,by decide,by decide⟩ : ℚ) (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8077_0_0v (by simp) n8077_0_0t3
private theorem n8077_0_0j5 : SpanFeatureComponent (atomOwner ⟨8077,by decide⟩) 133 (⟨139652933,209715200,by decide,by decide⟩ : ℚ) (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8077_0_0v (by simp) n8077_0_0t5
private theorem n8077_0_0j6 : SpanFeatureComponent (atomOwner ⟨8077,by decide⟩) 133 (⟨139652933,209715200,by decide,by decide⟩ : ℚ) (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8077_0_0v (fun _ => activeSpan133) n8077_0_0t6
private theorem n8077_0_0j7 : SpanFeatureComponent (atomOwner ⟨8077,by decide⟩) 133 (⟨139652933,209715200,by decide,by decide⟩ : ℚ) (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8077_0_0v (by simp) n8077_0_0t7
private theorem n8077_0_0j8 : SpanFeatureComponent (atomOwner ⟨8077,by decide⟩) 133 (⟨139652933,209715200,by decide,by decide⟩ : ℚ) (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8077_0_0v (by simp) n8077_0_0t8
private theorem n8077_0_0j9 : SpanFeatureComponent (atomOwner ⟨8077,by decide⟩) 133 (⟨139652933,209715200,by decide,by decide⟩ : ℚ) (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8077_0_0v (by simp) n8077_0_0t9
private theorem n8077_0_0j4 : SpanFeatureComponent (atomOwner ⟨8077,by decide⟩) 133 (⟨139652933,209715200,by decide,by decide⟩ : ℚ) (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8077_valid endpointValue8078_valid endpointPass8077_4
private theorem n8077_0_0j10 : SpanFeatureComponent (atomOwner ⟨8077,by decide⟩) 133 (⟨139652933,209715200,by decide,by decide⟩ : ℚ) (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8077_valid endpointValue8078_valid endpointPass8077_10
theorem atomReplay8077 : Numerics.SpanFeatureBounds (atomOwner ⟨8077,by decide⟩) (atomSpan ⟨8077,by decide⟩) (atomLeft ⟨8077,by decide⟩) (atomRight ⟨8077,by decide⟩) := by
  have hs : atomSpan ⟨8077,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8077,by decide⟩ = (⟨139652933,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8077,by decide⟩ = (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8077_0_0j0
  · exact n8077_0_0j1
  · exact n8077_0_0j2
  · exact n8077_0_0j3
  · exact n8077_0_0j4
  · exact n8077_0_0j5
  · exact n8077_0_0j6
  · exact n8077_0_0j7
  · exact n8077_0_0j8
  · exact n8077_0_0j9
  · exact n8077_0_0j10
private theorem n8078_0_0j0 : SpanFeatureComponent (atomOwner ⟨8078,by decide⟩) 133 (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) (⟨471339667,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8078_0_0v (by simp) n8078_0_0t0
private theorem n8078_0_0j1 : SpanFeatureComponent (atomOwner ⟨8078,by decide⟩) 133 (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) (⟨471339667,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8078_0_0v (by simp) n8078_0_0t1
private theorem n8078_0_0j2 : SpanFeatureComponent (atomOwner ⟨8078,by decide⟩) 133 (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) (⟨471339667,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8078_0_0v (by simp) n8078_0_0t2
private theorem n8078_0_0j3 : SpanFeatureComponent (atomOwner ⟨8078,by decide⟩) 133 (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) (⟨471339667,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8078_0_0v (by simp) n8078_0_0t3
private theorem n8078_0_0j5 : SpanFeatureComponent (atomOwner ⟨8078,by decide⟩) 133 (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) (⟨471339667,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8078_0_0v (by simp) n8078_0_0t5
private theorem n8078_0_0j6 : SpanFeatureComponent (atomOwner ⟨8078,by decide⟩) 133 (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) (⟨471339667,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8078_0_0v (fun _ => activeSpan133) n8078_0_0t6
private theorem n8078_0_0j7 : SpanFeatureComponent (atomOwner ⟨8078,by decide⟩) 133 (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) (⟨471339667,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8078_0_0v (by simp) n8078_0_0t7
private theorem n8078_0_0j8 : SpanFeatureComponent (atomOwner ⟨8078,by decide⟩) 133 (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) (⟨471339667,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8078_0_0v (by simp) n8078_0_0t8
private theorem n8078_0_0j9 : SpanFeatureComponent (atomOwner ⟨8078,by decide⟩) 133 (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) (⟨471339667,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8078_0_0v (by simp) n8078_0_0t9
private theorem n8078_0_0j4 : SpanFeatureComponent (atomOwner ⟨8078,by decide⟩) 133 (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) (⟨471339667,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8078_valid endpointValue8079_valid endpointPass8078_4
private theorem n8078_0_0j10 : SpanFeatureComponent (atomOwner ⟨8078,by decide⟩) 133 (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) (⟨471339667,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8078_valid endpointValue8079_valid endpointPass8078_10
theorem atomReplay8078 : Numerics.SpanFeatureBounds (atomOwner ⟨8078,by decide⟩) (atomSpan ⟨8078,by decide⟩) (atomLeft ⟨8078,by decide⟩) (atomRight ⟨8078,by decide⟩) := by
  have hs : atomSpan ⟨8078,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8078,by decide⟩ = (⟨30165385589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8078,by decide⟩ = (⟨471339667,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8078_0_0j0
  · exact n8078_0_0j1
  · exact n8078_0_0j2
  · exact n8078_0_0j3
  · exact n8078_0_0j4
  · exact n8078_0_0j5
  · exact n8078_0_0j6
  · exact n8078_0_0j7
  · exact n8078_0_0j8
  · exact n8078_0_0j9
  · exact n8078_0_0j10
private theorem n8079_0_0j0 : SpanFeatureComponent (atomOwner ⟨8079,by decide⟩) 133 (⟨471339667,707788800,by decide,by decide⟩ : ℚ) (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8079_0_0v (by simp) n8079_0_0t0
private theorem n8079_0_0j1 : SpanFeatureComponent (atomOwner ⟨8079,by decide⟩) 133 (⟨471339667,707788800,by decide,by decide⟩ : ℚ) (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8079_0_0v (by simp) n8079_0_0t1
private theorem n8079_0_0j2 : SpanFeatureComponent (atomOwner ⟨8079,by decide⟩) 133 (⟨471339667,707788800,by decide,by decide⟩ : ℚ) (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8079_0_0v (by simp) n8079_0_0t2
private theorem n8079_0_0j3 : SpanFeatureComponent (atomOwner ⟨8079,by decide⟩) 133 (⟨471339667,707788800,by decide,by decide⟩ : ℚ) (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8079_0_0v (by simp) n8079_0_0t3
private theorem n8079_0_0j5 : SpanFeatureComponent (atomOwner ⟨8079,by decide⟩) 133 (⟨471339667,707788800,by decide,by decide⟩ : ℚ) (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8079_0_0v (by simp) n8079_0_0t5
private theorem n8079_0_0j6 : SpanFeatureComponent (atomOwner ⟨8079,by decide⟩) 133 (⟨471339667,707788800,by decide,by decide⟩ : ℚ) (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8079_0_0v (fun _ => activeSpan133) n8079_0_0t6
private theorem n8079_0_0j7 : SpanFeatureComponent (atomOwner ⟨8079,by decide⟩) 133 (⟨471339667,707788800,by decide,by decide⟩ : ℚ) (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8079_0_0v (by simp) n8079_0_0t7
private theorem n8079_0_0j8 : SpanFeatureComponent (atomOwner ⟨8079,by decide⟩) 133 (⟨471339667,707788800,by decide,by decide⟩ : ℚ) (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8079_0_0v (by simp) n8079_0_0t8
private theorem n8079_0_0j9 : SpanFeatureComponent (atomOwner ⟨8079,by decide⟩) 133 (⟨471339667,707788800,by decide,by decide⟩ : ℚ) (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8079_0_0v (by simp) n8079_0_0t9
private theorem n8079_0_0j4 : SpanFeatureComponent (atomOwner ⟨8079,by decide⟩) 133 (⟨471339667,707788800,by decide,by decide⟩ : ℚ) (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8079_valid endpointValue8080_valid endpointPass8079_4
private theorem n8079_0_0j10 : SpanFeatureComponent (atomOwner ⟨8079,by decide⟩) 133 (⟨471339667,707788800,by decide,by decide⟩ : ℚ) (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8079_valid endpointValue8080_valid endpointPass8079_10
theorem atomReplay8079 : Numerics.SpanFeatureBounds (atomOwner ⟨8079,by decide⟩) (atomSpan ⟨8079,by decide⟩) (atomLeft ⟨8079,by decide⟩) (atomRight ⟨8079,by decide⟩) := by
  have hs : atomSpan ⟨8079,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8079,by decide⟩ = (⟨471339667,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8079,by decide⟩ = (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8079_0_0j0
  · exact n8079_0_0j1
  · exact n8079_0_0j2
  · exact n8079_0_0j3
  · exact n8079_0_0j4
  · exact n8079_0_0j5
  · exact n8079_0_0j6
  · exact n8079_0_0j7
  · exact n8079_0_0j8
  · exact n8079_0_0j9
  · exact n8079_0_0j10
private theorem n8080_0_0j0 : SpanFeatureComponent (atomOwner ⟨8080,by decide⟩) 133 (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8080_0_0v (by simp) n8080_0_0t0
private theorem n8080_0_0j1 : SpanFeatureComponent (atomOwner ⟨8080,by decide⟩) 133 (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8080_0_0v (by simp) n8080_0_0t1
private theorem n8080_0_0j2 : SpanFeatureComponent (atomOwner ⟨8080,by decide⟩) 133 (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8080_0_0v (by simp) n8080_0_0t2
private theorem n8080_0_0j3 : SpanFeatureComponent (atomOwner ⟨8080,by decide⟩) 133 (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8080_0_0v (by simp) n8080_0_0t3
private theorem n8080_0_0j5 : SpanFeatureComponent (atomOwner ⟨8080,by decide⟩) 133 (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8080_0_0v (by simp) n8080_0_0t5
private theorem n8080_0_0j6 : SpanFeatureComponent (atomOwner ⟨8080,by decide⟩) 133 (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8080_0_0v (fun _ => activeSpan133) n8080_0_0t6
private theorem n8080_0_0j7 : SpanFeatureComponent (atomOwner ⟨8080,by decide⟩) 133 (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8080_0_0v (by simp) n8080_0_0t7
private theorem n8080_0_0j8 : SpanFeatureComponent (atomOwner ⟨8080,by decide⟩) 133 (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8080_0_0v (by simp) n8080_0_0t8
private theorem n8080_0_0j9 : SpanFeatureComponent (atomOwner ⟨8080,by decide⟩) 133 (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8080_0_0v (by simp) n8080_0_0t9
private theorem n8080_0_0j4 : SpanFeatureComponent (atomOwner ⟨8080,by decide⟩) 133 (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8080_valid endpointValue8081_valid endpointPass8080_4
private theorem n8080_0_0j10 : SpanFeatureComponent (atomOwner ⟨8080,by decide⟩) 133 (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8080_valid endpointValue8081_valid endpointPass8080_10
theorem atomReplay8080 : Numerics.SpanFeatureBounds (atomOwner ⟨8080,by decide⟩) (atomSpan ⟨8080,by decide⟩) (atomLeft ⟨8080,by decide⟩) (atomRight ⟨8080,by decide⟩) := by
  have hs : atomSpan ⟨8080,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8080,by decide⟩ = (⟨1117262697,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8080,by decide⟩ = (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8080_0_0j0
  · exact n8080_0_0j1
  · exact n8080_0_0j2
  · exact n8080_0_0j3
  · exact n8080_0_0j4
  · exact n8080_0_0j5
  · exact n8080_0_0j6
  · exact n8080_0_0j7
  · exact n8080_0_0j8
  · exact n8080_0_0j9
  · exact n8080_0_0j10
private theorem n8081_0_0j0 : SpanFeatureComponent (atomOwner ⟨8081,by decide⟩) 133 (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8081_0_0v (by simp) n8081_0_0t0
private theorem n8081_0_0j1 : SpanFeatureComponent (atomOwner ⟨8081,by decide⟩) 133 (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8081_0_0v (by simp) n8081_0_0t1
private theorem n8081_0_0j2 : SpanFeatureComponent (atomOwner ⟨8081,by decide⟩) 133 (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8081_0_0v (by simp) n8081_0_0t2
private theorem n8081_0_0j3 : SpanFeatureComponent (atomOwner ⟨8081,by decide⟩) 133 (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8081_0_0v (by simp) n8081_0_0t3
private theorem n8081_0_0j5 : SpanFeatureComponent (atomOwner ⟨8081,by decide⟩) 133 (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8081_0_0v (by simp) n8081_0_0t5
private theorem n8081_0_0j6 : SpanFeatureComponent (atomOwner ⟨8081,by decide⟩) 133 (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8081_0_0v (fun _ => activeSpan133) n8081_0_0t6
private theorem n8081_0_0j7 : SpanFeatureComponent (atomOwner ⟨8081,by decide⟩) 133 (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8081_0_0v (by simp) n8081_0_0t7
private theorem n8081_0_0j8 : SpanFeatureComponent (atomOwner ⟨8081,by decide⟩) 133 (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8081_0_0v (by simp) n8081_0_0t8
private theorem n8081_0_0j9 : SpanFeatureComponent (atomOwner ⟨8081,by decide⟩) 133 (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8081_0_0v (by simp) n8081_0_0t9
private theorem n8081_0_0j4 : SpanFeatureComponent (atomOwner ⟨8081,by decide⟩) 133 (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8081_valid endpointValue8082_valid endpointPass8081_4
private theorem n8081_0_0j10 : SpanFeatureComponent (atomOwner ⟨8081,by decide⟩) 133 (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8081_valid endpointValue8082_valid endpointPass8081_10
theorem atomReplay8081 : Numerics.SpanFeatureBounds (atomOwner ⟨8081,by decide⟩) (atomSpan ⟨8081,by decide⟩) (atomLeft ⟨8081,by decide⟩) (atomRight ⟨8081,by decide⟩) := by
  have hs : atomSpan ⟨8081,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8081,by decide⟩ = (⟨3770805997,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8081,by decide⟩ = (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8081_0_0j0
  · exact n8081_0_0j1
  · exact n8081_0_0j2
  · exact n8081_0_0j3
  · exact n8081_0_0j4
  · exact n8081_0_0j5
  · exact n8081_0_0j6
  · exact n8081_0_0j7
  · exact n8081_0_0j8
  · exact n8081_0_0j9
  · exact n8081_0_0j10
private theorem n8082_0_0j0 : SpanFeatureComponent (atomOwner ⟨8082,by decide⟩) 133 (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) (⟨2182231,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8082_0_0v (by simp) n8082_0_0t0
private theorem n8082_0_0j1 : SpanFeatureComponent (atomOwner ⟨8082,by decide⟩) 133 (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) (⟨2182231,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8082_0_0v (by simp) n8082_0_0t1
private theorem n8082_0_0j2 : SpanFeatureComponent (atomOwner ⟨8082,by decide⟩) 133 (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) (⟨2182231,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8082_0_0v (by simp) n8082_0_0t2
private theorem n8082_0_0j3 : SpanFeatureComponent (atomOwner ⟨8082,by decide⟩) 133 (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) (⟨2182231,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8082_0_0v (by simp) n8082_0_0t3
private theorem n8082_0_0j5 : SpanFeatureComponent (atomOwner ⟨8082,by decide⟩) 133 (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) (⟨2182231,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8082_0_0v (by simp) n8082_0_0t5
private theorem n8082_0_0j6 : SpanFeatureComponent (atomOwner ⟨8082,by decide⟩) 133 (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) (⟨2182231,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8082_0_0v (fun _ => activeSpan133) n8082_0_0t6
private theorem n8082_0_0j7 : SpanFeatureComponent (atomOwner ⟨8082,by decide⟩) 133 (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) (⟨2182231,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8082_0_0v (by simp) n8082_0_0t7
private theorem n8082_0_0j8 : SpanFeatureComponent (atomOwner ⟨8082,by decide⟩) 133 (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) (⟨2182231,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8082_0_0v (by simp) n8082_0_0t8
private theorem n8082_0_0j9 : SpanFeatureComponent (atomOwner ⟨8082,by decide⟩) 133 (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) (⟨2182231,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8082_0_0v (by simp) n8082_0_0t9
private theorem n8082_0_0j4 : SpanFeatureComponent (atomOwner ⟨8082,by decide⟩) 133 (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) (⟨2182231,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8082_valid endpointValue8083_valid endpointPass8082_4
private theorem n8082_0_0j10 : SpanFeatureComponent (atomOwner ⟨8082,by decide⟩) 133 (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) (⟨2182231,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8082_valid endpointValue8083_valid endpointPass8082_10
theorem atomReplay8082 : Numerics.SpanFeatureBounds (atomOwner ⟨8082,by decide⟩) (atomSpan ⟨8082,by decide⟩) (atomLeft ⟨8082,by decide⟩) (atomRight ⟨8082,by decide⟩) := by
  have hs : atomSpan ⟨8082,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8082,by decide⟩ = (⟨30166804153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8082,by decide⟩ = (⟨2182231,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8082_0_0j0
  · exact n8082_0_0j1
  · exact n8082_0_0j2
  · exact n8082_0_0j3
  · exact n8082_0_0j4
  · exact n8082_0_0j5
  · exact n8082_0_0j6
  · exact n8082_0_0j7
  · exact n8082_0_0j8
  · exact n8082_0_0j9
  · exact n8082_0_0j10
private theorem n8083_0_0j0 : SpanFeatureComponent (atomOwner ⟨8083,by decide⟩) 133 (⟨2182231,3276800,by decide,by decide⟩ : ℚ) (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8083_0_0v (by simp) n8083_0_0t0
private theorem n8083_0_0j1 : SpanFeatureComponent (atomOwner ⟨8083,by decide⟩) 133 (⟨2182231,3276800,by decide,by decide⟩ : ℚ) (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8083_0_0v (by simp) n8083_0_0t1
private theorem n8083_0_0j2 : SpanFeatureComponent (atomOwner ⟨8083,by decide⟩) 133 (⟨2182231,3276800,by decide,by decide⟩ : ℚ) (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8083_0_0v (by simp) n8083_0_0t2
private theorem n8083_0_0j3 : SpanFeatureComponent (atomOwner ⟨8083,by decide⟩) 133 (⟨2182231,3276800,by decide,by decide⟩ : ℚ) (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8083_0_0v (by simp) n8083_0_0t3
private theorem n8083_0_0j5 : SpanFeatureComponent (atomOwner ⟨8083,by decide⟩) 133 (⟨2182231,3276800,by decide,by decide⟩ : ℚ) (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8083_0_0v (by simp) n8083_0_0t5
private theorem n8083_0_0j6 : SpanFeatureComponent (atomOwner ⟨8083,by decide⟩) 133 (⟨2182231,3276800,by decide,by decide⟩ : ℚ) (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8083_0_0v (fun _ => activeSpan133) n8083_0_0t6
private theorem n8083_0_0j7 : SpanFeatureComponent (atomOwner ⟨8083,by decide⟩) 133 (⟨2182231,3276800,by decide,by decide⟩ : ℚ) (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8083_0_0v (by simp) n8083_0_0t7
private theorem n8083_0_0j8 : SpanFeatureComponent (atomOwner ⟨8083,by decide⟩) 133 (⟨2182231,3276800,by decide,by decide⟩ : ℚ) (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8083_0_0v (by simp) n8083_0_0t8
private theorem n8083_0_0j9 : SpanFeatureComponent (atomOwner ⟨8083,by decide⟩) 133 (⟨2182231,3276800,by decide,by decide⟩ : ℚ) (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8083_0_0v (by simp) n8083_0_0t9
private theorem n8083_0_0j4 : SpanFeatureComponent (atomOwner ⟨8083,by decide⟩) 133 (⟨2182231,3276800,by decide,by decide⟩ : ℚ) (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8083_valid endpointValue8084_valid endpointPass8083_4
private theorem n8083_0_0j10 : SpanFeatureComponent (atomOwner ⟨8083,by decide⟩) 133 (⟨2182231,3276800,by decide,by decide⟩ : ℚ) (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8083_valid endpointValue8084_valid endpointPass8083_10
theorem atomReplay8083 : Numerics.SpanFeatureBounds (atomOwner ⟨8083,by decide⟩) (atomSpan ⟨8083,by decide⟩) (atomLeft ⟨8083,by decide⟩) (atomRight ⟨8083,by decide⟩) := by
  have hs : atomSpan ⟨8083,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8083,by decide⟩ = (⟨2182231,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8083,by decide⟩ = (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8083_0_0j0
  · exact n8083_0_0j1
  · exact n8083_0_0j2
  · exact n8083_0_0j3
  · exact n8083_0_0j4
  · exact n8083_0_0j5
  · exact n8083_0_0j6
  · exact n8083_0_0j7
  · exact n8083_0_0j8
  · exact n8083_0_0j9
  · exact n8083_0_0j10
private theorem n8084_0_0j0 : SpanFeatureComponent (atomOwner ⟨8084,by decide⟩) 133 (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8084_0_0v (by simp) n8084_0_0t0
private theorem n8084_0_0j1 : SpanFeatureComponent (atomOwner ⟨8084,by decide⟩) 133 (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8084_0_0v (by simp) n8084_0_0t1
private theorem n8084_0_0j2 : SpanFeatureComponent (atomOwner ⟨8084,by decide⟩) 133 (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8084_0_0v (by simp) n8084_0_0t2
private theorem n8084_0_0j3 : SpanFeatureComponent (atomOwner ⟨8084,by decide⟩) 133 (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8084_0_0v (by simp) n8084_0_0t3
private theorem n8084_0_0j5 : SpanFeatureComponent (atomOwner ⟨8084,by decide⟩) 133 (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8084_0_0v (by simp) n8084_0_0t5
private theorem n8084_0_0j6 : SpanFeatureComponent (atomOwner ⟨8084,by decide⟩) 133 (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8084_0_0v (fun _ => activeSpan133) n8084_0_0t6
private theorem n8084_0_0j7 : SpanFeatureComponent (atomOwner ⟨8084,by decide⟩) 133 (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8084_0_0v (by simp) n8084_0_0t7
private theorem n8084_0_0j8 : SpanFeatureComponent (atomOwner ⟨8084,by decide⟩) 133 (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8084_0_0v (by simp) n8084_0_0t8
private theorem n8084_0_0j9 : SpanFeatureComponent (atomOwner ⟨8084,by decide⟩) 133 (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8084_0_0v (by simp) n8084_0_0t9
private theorem n8084_0_0j4 : SpanFeatureComponent (atomOwner ⟨8084,by decide⟩) 133 (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8084_valid endpointValue8085_valid endpointPass8084_4
private theorem n8084_0_0j10 : SpanFeatureComponent (atomOwner ⟨8084,by decide⟩) 133 (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8084_valid endpointValue8085_valid endpointPass8084_10
theorem atomReplay8084 : Numerics.SpanFeatureBounds (atomOwner ⟨8084,by decide⟩) (atomSpan ⟨8084,by decide⟩) (atomLeft ⟨8084,by decide⟩) (atomRight ⟨8084,by decide⟩) := by
  have hs : atomSpan ⟨8084,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8084,by decide⟩ = (⟨30167519543,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8084,by decide⟩ = (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8084_0_0j0
  · exact n8084_0_0j1
  · exact n8084_0_0j2
  · exact n8084_0_0j3
  · exact n8084_0_0j4
  · exact n8084_0_0j5
  · exact n8084_0_0j6
  · exact n8084_0_0j7
  · exact n8084_0_0j8
  · exact n8084_0_0j9
  · exact n8084_0_0j10
private theorem n8085_0_0j0 : SpanFeatureComponent (atomOwner ⟨8085,by decide⟩) 133 (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8085_0_0v (by simp) n8085_0_0t0
private theorem n8085_0_0j1 : SpanFeatureComponent (atomOwner ⟨8085,by decide⟩) 133 (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8085_0_0v (by simp) n8085_0_0t1
private theorem n8085_0_0j2 : SpanFeatureComponent (atomOwner ⟨8085,by decide⟩) 133 (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8085_0_0v (by simp) n8085_0_0t2
private theorem n8085_0_0j3 : SpanFeatureComponent (atomOwner ⟨8085,by decide⟩) 133 (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8085_0_0v (by simp) n8085_0_0t3
private theorem n8085_0_0j5 : SpanFeatureComponent (atomOwner ⟨8085,by decide⟩) 133 (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8085_0_0v (by simp) n8085_0_0t5
private theorem n8085_0_0j6 : SpanFeatureComponent (atomOwner ⟨8085,by decide⟩) 133 (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8085_0_0v (fun _ => activeSpan133) n8085_0_0t6
private theorem n8085_0_0j7 : SpanFeatureComponent (atomOwner ⟨8085,by decide⟩) 133 (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8085_0_0v (by simp) n8085_0_0t7
private theorem n8085_0_0j8 : SpanFeatureComponent (atomOwner ⟨8085,by decide⟩) 133 (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8085_0_0v (by simp) n8085_0_0t8
private theorem n8085_0_0j9 : SpanFeatureComponent (atomOwner ⟨8085,by decide⟩) 133 (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8085_0_0v (by simp) n8085_0_0t9
private theorem n8085_0_0j4 : SpanFeatureComponent (atomOwner ⟨8085,by decide⟩) 133 (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8085_valid endpointValue8086_valid endpointPass8085_4
private theorem n8085_0_0j10 : SpanFeatureComponent (atomOwner ⟨8085,by decide⟩) 133 (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8085_valid endpointValue8086_valid endpointPass8085_10
theorem atomReplay8085 : Numerics.SpanFeatureBounds (atomOwner ⟨8085,by decide⟩) (atomSpan ⟨8085,by decide⟩) (atomLeft ⟨8085,by decide⟩) (atomRight ⟨8085,by decide⟩) := by
  have hs : atomSpan ⟨8085,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8085,by decide⟩ = (⟨3770984843,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8085,by decide⟩ = (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8085_0_0j0
  · exact n8085_0_0j1
  · exact n8085_0_0j2
  · exact n8085_0_0j3
  · exact n8085_0_0j4
  · exact n8085_0_0j5
  · exact n8085_0_0j6
  · exact n8085_0_0j7
  · exact n8085_0_0j8
  · exact n8085_0_0j9
  · exact n8085_0_0j10
private theorem n8086_0_0j0 : SpanFeatureComponent (atomOwner ⟨8086,by decide⟩) 133 (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) (⟨471384377,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8086_0_0v (by simp) n8086_0_0t0
private theorem n8086_0_0j1 : SpanFeatureComponent (atomOwner ⟨8086,by decide⟩) 133 (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) (⟨471384377,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8086_0_0v (by simp) n8086_0_0t1
private theorem n8086_0_0j2 : SpanFeatureComponent (atomOwner ⟨8086,by decide⟩) 133 (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) (⟨471384377,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8086_0_0v (by simp) n8086_0_0t2
private theorem n8086_0_0j3 : SpanFeatureComponent (atomOwner ⟨8086,by decide⟩) 133 (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) (⟨471384377,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8086_0_0v (by simp) n8086_0_0t3
private theorem n8086_0_0j5 : SpanFeatureComponent (atomOwner ⟨8086,by decide⟩) 133 (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) (⟨471384377,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8086_0_0v (by simp) n8086_0_0t5
private theorem n8086_0_0j6 : SpanFeatureComponent (atomOwner ⟨8086,by decide⟩) 133 (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) (⟨471384377,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8086_0_0v (fun _ => activeSpan133) n8086_0_0t6
private theorem n8086_0_0j7 : SpanFeatureComponent (atomOwner ⟨8086,by decide⟩) 133 (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) (⟨471384377,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8086_0_0v (by simp) n8086_0_0t7
private theorem n8086_0_0j8 : SpanFeatureComponent (atomOwner ⟨8086,by decide⟩) 133 (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) (⟨471384377,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8086_0_0v (by simp) n8086_0_0t8
private theorem n8086_0_0j9 : SpanFeatureComponent (atomOwner ⟨8086,by decide⟩) 133 (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) (⟨471384377,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8086_0_0v (by simp) n8086_0_0t9
private theorem n8086_0_0j4 : SpanFeatureComponent (atomOwner ⟨8086,by decide⟩) 133 (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) (⟨471384377,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8086_valid endpointValue8087_valid endpointPass8086_4
private theorem n8086_0_0j10 : SpanFeatureComponent (atomOwner ⟨8086,by decide⟩) 133 (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) (⟨471384377,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8086_valid endpointValue8087_valid endpointPass8086_10
theorem atomReplay8086 : Numerics.SpanFeatureBounds (atomOwner ⟨8086,by decide⟩) (atomSpan ⟨8086,by decide⟩) (atomLeft ⟨8086,by decide⟩) (atomRight ⟨8086,by decide⟩) := by
  have hs : atomSpan ⟨8086,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8086,by decide⟩ = (⟨1117342183,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8086,by decide⟩ = (⟨471384377,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8086_0_0j0
  · exact n8086_0_0j1
  · exact n8086_0_0j2
  · exact n8086_0_0j3
  · exact n8086_0_0j4
  · exact n8086_0_0j5
  · exact n8086_0_0j6
  · exact n8086_0_0j7
  · exact n8086_0_0j8
  · exact n8086_0_0j9
  · exact n8086_0_0j10
private theorem n8087_0_0j0 : SpanFeatureComponent (atomOwner ⟨8087,by decide⟩) 133 (⟨471384377,707788800,by decide,by decide⟩ : ℚ) (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8087_0_0v (by simp) n8087_0_0t0
private theorem n8087_0_0j1 : SpanFeatureComponent (atomOwner ⟨8087,by decide⟩) 133 (⟨471384377,707788800,by decide,by decide⟩ : ℚ) (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8087_0_0v (by simp) n8087_0_0t1
private theorem n8087_0_0j2 : SpanFeatureComponent (atomOwner ⟨8087,by decide⟩) 133 (⟨471384377,707788800,by decide,by decide⟩ : ℚ) (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8087_0_0v (by simp) n8087_0_0t2
private theorem n8087_0_0j3 : SpanFeatureComponent (atomOwner ⟨8087,by decide⟩) 133 (⟨471384377,707788800,by decide,by decide⟩ : ℚ) (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8087_0_0v (by simp) n8087_0_0t3
private theorem n8087_0_0j5 : SpanFeatureComponent (atomOwner ⟨8087,by decide⟩) 133 (⟨471384377,707788800,by decide,by decide⟩ : ℚ) (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8087_0_0v (by simp) n8087_0_0t5
private theorem n8087_0_0j6 : SpanFeatureComponent (atomOwner ⟨8087,by decide⟩) 133 (⟨471384377,707788800,by decide,by decide⟩ : ℚ) (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8087_0_0v (fun _ => activeSpan133) n8087_0_0t6
private theorem n8087_0_0j7 : SpanFeatureComponent (atomOwner ⟨8087,by decide⟩) 133 (⟨471384377,707788800,by decide,by decide⟩ : ℚ) (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8087_0_0v (by simp) n8087_0_0t7
private theorem n8087_0_0j8 : SpanFeatureComponent (atomOwner ⟨8087,by decide⟩) 133 (⟨471384377,707788800,by decide,by decide⟩ : ℚ) (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8087_0_0v (by simp) n8087_0_0t8
private theorem n8087_0_0j9 : SpanFeatureComponent (atomOwner ⟨8087,by decide⟩) 133 (⟨471384377,707788800,by decide,by decide⟩ : ℚ) (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8087_0_0v (by simp) n8087_0_0t9
private theorem n8087_0_0j4 : SpanFeatureComponent (atomOwner ⟨8087,by decide⟩) 133 (⟨471384377,707788800,by decide,by decide⟩ : ℚ) (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8087_valid endpointValue8088_valid endpointPass8087_4
private theorem n8087_0_0j10 : SpanFeatureComponent (atomOwner ⟨8087,by decide⟩) 133 (⟨471384377,707788800,by decide,by decide⟩ : ℚ) (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8087_valid endpointValue8088_valid endpointPass8087_10
theorem atomReplay8087 : Numerics.SpanFeatureBounds (atomOwner ⟨8087,by decide⟩) (atomSpan ⟨8087,by decide⟩) (atomLeft ⟨8087,by decide⟩) (atomRight ⟨8087,by decide⟩) := by
  have hs : atomSpan ⟨8087,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8087,by decide⟩ = (⟨471384377,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8087,by decide⟩ = (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8087_0_0j0
  · exact n8087_0_0j1
  · exact n8087_0_0j2
  · exact n8087_0_0j3
  · exact n8087_0_0j4
  · exact n8087_0_0j5
  · exact n8087_0_0j6
  · exact n8087_0_0j7
  · exact n8087_0_0j8
  · exact n8087_0_0j9
  · exact n8087_0_0j10
private theorem n8088_0_0j0 : SpanFeatureComponent (atomOwner ⟨8088,by decide⟩) 133 (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) (⟨139672803,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8088_0_0v (by simp) n8088_0_0t0
private theorem n8088_0_0j1 : SpanFeatureComponent (atomOwner ⟨8088,by decide⟩) 133 (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) (⟨139672803,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8088_0_0v (by simp) n8088_0_0t1
private theorem n8088_0_0j2 : SpanFeatureComponent (atomOwner ⟨8088,by decide⟩) 133 (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) (⟨139672803,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8088_0_0v (by simp) n8088_0_0t2
private theorem n8088_0_0j3 : SpanFeatureComponent (atomOwner ⟨8088,by decide⟩) 133 (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) (⟨139672803,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8088_0_0v (by simp) n8088_0_0t3
private theorem n8088_0_0j5 : SpanFeatureComponent (atomOwner ⟨8088,by decide⟩) 133 (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) (⟨139672803,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8088_0_0v (by simp) n8088_0_0t5
private theorem n8088_0_0j6 : SpanFeatureComponent (atomOwner ⟨8088,by decide⟩) 133 (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) (⟨139672803,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8088_0_0v (fun _ => activeSpan133) n8088_0_0t6
private theorem n8088_0_0j7 : SpanFeatureComponent (atomOwner ⟨8088,by decide⟩) 133 (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) (⟨139672803,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8088_0_0v (by simp) n8088_0_0t7
private theorem n8088_0_0j8 : SpanFeatureComponent (atomOwner ⟨8088,by decide⟩) 133 (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) (⟨139672803,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8088_0_0v (by simp) n8088_0_0t8
private theorem n8088_0_0j9 : SpanFeatureComponent (atomOwner ⟨8088,by decide⟩) 133 (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) (⟨139672803,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8088_0_0v (by simp) n8088_0_0t9
private theorem n8088_0_0j4 : SpanFeatureComponent (atomOwner ⟨8088,by decide⟩) 133 (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) (⟨139672803,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8088_valid endpointValue8089_valid endpointPass8088_4
private theorem n8088_0_0j10 : SpanFeatureComponent (atomOwner ⟨8088,by decide⟩) 133 (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) (⟨139672803,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8088_valid endpointValue8089_valid endpointPass8088_10
theorem atomReplay8088 : Numerics.SpanFeatureBounds (atomOwner ⟨8088,by decide⟩) (atomSpan ⟨8088,by decide⟩) (atomLeft ⟨8088,by decide⟩) (atomRight ⟨8088,by decide⟩) := by
  have hs : atomSpan ⟨8088,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8088,by decide⟩ = (⟨30168962299,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8088,by decide⟩ = (⟨139672803,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8088_0_0j0
  · exact n8088_0_0j1
  · exact n8088_0_0j2
  · exact n8088_0_0j3
  · exact n8088_0_0j4
  · exact n8088_0_0j5
  · exact n8088_0_0j6
  · exact n8088_0_0j7
  · exact n8088_0_0j8
  · exact n8088_0_0j9
  · exact n8088_0_0j10
private theorem n8089_0_0j0 : SpanFeatureComponent (atomOwner ⟨8089,by decide⟩) 133 (⟨139672803,209715200,by decide,by decide⟩ : ℚ) (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8089_0_0v (by simp) n8089_0_0t0
private theorem n8089_0_0j1 : SpanFeatureComponent (atomOwner ⟨8089,by decide⟩) 133 (⟨139672803,209715200,by decide,by decide⟩ : ℚ) (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8089_0_0v (by simp) n8089_0_0t1
private theorem n8089_0_0j2 : SpanFeatureComponent (atomOwner ⟨8089,by decide⟩) 133 (⟨139672803,209715200,by decide,by decide⟩ : ℚ) (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8089_0_0v (by simp) n8089_0_0t2
private theorem n8089_0_0j3 : SpanFeatureComponent (atomOwner ⟨8089,by decide⟩) 133 (⟨139672803,209715200,by decide,by decide⟩ : ℚ) (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8089_0_0v (by simp) n8089_0_0t3
private theorem n8089_0_0j5 : SpanFeatureComponent (atomOwner ⟨8089,by decide⟩) 133 (⟨139672803,209715200,by decide,by decide⟩ : ℚ) (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8089_0_0v (by simp) n8089_0_0t5
private theorem n8089_0_0j6 : SpanFeatureComponent (atomOwner ⟨8089,by decide⟩) 133 (⟨139672803,209715200,by decide,by decide⟩ : ℚ) (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8089_0_0v (fun _ => activeSpan133) n8089_0_0t6
private theorem n8089_0_0j7 : SpanFeatureComponent (atomOwner ⟨8089,by decide⟩) 133 (⟨139672803,209715200,by decide,by decide⟩ : ℚ) (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8089_0_0v (by simp) n8089_0_0t7
private theorem n8089_0_0j8 : SpanFeatureComponent (atomOwner ⟨8089,by decide⟩) 133 (⟨139672803,209715200,by decide,by decide⟩ : ℚ) (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8089_0_0v (by simp) n8089_0_0t8
private theorem n8089_0_0j9 : SpanFeatureComponent (atomOwner ⟨8089,by decide⟩) 133 (⟨139672803,209715200,by decide,by decide⟩ : ℚ) (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8089_0_0v (by simp) n8089_0_0t9
private theorem n8089_0_0j4 : SpanFeatureComponent (atomOwner ⟨8089,by decide⟩) 133 (⟨139672803,209715200,by decide,by decide⟩ : ℚ) (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8089_valid endpointValue8090_valid endpointPass8089_4
private theorem n8089_0_0j10 : SpanFeatureComponent (atomOwner ⟨8089,by decide⟩) 133 (⟨139672803,209715200,by decide,by decide⟩ : ℚ) (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8089_valid endpointValue8090_valid endpointPass8089_10
theorem atomReplay8089 : Numerics.SpanFeatureBounds (atomOwner ⟨8089,by decide⟩) (atomSpan ⟨8089,by decide⟩) (atomLeft ⟨8089,by decide⟩) (atomRight ⟨8089,by decide⟩) := by
  have hs : atomSpan ⟨8089,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8089,by decide⟩ = (⟨139672803,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8089,by decide⟩ = (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8089_0_0j0
  · exact n8089_0_0j1
  · exact n8089_0_0j2
  · exact n8089_0_0j3
  · exact n8089_0_0j4
  · exact n8089_0_0j5
  · exact n8089_0_0j6
  · exact n8089_0_0j7
  · exact n8089_0_0j8
  · exact n8089_0_0j9
  · exact n8089_0_0j10
private theorem n8090_0_0j0 : SpanFeatureComponent (atomOwner ⟨8090,by decide⟩) 133 (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) (⟨920717,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8090_0_0v (by simp) n8090_0_0t0
private theorem n8090_0_0j1 : SpanFeatureComponent (atomOwner ⟨8090,by decide⟩) 133 (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) (⟨920717,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8090_0_0v (by simp) n8090_0_0t1
private theorem n8090_0_0j2 : SpanFeatureComponent (atomOwner ⟨8090,by decide⟩) 133 (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) (⟨920717,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8090_0_0v (by simp) n8090_0_0t2
private theorem n8090_0_0j3 : SpanFeatureComponent (atomOwner ⟨8090,by decide⟩) 133 (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) (⟨920717,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8090_0_0v (by simp) n8090_0_0t3
private theorem n8090_0_0j5 : SpanFeatureComponent (atomOwner ⟨8090,by decide⟩) 133 (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) (⟨920717,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8090_0_0v (by simp) n8090_0_0t5
private theorem n8090_0_0j6 : SpanFeatureComponent (atomOwner ⟨8090,by decide⟩) 133 (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) (⟨920717,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8090_0_0v (fun _ => activeSpan133) n8090_0_0t6
private theorem n8090_0_0j7 : SpanFeatureComponent (atomOwner ⟨8090,by decide⟩) 133 (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) (⟨920717,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8090_0_0v (by simp) n8090_0_0t7
private theorem n8090_0_0j8 : SpanFeatureComponent (atomOwner ⟨8090,by decide⟩) 133 (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) (⟨920717,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8090_0_0v (by simp) n8090_0_0t8
private theorem n8090_0_0j9 : SpanFeatureComponent (atomOwner ⟨8090,by decide⟩) 133 (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) (⟨920717,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8090_0_0v (by simp) n8090_0_0t9
private theorem n8090_0_0j4 : SpanFeatureComponent (atomOwner ⟨8090,by decide⟩) 133 (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) (⟨920717,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8090_valid endpointValue8091_valid endpointPass8090_4
private theorem n8090_0_0j10 : SpanFeatureComponent (atomOwner ⟨8090,by decide⟩) 133 (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) (⟨920717,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8090_valid endpointValue8091_valid endpointPass8090_10
theorem atomReplay8090 : Numerics.SpanFeatureBounds (atomOwner ⟨8090,by decide⟩) (atomSpan ⟨8090,by decide⟩) (atomLeft ⟨8090,by decide⟩) (atomRight ⟨8090,by decide⟩) := by
  have hs : atomSpan ⟨8090,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8090,by decide⟩ = (⟨30169689569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8090,by decide⟩ = (⟨920717,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8090_0_0j0
  · exact n8090_0_0j1
  · exact n8090_0_0j2
  · exact n8090_0_0j3
  · exact n8090_0_0j4
  · exact n8090_0_0j5
  · exact n8090_0_0j6
  · exact n8090_0_0j7
  · exact n8090_0_0j8
  · exact n8090_0_0j9
  · exact n8090_0_0j10
private theorem n8091_0_0j0 : SpanFeatureComponent (atomOwner ⟨8091,by decide⟩) 133 (⟨920717,1382400,by decide,by decide⟩ : ℚ) (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8091_0_0v (by simp) n8091_0_0t0
private theorem n8091_0_0j1 : SpanFeatureComponent (atomOwner ⟨8091,by decide⟩) 133 (⟨920717,1382400,by decide,by decide⟩ : ℚ) (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8091_0_0v (by simp) n8091_0_0t1
private theorem n8091_0_0j2 : SpanFeatureComponent (atomOwner ⟨8091,by decide⟩) 133 (⟨920717,1382400,by decide,by decide⟩ : ℚ) (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8091_0_0v (by simp) n8091_0_0t2
private theorem n8091_0_0j3 : SpanFeatureComponent (atomOwner ⟨8091,by decide⟩) 133 (⟨920717,1382400,by decide,by decide⟩ : ℚ) (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8091_0_0v (by simp) n8091_0_0t3
private theorem n8091_0_0j5 : SpanFeatureComponent (atomOwner ⟨8091,by decide⟩) 133 (⟨920717,1382400,by decide,by decide⟩ : ℚ) (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8091_0_0v (by simp) n8091_0_0t5
private theorem n8091_0_0j6 : SpanFeatureComponent (atomOwner ⟨8091,by decide⟩) 133 (⟨920717,1382400,by decide,by decide⟩ : ℚ) (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8091_0_0v (fun _ => activeSpan133) n8091_0_0t6
private theorem n8091_0_0j7 : SpanFeatureComponent (atomOwner ⟨8091,by decide⟩) 133 (⟨920717,1382400,by decide,by decide⟩ : ℚ) (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8091_0_0v (by simp) n8091_0_0t7
private theorem n8091_0_0j8 : SpanFeatureComponent (atomOwner ⟨8091,by decide⟩) 133 (⟨920717,1382400,by decide,by decide⟩ : ℚ) (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8091_0_0v (by simp) n8091_0_0t8
private theorem n8091_0_0j9 : SpanFeatureComponent (atomOwner ⟨8091,by decide⟩) 133 (⟨920717,1382400,by decide,by decide⟩ : ℚ) (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8091_0_0v (by simp) n8091_0_0t9
private theorem n8091_0_0j4 : SpanFeatureComponent (atomOwner ⟨8091,by decide⟩) 133 (⟨920717,1382400,by decide,by decide⟩ : ℚ) (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8091_valid endpointValue8092_valid endpointPass8091_4
private theorem n8091_0_0j10 : SpanFeatureComponent (atomOwner ⟨8091,by decide⟩) 133 (⟨920717,1382400,by decide,by decide⟩ : ℚ) (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8091_valid endpointValue8092_valid endpointPass8091_10
theorem atomReplay8091 : Numerics.SpanFeatureBounds (atomOwner ⟨8091,by decide⟩) (atomSpan ⟨8091,by decide⟩) (atomLeft ⟨8091,by decide⟩) (atomRight ⟨8091,by decide⟩) := by
  have hs : atomSpan ⟨8091,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8091,by decide⟩ = (⟨920717,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8091,by decide⟩ = (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8091_0_0j0
  · exact n8091_0_0j1
  · exact n8091_0_0j2
  · exact n8091_0_0j3
  · exact n8091_0_0j4
  · exact n8091_0_0j5
  · exact n8091_0_0j6
  · exact n8091_0_0j7
  · exact n8091_0_0j8
  · exact n8091_0_0j9
  · exact n8091_0_0j10
private theorem n8092_0_0j0 : SpanFeatureComponent (atomOwner ⟨8092,by decide⟩) 133 (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8092_0_0v (by simp) n8092_0_0t0
private theorem n8092_0_0j1 : SpanFeatureComponent (atomOwner ⟨8092,by decide⟩) 133 (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8092_0_0v (by simp) n8092_0_0t1
private theorem n8092_0_0j2 : SpanFeatureComponent (atomOwner ⟨8092,by decide⟩) 133 (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8092_0_0v (by simp) n8092_0_0t2
private theorem n8092_0_0j3 : SpanFeatureComponent (atomOwner ⟨8092,by decide⟩) 133 (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8092_0_0v (by simp) n8092_0_0t3
private theorem n8092_0_0j5 : SpanFeatureComponent (atomOwner ⟨8092,by decide⟩) 133 (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8092_0_0v (by simp) n8092_0_0t5
private theorem n8092_0_0j6 : SpanFeatureComponent (atomOwner ⟨8092,by decide⟩) 133 (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8092_0_0v (fun _ => activeSpan133) n8092_0_0t6
private theorem n8092_0_0j7 : SpanFeatureComponent (atomOwner ⟨8092,by decide⟩) 133 (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8092_0_0v (by simp) n8092_0_0t7
private theorem n8092_0_0j8 : SpanFeatureComponent (atomOwner ⟨8092,by decide⟩) 133 (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8092_0_0v (by simp) n8092_0_0t8
private theorem n8092_0_0j9 : SpanFeatureComponent (atomOwner ⟨8092,by decide⟩) 133 (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8092_0_0v (by simp) n8092_0_0t9
private theorem n8092_0_0j4 : SpanFeatureComponent (atomOwner ⟨8092,by decide⟩) 133 (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8092_valid endpointValue8093_valid endpointPass8092_4
private theorem n8092_0_0j10 : SpanFeatureComponent (atomOwner ⟨8092,by decide⟩) 133 (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8092_valid endpointValue8093_valid endpointPass8092_10
theorem atomReplay8092 : Numerics.SpanFeatureBounds (atomOwner ⟨8092,by decide⟩) (atomSpan ⟨8092,by decide⟩) (atomLeft ⟨8092,by decide⟩) (atomRight ⟨8092,by decide⟩) := by
  have hs : atomSpan ⟨8092,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8092,by decide⟩ = (⟨1117422989,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8092,by decide⟩ = (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8092_0_0j0
  · exact n8092_0_0j1
  · exact n8092_0_0j2
  · exact n8092_0_0j3
  · exact n8092_0_0j4
  · exact n8092_0_0j5
  · exact n8092_0_0j6
  · exact n8092_0_0j7
  · exact n8092_0_0j8
  · exact n8092_0_0j9
  · exact n8092_0_0j10
private theorem n8093_0_0j0 : SpanFeatureComponent (atomOwner ⟨8093,by decide⟩) 133 (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8093_0_0v (by simp) n8093_0_0t0
private theorem n8093_0_0j1 : SpanFeatureComponent (atomOwner ⟨8093,by decide⟩) 133 (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8093_0_0v (by simp) n8093_0_0t1
private theorem n8093_0_0j2 : SpanFeatureComponent (atomOwner ⟨8093,by decide⟩) 133 (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8093_0_0v (by simp) n8093_0_0t2
private theorem n8093_0_0j3 : SpanFeatureComponent (atomOwner ⟨8093,by decide⟩) 133 (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8093_0_0v (by simp) n8093_0_0t3
private theorem n8093_0_0j5 : SpanFeatureComponent (atomOwner ⟨8093,by decide⟩) 133 (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8093_0_0v (by simp) n8093_0_0t5
private theorem n8093_0_0j6 : SpanFeatureComponent (atomOwner ⟨8093,by decide⟩) 133 (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8093_0_0v (fun _ => activeSpan133) n8093_0_0t6
private theorem n8093_0_0j7 : SpanFeatureComponent (atomOwner ⟨8093,by decide⟩) 133 (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8093_0_0v (by simp) n8093_0_0t7
private theorem n8093_0_0j8 : SpanFeatureComponent (atomOwner ⟨8093,by decide⟩) 133 (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8093_0_0v (by simp) n8093_0_0t8
private theorem n8093_0_0j9 : SpanFeatureComponent (atomOwner ⟨8093,by decide⟩) 133 (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8093_0_0v (by simp) n8093_0_0t9
private theorem n8093_0_0j4 : SpanFeatureComponent (atomOwner ⟨8093,by decide⟩) 133 (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8093_valid endpointValue8094_valid endpointPass8093_4
private theorem n8093_0_0j10 : SpanFeatureComponent (atomOwner ⟨8093,by decide⟩) 133 (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8093_valid endpointValue8094_valid endpointPass8093_10
theorem atomReplay8093 : Numerics.SpanFeatureBounds (atomOwner ⟨8093,by decide⟩) (atomSpan ⟨8093,by decide⟩) (atomLeft ⟨8093,by decide⟩) (atomRight ⟨8093,by decide⟩) := by
  have hs : atomSpan ⟨8093,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8093,by decide⟩ = (⟨3771348463,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8093,by decide⟩ = (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8093_0_0j0
  · exact n8093_0_0j1
  · exact n8093_0_0j2
  · exact n8093_0_0j3
  · exact n8093_0_0j4
  · exact n8093_0_0j5
  · exact n8093_0_0j6
  · exact n8093_0_0j7
  · exact n8093_0_0j8
  · exact n8093_0_0j9
  · exact n8093_0_0j10
private theorem n8094_0_0j0 : SpanFeatureComponent (atomOwner ⟨8094,by decide⟩) 133 (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) (⟨17460373,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8094_0_0v (by simp) n8094_0_0t0
private theorem n8094_0_0j1 : SpanFeatureComponent (atomOwner ⟨8094,by decide⟩) 133 (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) (⟨17460373,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8094_0_0v (by simp) n8094_0_0t1
private theorem n8094_0_0j2 : SpanFeatureComponent (atomOwner ⟨8094,by decide⟩) 133 (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) (⟨17460373,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8094_0_0v (by simp) n8094_0_0t2
private theorem n8094_0_0j3 : SpanFeatureComponent (atomOwner ⟨8094,by decide⟩) 133 (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) (⟨17460373,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8094_0_0v (by simp) n8094_0_0t3
private theorem n8094_0_0j5 : SpanFeatureComponent (atomOwner ⟨8094,by decide⟩) 133 (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) (⟨17460373,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8094_0_0v (by simp) n8094_0_0t5
private theorem n8094_0_0j6 : SpanFeatureComponent (atomOwner ⟨8094,by decide⟩) 133 (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) (⟨17460373,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8094_0_0v (fun _ => activeSpan133) n8094_0_0t6
private theorem n8094_0_0j7 : SpanFeatureComponent (atomOwner ⟨8094,by decide⟩) 133 (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) (⟨17460373,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8094_0_0v (by simp) n8094_0_0t7
private theorem n8094_0_0j8 : SpanFeatureComponent (atomOwner ⟨8094,by decide⟩) 133 (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) (⟨17460373,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8094_0_0v (by simp) n8094_0_0t8
private theorem n8094_0_0j9 : SpanFeatureComponent (atomOwner ⟨8094,by decide⟩) 133 (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) (⟨17460373,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8094_0_0v (by simp) n8094_0_0t9
private theorem n8094_0_0j4 : SpanFeatureComponent (atomOwner ⟨8094,by decide⟩) 133 (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) (⟨17460373,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8094_valid endpointValue8095_valid endpointPass8094_4
private theorem n8094_0_0j10 : SpanFeatureComponent (atomOwner ⟨8094,by decide⟩) 133 (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) (⟨17460373,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8094_valid endpointValue8095_valid endpointPass8094_10
theorem atomReplay8094 : Numerics.SpanFeatureBounds (atomOwner ⟨8094,by decide⟩) (atomSpan ⟨8094,by decide⟩) (atomLeft ⟨8094,by decide⟩) (atomRight ⟨8094,by decide⟩) := by
  have hs : atomSpan ⟨8094,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8094,by decide⟩ = (⟨30171155653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8094,by decide⟩ = (⟨17460373,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8094_0_0j0
  · exact n8094_0_0j1
  · exact n8094_0_0j2
  · exact n8094_0_0j3
  · exact n8094_0_0j4
  · exact n8094_0_0j5
  · exact n8094_0_0j6
  · exact n8094_0_0j7
  · exact n8094_0_0j8
  · exact n8094_0_0j9
  · exact n8094_0_0j10
private theorem n8095_0_0j0 : SpanFeatureComponent (atomOwner ⟨8095,by decide⟩) 133 (⟨17460373,26214400,by decide,by decide⟩ : ℚ) (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8095_0_0v (by simp) n8095_0_0t0
private theorem n8095_0_0j1 : SpanFeatureComponent (atomOwner ⟨8095,by decide⟩) 133 (⟨17460373,26214400,by decide,by decide⟩ : ℚ) (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8095_0_0v (by simp) n8095_0_0t1
private theorem n8095_0_0j2 : SpanFeatureComponent (atomOwner ⟨8095,by decide⟩) 133 (⟨17460373,26214400,by decide,by decide⟩ : ℚ) (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8095_0_0v (by simp) n8095_0_0t2
private theorem n8095_0_0j3 : SpanFeatureComponent (atomOwner ⟨8095,by decide⟩) 133 (⟨17460373,26214400,by decide,by decide⟩ : ℚ) (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8095_0_0v (by simp) n8095_0_0t3
private theorem n8095_0_0j5 : SpanFeatureComponent (atomOwner ⟨8095,by decide⟩) 133 (⟨17460373,26214400,by decide,by decide⟩ : ℚ) (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8095_0_0v (by simp) n8095_0_0t5
private theorem n8095_0_0j6 : SpanFeatureComponent (atomOwner ⟨8095,by decide⟩) 133 (⟨17460373,26214400,by decide,by decide⟩ : ℚ) (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8095_0_0v (fun _ => activeSpan133) n8095_0_0t6
private theorem n8095_0_0j7 : SpanFeatureComponent (atomOwner ⟨8095,by decide⟩) 133 (⟨17460373,26214400,by decide,by decide⟩ : ℚ) (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8095_0_0v (by simp) n8095_0_0t7
private theorem n8095_0_0j8 : SpanFeatureComponent (atomOwner ⟨8095,by decide⟩) 133 (⟨17460373,26214400,by decide,by decide⟩ : ℚ) (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8095_0_0v (by simp) n8095_0_0t8
private theorem n8095_0_0j9 : SpanFeatureComponent (atomOwner ⟨8095,by decide⟩) 133 (⟨17460373,26214400,by decide,by decide⟩ : ℚ) (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8095_0_0v (by simp) n8095_0_0t9
private theorem n8095_0_0j4 : SpanFeatureComponent (atomOwner ⟨8095,by decide⟩) 133 (⟨17460373,26214400,by decide,by decide⟩ : ℚ) (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8095_valid endpointValue8096_valid endpointPass8095_4
private theorem n8095_0_0j10 : SpanFeatureComponent (atomOwner ⟨8095,by decide⟩) 133 (⟨17460373,26214400,by decide,by decide⟩ : ℚ) (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8095_valid endpointValue8096_valid endpointPass8095_10
theorem atomReplay8095 : Numerics.SpanFeatureBounds (atomOwner ⟨8095,by decide⟩) (atomSpan ⟨8095,by decide⟩) (atomLeft ⟨8095,by decide⟩) (atomRight ⟨8095,by decide⟩) := by
  have hs : atomSpan ⟨8095,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8095,by decide⟩ = (⟨17460373,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8095,by decide⟩ = (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8095_0_0j0
  · exact n8095_0_0j1
  · exact n8095_0_0j2
  · exact n8095_0_0j3
  · exact n8095_0_0j4
  · exact n8095_0_0j5
  · exact n8095_0_0j6
  · exact n8095_0_0j7
  · exact n8095_0_0j8
  · exact n8095_0_0j9
  · exact n8095_0_0j10

theorem replayPart252 : CoversIndices AtomReplayed 8064 8096 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8064 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8064
  · intro h
    exact atomReplay8065
  · intro h
    exact atomReplay8066
  · intro h
    exact atomReplay8067
  · intro h
    exact atomReplay8068
  · intro h
    exact atomReplay8069
  · intro h
    exact atomReplay8070
  · intro h
    exact atomReplay8071
  · intro h
    exact atomReplay8072
  · intro h
    exact atomReplay8073
  · intro h
    exact atomReplay8074
  · intro h
    exact atomReplay8075
  · intro h
    exact atomReplay8076
  · intro h
    exact atomReplay8077
  · intro h
    exact atomReplay8078
  · intro h
    exact atomReplay8079
  · intro h
    exact atomReplay8080
  · intro h
    exact atomReplay8081
  · intro h
    exact atomReplay8082
  · intro h
    exact atomReplay8083
  · intro h
    exact atomReplay8084
  · intro h
    exact atomReplay8085
  · intro h
    exact atomReplay8086
  · intro h
    exact atomReplay8087
  · intro h
    exact atomReplay8088
  · intro h
    exact atomReplay8089
  · intro h
    exact atomReplay8090
  · intro h
    exact atomReplay8091
  · intro h
    exact atomReplay8092
  · intro h
    exact atomReplay8093
  · intro h
    exact atomReplay8094
  · intro h
    exact atomReplay8095
end Frankl.CertificateFeature
