import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part255
import Frankl.CertificateFeatureReplay.Part253
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8160_0_0j0 : SpanFeatureComponent (atomOwner ⟨8160,by decide⟩) 133 (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) (⟨139803951,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8160_0_0v (by simp) n8160_0_0t0
private theorem n8160_0_0j1 : SpanFeatureComponent (atomOwner ⟨8160,by decide⟩) 133 (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) (⟨139803951,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8160_0_0v (by simp) n8160_0_0t1
private theorem n8160_0_0j2 : SpanFeatureComponent (atomOwner ⟨8160,by decide⟩) 133 (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) (⟨139803951,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8160_0_0v (by simp) n8160_0_0t2
private theorem n8160_0_0j3 : SpanFeatureComponent (atomOwner ⟨8160,by decide⟩) 133 (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) (⟨139803951,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8160_0_0v (by simp) n8160_0_0t3
private theorem n8160_0_0j5 : SpanFeatureComponent (atomOwner ⟨8160,by decide⟩) 133 (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) (⟨139803951,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8160_0_0v (by simp) n8160_0_0t5
private theorem n8160_0_0j6 : SpanFeatureComponent (atomOwner ⟨8160,by decide⟩) 133 (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) (⟨139803951,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8160_0_0v (fun _ => activeSpan133) n8160_0_0t6
private theorem n8160_0_0j7 : SpanFeatureComponent (atomOwner ⟨8160,by decide⟩) 133 (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) (⟨139803951,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8160_0_0v (by simp) n8160_0_0t7
private theorem n8160_0_0j8 : SpanFeatureComponent (atomOwner ⟨8160,by decide⟩) 133 (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) (⟨139803951,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8160_0_0v (by simp) n8160_0_0t8
private theorem n8160_0_0j9 : SpanFeatureComponent (atomOwner ⟨8160,by decide⟩) 133 (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) (⟨139803951,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8160_0_0v (by simp) n8160_0_0t9
private theorem n8160_0_0j4 : SpanFeatureComponent (atomOwner ⟨8160,by decide⟩) 133 (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) (⟨139803951,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8160_valid endpointValue8161_valid endpointPass8160_4
private theorem n8160_0_0j10 : SpanFeatureComponent (atomOwner ⟨8160,by decide⟩) 133 (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) (⟨139803951,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8160_valid endpointValue8161_valid endpointPass8160_10
theorem atomReplay8160 : Numerics.SpanFeatureBounds (atomOwner ⟨8160,by decide⟩) (atomSpan ⟨8160,by decide⟩) (atomLeft ⟨8160,by decide⟩) (atomRight ⟨8160,by decide⟩) := by
  have hs : atomSpan ⟨8160,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8160,by decide⟩ = (⟨30197235619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8160,by decide⟩ = (⟨139803951,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8160_0_0j0
  · exact n8160_0_0j1
  · exact n8160_0_0j2
  · exact n8160_0_0j3
  · exact n8160_0_0j4
  · exact n8160_0_0j5
  · exact n8160_0_0j6
  · exact n8160_0_0j7
  · exact n8160_0_0j8
  · exact n8160_0_0j9
  · exact n8160_0_0j10
private theorem n8161_0_0j0 : SpanFeatureComponent (atomOwner ⟨8161,by decide⟩) 133 (⟨139803951,209715200,by decide,by decide⟩ : ℚ) (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8161_0_0v (by simp) n8161_0_0t0
private theorem n8161_0_0j1 : SpanFeatureComponent (atomOwner ⟨8161,by decide⟩) 133 (⟨139803951,209715200,by decide,by decide⟩ : ℚ) (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8161_0_0v (by simp) n8161_0_0t1
private theorem n8161_0_0j2 : SpanFeatureComponent (atomOwner ⟨8161,by decide⟩) 133 (⟨139803951,209715200,by decide,by decide⟩ : ℚ) (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8161_0_0v (by simp) n8161_0_0t2
private theorem n8161_0_0j3 : SpanFeatureComponent (atomOwner ⟨8161,by decide⟩) 133 (⟨139803951,209715200,by decide,by decide⟩ : ℚ) (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8161_0_0v (by simp) n8161_0_0t3
private theorem n8161_0_0j5 : SpanFeatureComponent (atomOwner ⟨8161,by decide⟩) 133 (⟨139803951,209715200,by decide,by decide⟩ : ℚ) (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8161_0_0v (by simp) n8161_0_0t5
private theorem n8161_0_0j6 : SpanFeatureComponent (atomOwner ⟨8161,by decide⟩) 133 (⟨139803951,209715200,by decide,by decide⟩ : ℚ) (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8161_0_0v (fun _ => activeSpan133) n8161_0_0t6
private theorem n8161_0_0j7 : SpanFeatureComponent (atomOwner ⟨8161,by decide⟩) 133 (⟨139803951,209715200,by decide,by decide⟩ : ℚ) (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8161_0_0v (by simp) n8161_0_0t7
private theorem n8161_0_0j8 : SpanFeatureComponent (atomOwner ⟨8161,by decide⟩) 133 (⟨139803951,209715200,by decide,by decide⟩ : ℚ) (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8161_0_0v (by simp) n8161_0_0t8
private theorem n8161_0_0j9 : SpanFeatureComponent (atomOwner ⟨8161,by decide⟩) 133 (⟨139803951,209715200,by decide,by decide⟩ : ℚ) (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8161_0_0v (by simp) n8161_0_0t9
private theorem n8161_0_0j4 : SpanFeatureComponent (atomOwner ⟨8161,by decide⟩) 133 (⟨139803951,209715200,by decide,by decide⟩ : ℚ) (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8161_valid endpointValue8162_valid endpointPass8161_4
private theorem n8161_0_0j10 : SpanFeatureComponent (atomOwner ⟨8161,by decide⟩) 133 (⟨139803951,209715200,by decide,by decide⟩ : ℚ) (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8161_valid endpointValue8162_valid endpointPass8161_10
theorem atomReplay8161 : Numerics.SpanFeatureBounds (atomOwner ⟨8161,by decide⟩) (atomSpan ⟨8161,by decide⟩) (atomLeft ⟨8161,by decide⟩) (atomRight ⟨8161,by decide⟩) := by
  have hs : atomSpan ⟨8161,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8161,by decide⟩ = (⟨139803951,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8161,by decide⟩ = (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8161_0_0j0
  · exact n8161_0_0j1
  · exact n8161_0_0j2
  · exact n8161_0_0j3
  · exact n8161_0_0j4
  · exact n8161_0_0j5
  · exact n8161_0_0j6
  · exact n8161_0_0j7
  · exact n8161_0_0j8
  · exact n8161_0_0j9
  · exact n8161_0_0j10
private theorem n8162_0_0j0 : SpanFeatureComponent (atomOwner ⟨8162,by decide⟩) 133 (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) (⟨58981427,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8162_0_0v (by simp) n8162_0_0t0
private theorem n8162_0_0j1 : SpanFeatureComponent (atomOwner ⟨8162,by decide⟩) 133 (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) (⟨58981427,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8162_0_0v (by simp) n8162_0_0t1
private theorem n8162_0_0j2 : SpanFeatureComponent (atomOwner ⟨8162,by decide⟩) 133 (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) (⟨58981427,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8162_0_0v (by simp) n8162_0_0t2
private theorem n8162_0_0j3 : SpanFeatureComponent (atomOwner ⟨8162,by decide⟩) 133 (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) (⟨58981427,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8162_0_0v (by simp) n8162_0_0t3
private theorem n8162_0_0j5 : SpanFeatureComponent (atomOwner ⟨8162,by decide⟩) 133 (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) (⟨58981427,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8162_0_0v (by simp) n8162_0_0t5
private theorem n8162_0_0j6 : SpanFeatureComponent (atomOwner ⟨8162,by decide⟩) 133 (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) (⟨58981427,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8162_0_0v (fun _ => activeSpan133) n8162_0_0t6
private theorem n8162_0_0j7 : SpanFeatureComponent (atomOwner ⟨8162,by decide⟩) 133 (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) (⟨58981427,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8162_0_0v (by simp) n8162_0_0t7
private theorem n8162_0_0j8 : SpanFeatureComponent (atomOwner ⟨8162,by decide⟩) 133 (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) (⟨58981427,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8162_0_0v (by simp) n8162_0_0t8
private theorem n8162_0_0j9 : SpanFeatureComponent (atomOwner ⟨8162,by decide⟩) 133 (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) (⟨58981427,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8162_0_0v (by simp) n8162_0_0t9
private theorem n8162_0_0j4 : SpanFeatureComponent (atomOwner ⟨8162,by decide⟩) 133 (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) (⟨58981427,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8162_valid endpointValue8163_valid endpointPass8162_4
private theorem n8162_0_0j10 : SpanFeatureComponent (atomOwner ⟨8162,by decide⟩) 133 (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) (⟨58981427,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8162_valid endpointValue8163_valid endpointPass8162_10
theorem atomReplay8162 : Numerics.SpanFeatureBounds (atomOwner ⟨8162,by decide⟩) (atomSpan ⟨8162,by decide⟩) (atomLeft ⟨8162,by decide⟩) (atomRight ⟨8162,by decide⟩) := by
  have hs : atomSpan ⟨8162,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8162,by decide⟩ = (⟨30198071753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8162,by decide⟩ = (⟨58981427,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8162_0_0j0
  · exact n8162_0_0j1
  · exact n8162_0_0j2
  · exact n8162_0_0j3
  · exact n8162_0_0j4
  · exact n8162_0_0j5
  · exact n8162_0_0j6
  · exact n8162_0_0j7
  · exact n8162_0_0j8
  · exact n8162_0_0j9
  · exact n8162_0_0j10
private theorem n8163_0_0j0 : SpanFeatureComponent (atomOwner ⟨8163,by decide⟩) 133 (⟨58981427,88473600,by decide,by decide⟩ : ℚ) (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8163_0_0v (by simp) n8163_0_0t0
private theorem n8163_0_0j1 : SpanFeatureComponent (atomOwner ⟨8163,by decide⟩) 133 (⟨58981427,88473600,by decide,by decide⟩ : ℚ) (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8163_0_0v (by simp) n8163_0_0t1
private theorem n8163_0_0j2 : SpanFeatureComponent (atomOwner ⟨8163,by decide⟩) 133 (⟨58981427,88473600,by decide,by decide⟩ : ℚ) (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8163_0_0v (by simp) n8163_0_0t2
private theorem n8163_0_0j3 : SpanFeatureComponent (atomOwner ⟨8163,by decide⟩) 133 (⟨58981427,88473600,by decide,by decide⟩ : ℚ) (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8163_0_0v (by simp) n8163_0_0t3
private theorem n8163_0_0j5 : SpanFeatureComponent (atomOwner ⟨8163,by decide⟩) 133 (⟨58981427,88473600,by decide,by decide⟩ : ℚ) (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8163_0_0v (by simp) n8163_0_0t5
private theorem n8163_0_0j6 : SpanFeatureComponent (atomOwner ⟨8163,by decide⟩) 133 (⟨58981427,88473600,by decide,by decide⟩ : ℚ) (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8163_0_0v (fun _ => activeSpan133) n8163_0_0t6
private theorem n8163_0_0j7 : SpanFeatureComponent (atomOwner ⟨8163,by decide⟩) 133 (⟨58981427,88473600,by decide,by decide⟩ : ℚ) (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8163_0_0v (by simp) n8163_0_0t7
private theorem n8163_0_0j8 : SpanFeatureComponent (atomOwner ⟨8163,by decide⟩) 133 (⟨58981427,88473600,by decide,by decide⟩ : ℚ) (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8163_0_0v (by simp) n8163_0_0t8
private theorem n8163_0_0j9 : SpanFeatureComponent (atomOwner ⟨8163,by decide⟩) 133 (⟨58981427,88473600,by decide,by decide⟩ : ℚ) (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8163_0_0v (by simp) n8163_0_0t9
private theorem n8163_0_0j4 : SpanFeatureComponent (atomOwner ⟨8163,by decide⟩) 133 (⟨58981427,88473600,by decide,by decide⟩ : ℚ) (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8163_valid endpointValue8164_valid endpointPass8163_4
private theorem n8163_0_0j10 : SpanFeatureComponent (atomOwner ⟨8163,by decide⟩) 133 (⟨58981427,88473600,by decide,by decide⟩ : ℚ) (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8163_valid endpointValue8164_valid endpointPass8163_10
theorem atomReplay8163 : Numerics.SpanFeatureBounds (atomOwner ⟨8163,by decide⟩) (atomSpan ⟨8163,by decide⟩) (atomLeft ⟨8163,by decide⟩) (atomRight ⟨8163,by decide⟩) := by
  have hs : atomSpan ⟨8163,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8163,by decide⟩ = (⟨58981427,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8163,by decide⟩ = (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8163_0_0j0
  · exact n8163_0_0j1
  · exact n8163_0_0j2
  · exact n8163_0_0j3
  · exact n8163_0_0j4
  · exact n8163_0_0j5
  · exact n8163_0_0j6
  · exact n8163_0_0j7
  · exact n8163_0_0j8
  · exact n8163_0_0j9
  · exact n8163_0_0j10
private theorem n8164_0_0j0 : SpanFeatureComponent (atomOwner ⟨8164,by decide⟩) 133 (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8164_0_0v (by simp) n8164_0_0t0
private theorem n8164_0_0j1 : SpanFeatureComponent (atomOwner ⟨8164,by decide⟩) 133 (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8164_0_0v (by simp) n8164_0_0t1
private theorem n8164_0_0j2 : SpanFeatureComponent (atomOwner ⟨8164,by decide⟩) 133 (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8164_0_0v (by simp) n8164_0_0t2
private theorem n8164_0_0j3 : SpanFeatureComponent (atomOwner ⟨8164,by decide⟩) 133 (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8164_0_0v (by simp) n8164_0_0t3
private theorem n8164_0_0j5 : SpanFeatureComponent (atomOwner ⟨8164,by decide⟩) 133 (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8164_0_0v (by simp) n8164_0_0t5
private theorem n8164_0_0j6 : SpanFeatureComponent (atomOwner ⟨8164,by decide⟩) 133 (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8164_0_0v (fun _ => activeSpan133) n8164_0_0t6
private theorem n8164_0_0j7 : SpanFeatureComponent (atomOwner ⟨8164,by decide⟩) 133 (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8164_0_0v (by simp) n8164_0_0t7
private theorem n8164_0_0j8 : SpanFeatureComponent (atomOwner ⟨8164,by decide⟩) 133 (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8164_0_0v (by simp) n8164_0_0t8
private theorem n8164_0_0j9 : SpanFeatureComponent (atomOwner ⟨8164,by decide⟩) 133 (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8164_0_0v (by simp) n8164_0_0t9
private theorem n8164_0_0j4 : SpanFeatureComponent (atomOwner ⟨8164,by decide⟩) 133 (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8164_valid endpointValue8165_valid endpointPass8164_4
private theorem n8164_0_0j10 : SpanFeatureComponent (atomOwner ⟨8164,by decide⟩) 133 (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8164_valid endpointValue8165_valid endpointPass8164_10
theorem atomReplay8164 : Numerics.SpanFeatureBounds (atomOwner ⟨8164,by decide⟩) (atomSpan ⟨8164,by decide⟩) (atomLeft ⟨8164,by decide⟩) (atomRight ⟨8164,by decide⟩) := by
  have hs : atomSpan ⟨8164,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8164,by decide⟩ = (⟨1118478149,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8164,by decide⟩ = (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8164_0_0j0
  · exact n8164_0_0j1
  · exact n8164_0_0j2
  · exact n8164_0_0j3
  · exact n8164_0_0j4
  · exact n8164_0_0j5
  · exact n8164_0_0j6
  · exact n8164_0_0j7
  · exact n8164_0_0j8
  · exact n8164_0_0j9
  · exact n8164_0_0j10
private theorem n8165_0_0j0 : SpanFeatureComponent (atomOwner ⟨8165,by decide⟩) 133 (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8165_0_0v (by simp) n8165_0_0t0
private theorem n8165_0_0j1 : SpanFeatureComponent (atomOwner ⟨8165,by decide⟩) 133 (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8165_0_0v (by simp) n8165_0_0t1
private theorem n8165_0_0j2 : SpanFeatureComponent (atomOwner ⟨8165,by decide⟩) 133 (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8165_0_0v (by simp) n8165_0_0t2
private theorem n8165_0_0j3 : SpanFeatureComponent (atomOwner ⟨8165,by decide⟩) 133 (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8165_0_0v (by simp) n8165_0_0t3
private theorem n8165_0_0j5 : SpanFeatureComponent (atomOwner ⟨8165,by decide⟩) 133 (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8165_0_0v (by simp) n8165_0_0t5
private theorem n8165_0_0j6 : SpanFeatureComponent (atomOwner ⟨8165,by decide⟩) 133 (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8165_0_0v (fun _ => activeSpan133) n8165_0_0t6
private theorem n8165_0_0j7 : SpanFeatureComponent (atomOwner ⟨8165,by decide⟩) 133 (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8165_0_0v (by simp) n8165_0_0t7
private theorem n8165_0_0j8 : SpanFeatureComponent (atomOwner ⟨8165,by decide⟩) 133 (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8165_0_0v (by simp) n8165_0_0t8
private theorem n8165_0_0j9 : SpanFeatureComponent (atomOwner ⟨8165,by decide⟩) 133 (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8165_0_0v (by simp) n8165_0_0t9
private theorem n8165_0_0j4 : SpanFeatureComponent (atomOwner ⟨8165,by decide⟩) 133 (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8165_valid endpointValue8166_valid endpointPass8165_4
private theorem n8165_0_0j10 : SpanFeatureComponent (atomOwner ⟨8165,by decide⟩) 133 (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8165_valid endpointValue8166_valid endpointPass8165_10
theorem atomReplay8165 : Numerics.SpanFeatureBounds (atomOwner ⟨8165,by decide⟩) (atomSpan ⟨8165,by decide⟩) (atomLeft ⟨8165,by decide⟩) (atomRight ⟨8165,by decide⟩) := by
  have hs : atomSpan ⟨8165,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8165,by decide⟩ = (⟨3774916243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8165,by decide⟩ = (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8165_0_0j0
  · exact n8165_0_0j1
  · exact n8165_0_0j2
  · exact n8165_0_0j3
  · exact n8165_0_0j4
  · exact n8165_0_0j5
  · exact n8165_0_0j6
  · exact n8165_0_0j7
  · exact n8165_0_0j8
  · exact n8165_0_0j9
  · exact n8165_0_0j10
private theorem n8166_0_0j0 : SpanFeatureComponent (atomOwner ⟨8166,by decide⟩) 133 (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) (⟨17476951,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8166_0_0v (by simp) n8166_0_0t0
private theorem n8166_0_0j1 : SpanFeatureComponent (atomOwner ⟨8166,by decide⟩) 133 (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) (⟨17476951,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8166_0_0v (by simp) n8166_0_0t1
private theorem n8166_0_0j2 : SpanFeatureComponent (atomOwner ⟨8166,by decide⟩) 133 (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) (⟨17476951,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8166_0_0v (by simp) n8166_0_0t2
private theorem n8166_0_0j3 : SpanFeatureComponent (atomOwner ⟨8166,by decide⟩) 133 (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) (⟨17476951,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8166_0_0v (by simp) n8166_0_0t3
private theorem n8166_0_0j5 : SpanFeatureComponent (atomOwner ⟨8166,by decide⟩) 133 (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) (⟨17476951,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8166_0_0v (by simp) n8166_0_0t5
private theorem n8166_0_0j6 : SpanFeatureComponent (atomOwner ⟨8166,by decide⟩) 133 (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) (⟨17476951,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8166_0_0v (fun _ => activeSpan133) n8166_0_0t6
private theorem n8166_0_0j7 : SpanFeatureComponent (atomOwner ⟨8166,by decide⟩) 133 (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) (⟨17476951,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8166_0_0v (by simp) n8166_0_0t7
private theorem n8166_0_0j8 : SpanFeatureComponent (atomOwner ⟨8166,by decide⟩) 133 (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) (⟨17476951,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8166_0_0v (by simp) n8166_0_0t8
private theorem n8166_0_0j9 : SpanFeatureComponent (atomOwner ⟨8166,by decide⟩) 133 (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) (⟨17476951,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8166_0_0v (by simp) n8166_0_0t9
private theorem n8166_0_0j4 : SpanFeatureComponent (atomOwner ⟨8166,by decide⟩) 133 (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) (⟨17476951,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8166_valid endpointValue8167_valid endpointPass8166_4
private theorem n8166_0_0j10 : SpanFeatureComponent (atomOwner ⟨8166,by decide⟩) 133 (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) (⟨17476951,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8166_valid endpointValue8167_valid endpointPass8166_10
theorem atomReplay8166 : Numerics.SpanFeatureBounds (atomOwner ⟨8166,by decide⟩) (atomSpan ⟨8166,by decide⟩) (atomLeft ⟨8166,by decide⟩) (atomRight ⟨8166,by decide⟩) := by
  have hs : atomSpan ⟨8166,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8166,by decide⟩ = (⟨30199750381,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8166,by decide⟩ = (⟨17476951,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8166_0_0j0
  · exact n8166_0_0j1
  · exact n8166_0_0j2
  · exact n8166_0_0j3
  · exact n8166_0_0j4
  · exact n8166_0_0j5
  · exact n8166_0_0j6
  · exact n8166_0_0j7
  · exact n8166_0_0j8
  · exact n8166_0_0j9
  · exact n8166_0_0j10
private theorem n8167_0_0j0 : SpanFeatureComponent (atomOwner ⟨8167,by decide⟩) 133 (⟨17476951,26214400,by decide,by decide⟩ : ℚ) (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8167_0_0v (by simp) n8167_0_0t0
private theorem n8167_0_0j1 : SpanFeatureComponent (atomOwner ⟨8167,by decide⟩) 133 (⟨17476951,26214400,by decide,by decide⟩ : ℚ) (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8167_0_0v (by simp) n8167_0_0t1
private theorem n8167_0_0j2 : SpanFeatureComponent (atomOwner ⟨8167,by decide⟩) 133 (⟨17476951,26214400,by decide,by decide⟩ : ℚ) (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8167_0_0v (by simp) n8167_0_0t2
private theorem n8167_0_0j3 : SpanFeatureComponent (atomOwner ⟨8167,by decide⟩) 133 (⟨17476951,26214400,by decide,by decide⟩ : ℚ) (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8167_0_0v (by simp) n8167_0_0t3
private theorem n8167_0_0j5 : SpanFeatureComponent (atomOwner ⟨8167,by decide⟩) 133 (⟨17476951,26214400,by decide,by decide⟩ : ℚ) (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8167_0_0v (by simp) n8167_0_0t5
private theorem n8167_0_0j6 : SpanFeatureComponent (atomOwner ⟨8167,by decide⟩) 133 (⟨17476951,26214400,by decide,by decide⟩ : ℚ) (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8167_0_0v (fun _ => activeSpan133) n8167_0_0t6
private theorem n8167_0_0j7 : SpanFeatureComponent (atomOwner ⟨8167,by decide⟩) 133 (⟨17476951,26214400,by decide,by decide⟩ : ℚ) (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8167_0_0v (by simp) n8167_0_0t7
private theorem n8167_0_0j8 : SpanFeatureComponent (atomOwner ⟨8167,by decide⟩) 133 (⟨17476951,26214400,by decide,by decide⟩ : ℚ) (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8167_0_0v (by simp) n8167_0_0t8
private theorem n8167_0_0j9 : SpanFeatureComponent (atomOwner ⟨8167,by decide⟩) 133 (⟨17476951,26214400,by decide,by decide⟩ : ℚ) (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8167_0_0v (by simp) n8167_0_0t9
private theorem n8167_0_0j4 : SpanFeatureComponent (atomOwner ⟨8167,by decide⟩) 133 (⟨17476951,26214400,by decide,by decide⟩ : ℚ) (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8167_valid endpointValue8168_valid endpointPass8167_4
private theorem n8167_0_0j10 : SpanFeatureComponent (atomOwner ⟨8167,by decide⟩) 133 (⟨17476951,26214400,by decide,by decide⟩ : ℚ) (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8167_valid endpointValue8168_valid endpointPass8167_10
theorem atomReplay8167 : Numerics.SpanFeatureBounds (atomOwner ⟨8167,by decide⟩) (atomSpan ⟨8167,by decide⟩) (atomLeft ⟨8167,by decide⟩) (atomRight ⟨8167,by decide⟩) := by
  have hs : atomSpan ⟨8167,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8167,by decide⟩ = (⟨17476951,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8167,by decide⟩ = (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8167_0_0j0
  · exact n8167_0_0j1
  · exact n8167_0_0j2
  · exact n8167_0_0j3
  · exact n8167_0_0j4
  · exact n8167_0_0j5
  · exact n8167_0_0j6
  · exact n8167_0_0j7
  · exact n8167_0_0j8
  · exact n8167_0_0j9
  · exact n8167_0_0j10
private theorem n8168_0_0j0 : SpanFeatureComponent (atomOwner ⟨8168,by decide⟩) 133 (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8168_0_0v (by simp) n8168_0_0t0
private theorem n8168_0_0j1 : SpanFeatureComponent (atomOwner ⟨8168,by decide⟩) 133 (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8168_0_0v (by simp) n8168_0_0t1
private theorem n8168_0_0j2 : SpanFeatureComponent (atomOwner ⟨8168,by decide⟩) 133 (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8168_0_0v (by simp) n8168_0_0t2
private theorem n8168_0_0j3 : SpanFeatureComponent (atomOwner ⟨8168,by decide⟩) 133 (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8168_0_0v (by simp) n8168_0_0t3
private theorem n8168_0_0j5 : SpanFeatureComponent (atomOwner ⟨8168,by decide⟩) 133 (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8168_0_0v (by simp) n8168_0_0t5
private theorem n8168_0_0j6 : SpanFeatureComponent (atomOwner ⟨8168,by decide⟩) 133 (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8168_0_0v (fun _ => activeSpan133) n8168_0_0t6
private theorem n8168_0_0j7 : SpanFeatureComponent (atomOwner ⟨8168,by decide⟩) 133 (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8168_0_0v (by simp) n8168_0_0t7
private theorem n8168_0_0j8 : SpanFeatureComponent (atomOwner ⟨8168,by decide⟩) 133 (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8168_0_0v (by simp) n8168_0_0t8
private theorem n8168_0_0j9 : SpanFeatureComponent (atomOwner ⟨8168,by decide⟩) 133 (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8168_0_0v (by simp) n8168_0_0t9
private theorem n8168_0_0j4 : SpanFeatureComponent (atomOwner ⟨8168,by decide⟩) 133 (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8168_valid endpointValue8169_valid endpointPass8168_4
private theorem n8168_0_0j10 : SpanFeatureComponent (atomOwner ⟨8168,by decide⟩) 133 (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8168_valid endpointValue8169_valid endpointPass8168_10
theorem atomReplay8168 : Numerics.SpanFeatureBounds (atomOwner ⟨8168,by decide⟩) (atomSpan ⟨8168,by decide⟩) (atomLeft ⟨8168,by decide⟩) (atomRight ⟨8168,by decide⟩) := by
  have hs : atomSpan ⟨8168,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8168,by decide⟩ = (⟨30200592779,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8168,by decide⟩ = (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8168_0_0j0
  · exact n8168_0_0j1
  · exact n8168_0_0j2
  · exact n8168_0_0j3
  · exact n8168_0_0j4
  · exact n8168_0_0j5
  · exact n8168_0_0j6
  · exact n8168_0_0j7
  · exact n8168_0_0j8
  · exact n8168_0_0j9
  · exact n8168_0_0j10
private theorem n8169_0_0j0 : SpanFeatureComponent (atomOwner ⟨8169,by decide⟩) 133 (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8169_0_0v (by simp) n8169_0_0t0
private theorem n8169_0_0j1 : SpanFeatureComponent (atomOwner ⟨8169,by decide⟩) 133 (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8169_0_0v (by simp) n8169_0_0t1
private theorem n8169_0_0j2 : SpanFeatureComponent (atomOwner ⟨8169,by decide⟩) 133 (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8169_0_0v (by simp) n8169_0_0t2
private theorem n8169_0_0j3 : SpanFeatureComponent (atomOwner ⟨8169,by decide⟩) 133 (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8169_0_0v (by simp) n8169_0_0t3
private theorem n8169_0_0j5 : SpanFeatureComponent (atomOwner ⟨8169,by decide⟩) 133 (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8169_0_0v (by simp) n8169_0_0t5
private theorem n8169_0_0j6 : SpanFeatureComponent (atomOwner ⟨8169,by decide⟩) 133 (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8169_0_0v (fun _ => activeSpan133) n8169_0_0t6
private theorem n8169_0_0j7 : SpanFeatureComponent (atomOwner ⟨8169,by decide⟩) 133 (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8169_0_0v (by simp) n8169_0_0t7
private theorem n8169_0_0j8 : SpanFeatureComponent (atomOwner ⟨8169,by decide⟩) 133 (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8169_0_0v (by simp) n8169_0_0t8
private theorem n8169_0_0j9 : SpanFeatureComponent (atomOwner ⟨8169,by decide⟩) 133 (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8169_0_0v (by simp) n8169_0_0t9
private theorem n8169_0_0j4 : SpanFeatureComponent (atomOwner ⟨8169,by decide⟩) 133 (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8169_valid endpointValue8170_valid endpointPass8169_4
private theorem n8169_0_0j10 : SpanFeatureComponent (atomOwner ⟨8169,by decide⟩) 133 (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8169_valid endpointValue8170_valid endpointPass8169_10
theorem atomReplay8169 : Numerics.SpanFeatureBounds (atomOwner ⟨8169,by decide⟩) (atomSpan ⟨8169,by decide⟩) (atomLeft ⟨8169,by decide⟩) (atomRight ⟨8169,by decide⟩) := by
  have hs : atomSpan ⟨8169,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8169,by decide⟩ = (⟨3775126841,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8169,by decide⟩ = (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8169_0_0j0
  · exact n8169_0_0j1
  · exact n8169_0_0j2
  · exact n8169_0_0j3
  · exact n8169_0_0j4
  · exact n8169_0_0j5
  · exact n8169_0_0j6
  · exact n8169_0_0j7
  · exact n8169_0_0j8
  · exact n8169_0_0j9
  · exact n8169_0_0j10
private theorem n8170_0_0j0 : SpanFeatureComponent (atomOwner ⟨8170,by decide⟩) 133 (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) (⟨7373501,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8170_0_0v (by simp) n8170_0_0t0
private theorem n8170_0_0j1 : SpanFeatureComponent (atomOwner ⟨8170,by decide⟩) 133 (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) (⟨7373501,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8170_0_0v (by simp) n8170_0_0t1
private theorem n8170_0_0j2 : SpanFeatureComponent (atomOwner ⟨8170,by decide⟩) 133 (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) (⟨7373501,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8170_0_0v (by simp) n8170_0_0t2
private theorem n8170_0_0j3 : SpanFeatureComponent (atomOwner ⟨8170,by decide⟩) 133 (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) (⟨7373501,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8170_0_0v (by simp) n8170_0_0t3
private theorem n8170_0_0j5 : SpanFeatureComponent (atomOwner ⟨8170,by decide⟩) 133 (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) (⟨7373501,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8170_0_0v (by simp) n8170_0_0t5
private theorem n8170_0_0j6 : SpanFeatureComponent (atomOwner ⟨8170,by decide⟩) 133 (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) (⟨7373501,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8170_0_0v (fun _ => activeSpan133) n8170_0_0t6
private theorem n8170_0_0j7 : SpanFeatureComponent (atomOwner ⟨8170,by decide⟩) 133 (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) (⟨7373501,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8170_0_0v (by simp) n8170_0_0t7
private theorem n8170_0_0j8 : SpanFeatureComponent (atomOwner ⟨8170,by decide⟩) 133 (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) (⟨7373501,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8170_0_0v (by simp) n8170_0_0t8
private theorem n8170_0_0j9 : SpanFeatureComponent (atomOwner ⟨8170,by decide⟩) 133 (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) (⟨7373501,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8170_0_0v (by simp) n8170_0_0t9
private theorem n8170_0_0j4 : SpanFeatureComponent (atomOwner ⟨8170,by decide⟩) 133 (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) (⟨7373501,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8170_valid endpointValue8171_valid endpointPass8170_4
private theorem n8170_0_0j10 : SpanFeatureComponent (atomOwner ⟨8170,by decide⟩) 133 (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) (⟨7373501,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8170_valid endpointValue8171_valid endpointPass8170_10
theorem atomReplay8170 : Numerics.SpanFeatureBounds (atomOwner ⟨8170,by decide⟩) (atomSpan ⟨8170,by decide⟩) (atomLeft ⟨8170,by decide⟩) (atomRight ⟨8170,by decide⟩) := by
  have hs : atomSpan ⟨8170,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8170,by decide⟩ = (⟨1118571747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8170,by decide⟩ = (⟨7373501,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8170_0_0j0
  · exact n8170_0_0j1
  · exact n8170_0_0j2
  · exact n8170_0_0j3
  · exact n8170_0_0j4
  · exact n8170_0_0j5
  · exact n8170_0_0j6
  · exact n8170_0_0j7
  · exact n8170_0_0j8
  · exact n8170_0_0j9
  · exact n8170_0_0j10
private theorem n8171_0_0j0 : SpanFeatureComponent (atomOwner ⟨8171,by decide⟩) 133 (⟨7373501,11059200,by decide,by decide⟩ : ℚ) (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8171_0_0v (by simp) n8171_0_0t0
private theorem n8171_0_0j1 : SpanFeatureComponent (atomOwner ⟨8171,by decide⟩) 133 (⟨7373501,11059200,by decide,by decide⟩ : ℚ) (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8171_0_0v (by simp) n8171_0_0t1
private theorem n8171_0_0j2 : SpanFeatureComponent (atomOwner ⟨8171,by decide⟩) 133 (⟨7373501,11059200,by decide,by decide⟩ : ℚ) (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8171_0_0v (by simp) n8171_0_0t2
private theorem n8171_0_0j3 : SpanFeatureComponent (atomOwner ⟨8171,by decide⟩) 133 (⟨7373501,11059200,by decide,by decide⟩ : ℚ) (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8171_0_0v (by simp) n8171_0_0t3
private theorem n8171_0_0j5 : SpanFeatureComponent (atomOwner ⟨8171,by decide⟩) 133 (⟨7373501,11059200,by decide,by decide⟩ : ℚ) (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8171_0_0v (by simp) n8171_0_0t5
private theorem n8171_0_0j6 : SpanFeatureComponent (atomOwner ⟨8171,by decide⟩) 133 (⟨7373501,11059200,by decide,by decide⟩ : ℚ) (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8171_0_0v (fun _ => activeSpan133) n8171_0_0t6
private theorem n8171_0_0j7 : SpanFeatureComponent (atomOwner ⟨8171,by decide⟩) 133 (⟨7373501,11059200,by decide,by decide⟩ : ℚ) (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8171_0_0v (by simp) n8171_0_0t7
private theorem n8171_0_0j8 : SpanFeatureComponent (atomOwner ⟨8171,by decide⟩) 133 (⟨7373501,11059200,by decide,by decide⟩ : ℚ) (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8171_0_0v (by simp) n8171_0_0t8
private theorem n8171_0_0j9 : SpanFeatureComponent (atomOwner ⟨8171,by decide⟩) 133 (⟨7373501,11059200,by decide,by decide⟩ : ℚ) (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8171_0_0v (by simp) n8171_0_0t9
private theorem n8171_0_0j4 : SpanFeatureComponent (atomOwner ⟨8171,by decide⟩) 133 (⟨7373501,11059200,by decide,by decide⟩ : ℚ) (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8171_valid endpointValue8172_valid endpointPass8171_4
private theorem n8171_0_0j10 : SpanFeatureComponent (atomOwner ⟨8171,by decide⟩) 133 (⟨7373501,11059200,by decide,by decide⟩ : ℚ) (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8171_valid endpointValue8172_valid endpointPass8171_10
theorem atomReplay8171 : Numerics.SpanFeatureBounds (atomOwner ⟨8171,by decide⟩) (atomSpan ⟨8171,by decide⟩) (atomLeft ⟨8171,by decide⟩) (atomRight ⟨8171,by decide⟩) := by
  have hs : atomSpan ⟨8171,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8171,by decide⟩ = (⟨7373501,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8171,by decide⟩ = (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8171_0_0j0
  · exact n8171_0_0j1
  · exact n8171_0_0j2
  · exact n8171_0_0j3
  · exact n8171_0_0j4
  · exact n8171_0_0j5
  · exact n8171_0_0j6
  · exact n8171_0_0j7
  · exact n8171_0_0j8
  · exact n8171_0_0j9
  · exact n8171_0_0j10
private theorem n8172_0_0j0 : SpanFeatureComponent (atomOwner ⟨8172,by decide⟩) 133 (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) (⟨139827349,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8172_0_0v (by simp) n8172_0_0t0
private theorem n8172_0_0j1 : SpanFeatureComponent (atomOwner ⟨8172,by decide⟩) 133 (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) (⟨139827349,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8172_0_0v (by simp) n8172_0_0t1
private theorem n8172_0_0j2 : SpanFeatureComponent (atomOwner ⟨8172,by decide⟩) 133 (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) (⟨139827349,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8172_0_0v (by simp) n8172_0_0t2
private theorem n8172_0_0j3 : SpanFeatureComponent (atomOwner ⟨8172,by decide⟩) 133 (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) (⟨139827349,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8172_0_0v (by simp) n8172_0_0t3
private theorem n8172_0_0j5 : SpanFeatureComponent (atomOwner ⟨8172,by decide⟩) 133 (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) (⟨139827349,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8172_0_0v (by simp) n8172_0_0t5
private theorem n8172_0_0j6 : SpanFeatureComponent (atomOwner ⟨8172,by decide⟩) 133 (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) (⟨139827349,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8172_0_0v (fun _ => activeSpan133) n8172_0_0t6
private theorem n8172_0_0j7 : SpanFeatureComponent (atomOwner ⟨8172,by decide⟩) 133 (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) (⟨139827349,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8172_0_0v (by simp) n8172_0_0t7
private theorem n8172_0_0j8 : SpanFeatureComponent (atomOwner ⟨8172,by decide⟩) 133 (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) (⟨139827349,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8172_0_0v (by simp) n8172_0_0t8
private theorem n8172_0_0j9 : SpanFeatureComponent (atomOwner ⟨8172,by decide⟩) 133 (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) (⟨139827349,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8172_0_0v (by simp) n8172_0_0t9
private theorem n8172_0_0j4 : SpanFeatureComponent (atomOwner ⟨8172,by decide⟩) 133 (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) (⟨139827349,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8172_valid endpointValue8173_valid endpointPass8172_4
private theorem n8172_0_0j10 : SpanFeatureComponent (atomOwner ⟨8172,by decide⟩) 133 (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) (⟨139827349,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8172_valid endpointValue8173_valid endpointPass8172_10
theorem atomReplay8172 : Numerics.SpanFeatureBounds (atomOwner ⟨8172,by decide⟩) (atomSpan ⟨8172,by decide⟩) (atomLeft ⟨8172,by decide⟩) (atomRight ⟨8172,by decide⟩) := by
  have hs : atomSpan ⟨8172,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8172,by decide⟩ = (⟨30202283503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8172,by decide⟩ = (⟨139827349,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8172_0_0j0
  · exact n8172_0_0j1
  · exact n8172_0_0j2
  · exact n8172_0_0j3
  · exact n8172_0_0j4
  · exact n8172_0_0j5
  · exact n8172_0_0j6
  · exact n8172_0_0j7
  · exact n8172_0_0j8
  · exact n8172_0_0j9
  · exact n8172_0_0j10
private theorem n8173_0_0j0 : SpanFeatureComponent (atomOwner ⟨8173,by decide⟩) 133 (⟨139827349,209715200,by decide,by decide⟩ : ℚ) (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8173_0_0v (by simp) n8173_0_0t0
private theorem n8173_0_0j1 : SpanFeatureComponent (atomOwner ⟨8173,by decide⟩) 133 (⟨139827349,209715200,by decide,by decide⟩ : ℚ) (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8173_0_0v (by simp) n8173_0_0t1
private theorem n8173_0_0j2 : SpanFeatureComponent (atomOwner ⟨8173,by decide⟩) 133 (⟨139827349,209715200,by decide,by decide⟩ : ℚ) (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8173_0_0v (by simp) n8173_0_0t2
private theorem n8173_0_0j3 : SpanFeatureComponent (atomOwner ⟨8173,by decide⟩) 133 (⟨139827349,209715200,by decide,by decide⟩ : ℚ) (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8173_0_0v (by simp) n8173_0_0t3
private theorem n8173_0_0j5 : SpanFeatureComponent (atomOwner ⟨8173,by decide⟩) 133 (⟨139827349,209715200,by decide,by decide⟩ : ℚ) (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8173_0_0v (by simp) n8173_0_0t5
private theorem n8173_0_0j6 : SpanFeatureComponent (atomOwner ⟨8173,by decide⟩) 133 (⟨139827349,209715200,by decide,by decide⟩ : ℚ) (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8173_0_0v (fun _ => activeSpan133) n8173_0_0t6
private theorem n8173_0_0j7 : SpanFeatureComponent (atomOwner ⟨8173,by decide⟩) 133 (⟨139827349,209715200,by decide,by decide⟩ : ℚ) (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8173_0_0v (by simp) n8173_0_0t7
private theorem n8173_0_0j8 : SpanFeatureComponent (atomOwner ⟨8173,by decide⟩) 133 (⟨139827349,209715200,by decide,by decide⟩ : ℚ) (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8173_0_0v (by simp) n8173_0_0t8
private theorem n8173_0_0j9 : SpanFeatureComponent (atomOwner ⟨8173,by decide⟩) 133 (⟨139827349,209715200,by decide,by decide⟩ : ℚ) (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8173_0_0v (by simp) n8173_0_0t9
private theorem n8173_0_0j4 : SpanFeatureComponent (atomOwner ⟨8173,by decide⟩) 133 (⟨139827349,209715200,by decide,by decide⟩ : ℚ) (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8173_valid endpointValue8174_valid endpointPass8173_4
private theorem n8173_0_0j10 : SpanFeatureComponent (atomOwner ⟨8173,by decide⟩) 133 (⟨139827349,209715200,by decide,by decide⟩ : ℚ) (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8173_valid endpointValue8174_valid endpointPass8173_10
theorem atomReplay8173 : Numerics.SpanFeatureBounds (atomOwner ⟨8173,by decide⟩) (atomSpan ⟨8173,by decide⟩) (atomLeft ⟨8173,by decide⟩) (atomRight ⟨8173,by decide⟩) := by
  have hs : atomSpan ⟨8173,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8173,by decide⟩ = (⟨139827349,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8173,by decide⟩ = (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8173_0_0j0
  · exact n8173_0_0j1
  · exact n8173_0_0j2
  · exact n8173_0_0j3
  · exact n8173_0_0j4
  · exact n8173_0_0j5
  · exact n8173_0_0j6
  · exact n8173_0_0j7
  · exact n8173_0_0j8
  · exact n8173_0_0j9
  · exact n8173_0_0j10
private theorem n8174_0_0j0 : SpanFeatureComponent (atomOwner ⟨8174,by decide⟩) 133 (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) (⟨471930571,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8174_0_0v (by simp) n8174_0_0t0
private theorem n8174_0_0j1 : SpanFeatureComponent (atomOwner ⟨8174,by decide⟩) 133 (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) (⟨471930571,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8174_0_0v (by simp) n8174_0_0t1
private theorem n8174_0_0j2 : SpanFeatureComponent (atomOwner ⟨8174,by decide⟩) 133 (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) (⟨471930571,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8174_0_0v (by simp) n8174_0_0t2
private theorem n8174_0_0j3 : SpanFeatureComponent (atomOwner ⟨8174,by decide⟩) 133 (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) (⟨471930571,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8174_0_0v (by simp) n8174_0_0t3
private theorem n8174_0_0j5 : SpanFeatureComponent (atomOwner ⟨8174,by decide⟩) 133 (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) (⟨471930571,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8174_0_0v (by simp) n8174_0_0t5
private theorem n8174_0_0j6 : SpanFeatureComponent (atomOwner ⟨8174,by decide⟩) 133 (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) (⟨471930571,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8174_0_0v (fun _ => activeSpan133) n8174_0_0t6
private theorem n8174_0_0j7 : SpanFeatureComponent (atomOwner ⟨8174,by decide⟩) 133 (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) (⟨471930571,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8174_0_0v (by simp) n8174_0_0t7
private theorem n8174_0_0j8 : SpanFeatureComponent (atomOwner ⟨8174,by decide⟩) 133 (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) (⟨471930571,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8174_0_0v (by simp) n8174_0_0t8
private theorem n8174_0_0j9 : SpanFeatureComponent (atomOwner ⟨8174,by decide⟩) 133 (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) (⟨471930571,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8174_0_0v (by simp) n8174_0_0t9
private theorem n8174_0_0j4 : SpanFeatureComponent (atomOwner ⟨8174,by decide⟩) 133 (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) (⟨471930571,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8174_valid endpointValue8175_valid endpointPass8174_4
private theorem n8174_0_0j10 : SpanFeatureComponent (atomOwner ⟨8174,by decide⟩) 133 (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) (⟨471930571,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8174_valid endpointValue8175_valid endpointPass8174_10
theorem atomReplay8174 : Numerics.SpanFeatureBounds (atomOwner ⟨8174,by decide⟩) (atomSpan ⟨8174,by decide⟩) (atomLeft ⟨8174,by decide⟩) (atomRight ⟨8174,by decide⟩) := by
  have hs : atomSpan ⟨8174,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8174,by decide⟩ = (⟨30203131733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8174,by decide⟩ = (⟨471930571,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8174_0_0j0
  · exact n8174_0_0j1
  · exact n8174_0_0j2
  · exact n8174_0_0j3
  · exact n8174_0_0j4
  · exact n8174_0_0j5
  · exact n8174_0_0j6
  · exact n8174_0_0j7
  · exact n8174_0_0j8
  · exact n8174_0_0j9
  · exact n8174_0_0j10
private theorem n8175_0_0j0 : SpanFeatureComponent (atomOwner ⟨8175,by decide⟩) 133 (⟨471930571,707788800,by decide,by decide⟩ : ℚ) (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8175_0_0v (by simp) n8175_0_0t0
private theorem n8175_0_0j1 : SpanFeatureComponent (atomOwner ⟨8175,by decide⟩) 133 (⟨471930571,707788800,by decide,by decide⟩ : ℚ) (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8175_0_0v (by simp) n8175_0_0t1
private theorem n8175_0_0j2 : SpanFeatureComponent (atomOwner ⟨8175,by decide⟩) 133 (⟨471930571,707788800,by decide,by decide⟩ : ℚ) (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8175_0_0v (by simp) n8175_0_0t2
private theorem n8175_0_0j3 : SpanFeatureComponent (atomOwner ⟨8175,by decide⟩) 133 (⟨471930571,707788800,by decide,by decide⟩ : ℚ) (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8175_0_0v (by simp) n8175_0_0t3
private theorem n8175_0_0j5 : SpanFeatureComponent (atomOwner ⟨8175,by decide⟩) 133 (⟨471930571,707788800,by decide,by decide⟩ : ℚ) (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8175_0_0v (by simp) n8175_0_0t5
private theorem n8175_0_0j6 : SpanFeatureComponent (atomOwner ⟨8175,by decide⟩) 133 (⟨471930571,707788800,by decide,by decide⟩ : ℚ) (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8175_0_0v (fun _ => activeSpan133) n8175_0_0t6
private theorem n8175_0_0j7 : SpanFeatureComponent (atomOwner ⟨8175,by decide⟩) 133 (⟨471930571,707788800,by decide,by decide⟩ : ℚ) (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8175_0_0v (by simp) n8175_0_0t7
private theorem n8175_0_0j8 : SpanFeatureComponent (atomOwner ⟨8175,by decide⟩) 133 (⟨471930571,707788800,by decide,by decide⟩ : ℚ) (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8175_0_0v (by simp) n8175_0_0t8
private theorem n8175_0_0j9 : SpanFeatureComponent (atomOwner ⟨8175,by decide⟩) 133 (⟨471930571,707788800,by decide,by decide⟩ : ℚ) (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8175_0_0v (by simp) n8175_0_0t9
private theorem n8175_0_0j4 : SpanFeatureComponent (atomOwner ⟨8175,by decide⟩) 133 (⟨471930571,707788800,by decide,by decide⟩ : ℚ) (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8175_valid endpointValue8176_valid endpointPass8175_4
private theorem n8175_0_0j10 : SpanFeatureComponent (atomOwner ⟨8175,by decide⟩) 133 (⟨471930571,707788800,by decide,by decide⟩ : ℚ) (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8175_valid endpointValue8176_valid endpointPass8175_10
theorem atomReplay8175 : Numerics.SpanFeatureBounds (atomOwner ⟨8175,by decide⟩) (atomSpan ⟨8175,by decide⟩) (atomLeft ⟨8175,by decide⟩) (atomRight ⟨8175,by decide⟩) := by
  have hs : atomSpan ⟨8175,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8175,by decide⟩ = (⟨471930571,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8175,by decide⟩ = (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8175_0_0j0
  · exact n8175_0_0j1
  · exact n8175_0_0j2
  · exact n8175_0_0j3
  · exact n8175_0_0j4
  · exact n8175_0_0j5
  · exact n8175_0_0j6
  · exact n8175_0_0j7
  · exact n8175_0_0j8
  · exact n8175_0_0j9
  · exact n8175_0_0j10
private theorem n8176_0_0j0 : SpanFeatureComponent (atomOwner ⟨8176,by decide⟩) 133 (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8176_0_0v (by simp) n8176_0_0t0
private theorem n8176_0_0j1 : SpanFeatureComponent (atomOwner ⟨8176,by decide⟩) 133 (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8176_0_0v (by simp) n8176_0_0t1
private theorem n8176_0_0j2 : SpanFeatureComponent (atomOwner ⟨8176,by decide⟩) 133 (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8176_0_0v (by simp) n8176_0_0t2
private theorem n8176_0_0j3 : SpanFeatureComponent (atomOwner ⟨8176,by decide⟩) 133 (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8176_0_0v (by simp) n8176_0_0t3
private theorem n8176_0_0j5 : SpanFeatureComponent (atomOwner ⟨8176,by decide⟩) 133 (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8176_0_0v (by simp) n8176_0_0t5
private theorem n8176_0_0j6 : SpanFeatureComponent (atomOwner ⟨8176,by decide⟩) 133 (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8176_0_0v (fun _ => activeSpan133) n8176_0_0t6
private theorem n8176_0_0j7 : SpanFeatureComponent (atomOwner ⟨8176,by decide⟩) 133 (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8176_0_0v (by simp) n8176_0_0t7
private theorem n8176_0_0j8 : SpanFeatureComponent (atomOwner ⟨8176,by decide⟩) 133 (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8176_0_0v (by simp) n8176_0_0t8
private theorem n8176_0_0j9 : SpanFeatureComponent (atomOwner ⟨8176,by decide⟩) 133 (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8176_0_0v (by simp) n8176_0_0t9
private theorem n8176_0_0j4 : SpanFeatureComponent (atomOwner ⟨8176,by decide⟩) 133 (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8176_valid endpointValue8177_valid endpointPass8176_4
private theorem n8176_0_0j10 : SpanFeatureComponent (atomOwner ⟨8176,by decide⟩) 133 (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8176_valid endpointValue8177_valid endpointPass8176_10
theorem atomReplay8176 : Numerics.SpanFeatureBounds (atomOwner ⟨8176,by decide⟩) (atomSpan ⟨8176,by decide⟩) (atomLeft ⟨8176,by decide⟩) (atomRight ⟨8176,by decide⟩) := by
  have hs : atomSpan ⟨8176,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8176,by decide⟩ = (⟨1118665993,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8176,by decide⟩ = (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8176_0_0j0
  · exact n8176_0_0j1
  · exact n8176_0_0j2
  · exact n8176_0_0j3
  · exact n8176_0_0j4
  · exact n8176_0_0j5
  · exact n8176_0_0j6
  · exact n8176_0_0j7
  · exact n8176_0_0j8
  · exact n8176_0_0j9
  · exact n8176_0_0j10
private theorem n8177_0_0j0 : SpanFeatureComponent (atomOwner ⟨8177,by decide⟩) 133 (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8177_0_0v (by simp) n8177_0_0t0
private theorem n8177_0_0j1 : SpanFeatureComponent (atomOwner ⟨8177,by decide⟩) 133 (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8177_0_0v (by simp) n8177_0_0t1
private theorem n8177_0_0j2 : SpanFeatureComponent (atomOwner ⟨8177,by decide⟩) 133 (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8177_0_0v (by simp) n8177_0_0t2
private theorem n8177_0_0j3 : SpanFeatureComponent (atomOwner ⟨8177,by decide⟩) 133 (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8177_0_0v (by simp) n8177_0_0t3
private theorem n8177_0_0j5 : SpanFeatureComponent (atomOwner ⟨8177,by decide⟩) 133 (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8177_0_0v (by simp) n8177_0_0t5
private theorem n8177_0_0j6 : SpanFeatureComponent (atomOwner ⟨8177,by decide⟩) 133 (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8177_0_0v (fun _ => activeSpan133) n8177_0_0t6
private theorem n8177_0_0j7 : SpanFeatureComponent (atomOwner ⟨8177,by decide⟩) 133 (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8177_0_0v (by simp) n8177_0_0t7
private theorem n8177_0_0j8 : SpanFeatureComponent (atomOwner ⟨8177,by decide⟩) 133 (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8177_0_0v (by simp) n8177_0_0t8
private theorem n8177_0_0j9 : SpanFeatureComponent (atomOwner ⟨8177,by decide⟩) 133 (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8177_0_0v (by simp) n8177_0_0t9
private theorem n8177_0_0j4 : SpanFeatureComponent (atomOwner ⟨8177,by decide⟩) 133 (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8177_valid endpointValue8178_valid endpointPass8177_4
private theorem n8177_0_0j10 : SpanFeatureComponent (atomOwner ⟨8177,by decide⟩) 133 (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8177_valid endpointValue8178_valid endpointPass8177_10
theorem atomReplay8177 : Numerics.SpanFeatureBounds (atomOwner ⟨8177,by decide⟩) (atomSpan ⟨8177,by decide⟩) (atomLeft ⟨8177,by decide⟩) (atomRight ⟨8177,by decide⟩) := by
  have hs : atomSpan ⟨8177,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8177,by decide⟩ = (⟨3775550941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8177,by decide⟩ = (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8177_0_0j0
  · exact n8177_0_0j1
  · exact n8177_0_0j2
  · exact n8177_0_0j3
  · exact n8177_0_0j4
  · exact n8177_0_0j5
  · exact n8177_0_0j6
  · exact n8177_0_0j7
  · exact n8177_0_0j8
  · exact n8177_0_0j9
  · exact n8177_0_0j10
private theorem n8178_0_0j0 : SpanFeatureComponent (atomOwner ⟨8178,by decide⟩) 133 (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) (⟨2184987,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8178_0_0v (by simp) n8178_0_0t0
private theorem n8178_0_0j1 : SpanFeatureComponent (atomOwner ⟨8178,by decide⟩) 133 (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) (⟨2184987,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8178_0_0v (by simp) n8178_0_0t1
private theorem n8178_0_0j2 : SpanFeatureComponent (atomOwner ⟨8178,by decide⟩) 133 (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) (⟨2184987,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8178_0_0v (by simp) n8178_0_0t2
private theorem n8178_0_0j3 : SpanFeatureComponent (atomOwner ⟨8178,by decide⟩) 133 (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) (⟨2184987,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8178_0_0v (by simp) n8178_0_0t3
private theorem n8178_0_0j5 : SpanFeatureComponent (atomOwner ⟨8178,by decide⟩) 133 (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) (⟨2184987,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8178_0_0v (by simp) n8178_0_0t5
private theorem n8178_0_0j6 : SpanFeatureComponent (atomOwner ⟨8178,by decide⟩) 133 (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) (⟨2184987,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8178_0_0v (fun _ => activeSpan133) n8178_0_0t6
private theorem n8178_0_0j7 : SpanFeatureComponent (atomOwner ⟨8178,by decide⟩) 133 (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) (⟨2184987,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8178_0_0v (by simp) n8178_0_0t7
private theorem n8178_0_0j8 : SpanFeatureComponent (atomOwner ⟨8178,by decide⟩) 133 (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) (⟨2184987,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8178_0_0v (by simp) n8178_0_0t8
private theorem n8178_0_0j9 : SpanFeatureComponent (atomOwner ⟨8178,by decide⟩) 133 (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) (⟨2184987,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8178_0_0v (by simp) n8178_0_0t9
private theorem n8178_0_0j4 : SpanFeatureComponent (atomOwner ⟨8178,by decide⟩) 133 (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) (⟨2184987,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8178_valid endpointValue8179_valid endpointPass8178_4
private theorem n8178_0_0j10 : SpanFeatureComponent (atomOwner ⟨8178,by decide⟩) 133 (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) (⟨2184987,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8178_valid endpointValue8179_valid endpointPass8178_10
theorem atomReplay8178 : Numerics.SpanFeatureBounds (atomOwner ⟨8178,by decide⟩) (atomSpan ⟨8178,by decide⟩) (atomLeft ⟨8178,by decide⟩) (atomRight ⟨8178,by decide⟩) := by
  have hs : atomSpan ⟨8178,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8178,by decide⟩ = (⟨30204833689,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8178,by decide⟩ = (⟨2184987,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8178_0_0j0
  · exact n8178_0_0j1
  · exact n8178_0_0j2
  · exact n8178_0_0j3
  · exact n8178_0_0j4
  · exact n8178_0_0j5
  · exact n8178_0_0j6
  · exact n8178_0_0j7
  · exact n8178_0_0j8
  · exact n8178_0_0j9
  · exact n8178_0_0j10
private theorem n8179_0_0j0 : SpanFeatureComponent (atomOwner ⟨8179,by decide⟩) 133 (⟨2184987,3276800,by decide,by decide⟩ : ℚ) (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8179_0_0v (by simp) n8179_0_0t0
private theorem n8179_0_0j1 : SpanFeatureComponent (atomOwner ⟨8179,by decide⟩) 133 (⟨2184987,3276800,by decide,by decide⟩ : ℚ) (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8179_0_0v (by simp) n8179_0_0t1
private theorem n8179_0_0j2 : SpanFeatureComponent (atomOwner ⟨8179,by decide⟩) 133 (⟨2184987,3276800,by decide,by decide⟩ : ℚ) (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8179_0_0v (by simp) n8179_0_0t2
private theorem n8179_0_0j3 : SpanFeatureComponent (atomOwner ⟨8179,by decide⟩) 133 (⟨2184987,3276800,by decide,by decide⟩ : ℚ) (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8179_0_0v (by simp) n8179_0_0t3
private theorem n8179_0_0j5 : SpanFeatureComponent (atomOwner ⟨8179,by decide⟩) 133 (⟨2184987,3276800,by decide,by decide⟩ : ℚ) (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8179_0_0v (by simp) n8179_0_0t5
private theorem n8179_0_0j6 : SpanFeatureComponent (atomOwner ⟨8179,by decide⟩) 133 (⟨2184987,3276800,by decide,by decide⟩ : ℚ) (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8179_0_0v (fun _ => activeSpan133) n8179_0_0t6
private theorem n8179_0_0j7 : SpanFeatureComponent (atomOwner ⟨8179,by decide⟩) 133 (⟨2184987,3276800,by decide,by decide⟩ : ℚ) (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8179_0_0v (by simp) n8179_0_0t7
private theorem n8179_0_0j8 : SpanFeatureComponent (atomOwner ⟨8179,by decide⟩) 133 (⟨2184987,3276800,by decide,by decide⟩ : ℚ) (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8179_0_0v (by simp) n8179_0_0t8
private theorem n8179_0_0j9 : SpanFeatureComponent (atomOwner ⟨8179,by decide⟩) 133 (⟨2184987,3276800,by decide,by decide⟩ : ℚ) (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8179_0_0v (by simp) n8179_0_0t9
private theorem n8179_0_0j4 : SpanFeatureComponent (atomOwner ⟨8179,by decide⟩) 133 (⟨2184987,3276800,by decide,by decide⟩ : ℚ) (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8179_valid endpointValue8180_valid endpointPass8179_4
private theorem n8179_0_0j10 : SpanFeatureComponent (atomOwner ⟨8179,by decide⟩) 133 (⟨2184987,3276800,by decide,by decide⟩ : ℚ) (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8179_valid endpointValue8180_valid endpointPass8179_10
theorem atomReplay8179 : Numerics.SpanFeatureBounds (atomOwner ⟨8179,by decide⟩) (atomSpan ⟨8179,by decide⟩) (atomLeft ⟨8179,by decide⟩) (atomRight ⟨8179,by decide⟩) := by
  have hs : atomSpan ⟨8179,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8179,by decide⟩ = (⟨2184987,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8179,by decide⟩ = (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8179_0_0j0
  · exact n8179_0_0j1
  · exact n8179_0_0j2
  · exact n8179_0_0j3
  · exact n8179_0_0j4
  · exact n8179_0_0j5
  · exact n8179_0_0j6
  · exact n8179_0_0j7
  · exact n8179_0_0j8
  · exact n8179_0_0j9
  · exact n8179_0_0j10
private theorem n8180_0_0j0 : SpanFeatureComponent (atomOwner ⟨8180,by decide⟩) 133 (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8180_0_0v (by simp) n8180_0_0t0
private theorem n8180_0_0j1 : SpanFeatureComponent (atomOwner ⟨8180,by decide⟩) 133 (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8180_0_0v (by simp) n8180_0_0t1
private theorem n8180_0_0j2 : SpanFeatureComponent (atomOwner ⟨8180,by decide⟩) 133 (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8180_0_0v (by simp) n8180_0_0t2
private theorem n8180_0_0j3 : SpanFeatureComponent (atomOwner ⟨8180,by decide⟩) 133 (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8180_0_0v (by simp) n8180_0_0t3
private theorem n8180_0_0j5 : SpanFeatureComponent (atomOwner ⟨8180,by decide⟩) 133 (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8180_0_0v (by simp) n8180_0_0t5
private theorem n8180_0_0j6 : SpanFeatureComponent (atomOwner ⟨8180,by decide⟩) 133 (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8180_0_0v (fun _ => activeSpan133) n8180_0_0t6
private theorem n8180_0_0j7 : SpanFeatureComponent (atomOwner ⟨8180,by decide⟩) 133 (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8180_0_0v (by simp) n8180_0_0t7
private theorem n8180_0_0j8 : SpanFeatureComponent (atomOwner ⟨8180,by decide⟩) 133 (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8180_0_0v (by simp) n8180_0_0t8
private theorem n8180_0_0j9 : SpanFeatureComponent (atomOwner ⟨8180,by decide⟩) 133 (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8180_0_0v (by simp) n8180_0_0t9
private theorem n8180_0_0j4 : SpanFeatureComponent (atomOwner ⟨8180,by decide⟩) 133 (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8180_valid endpointValue8181_valid endpointPass8180_4
private theorem n8180_0_0j10 : SpanFeatureComponent (atomOwner ⟨8180,by decide⟩) 133 (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8180_valid endpointValue8181_valid endpointPass8180_10
theorem atomReplay8180 : Numerics.SpanFeatureBounds (atomOwner ⟨8180,by decide⟩) (atomSpan ⟨8180,by decide⟩) (atomLeft ⟨8180,by decide⟩) (atomRight ⟨8180,by decide⟩) := by
  have hs : atomSpan ⟨8180,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8180,by decide⟩ = (⟨30205687319,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8180,by decide⟩ = (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8180_0_0j0
  · exact n8180_0_0j1
  · exact n8180_0_0j2
  · exact n8180_0_0j3
  · exact n8180_0_0j4
  · exact n8180_0_0j5
  · exact n8180_0_0j6
  · exact n8180_0_0j7
  · exact n8180_0_0j8
  · exact n8180_0_0j9
  · exact n8180_0_0j10
private theorem n8181_0_0j0 : SpanFeatureComponent (atomOwner ⟨8181,by decide⟩) 133 (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8181_0_0v (by simp) n8181_0_0t0
private theorem n8181_0_0j1 : SpanFeatureComponent (atomOwner ⟨8181,by decide⟩) 133 (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8181_0_0v (by simp) n8181_0_0t1
private theorem n8181_0_0j2 : SpanFeatureComponent (atomOwner ⟨8181,by decide⟩) 133 (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8181_0_0v (by simp) n8181_0_0t2
private theorem n8181_0_0j3 : SpanFeatureComponent (atomOwner ⟨8181,by decide⟩) 133 (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8181_0_0v (by simp) n8181_0_0t3
private theorem n8181_0_0j5 : SpanFeatureComponent (atomOwner ⟨8181,by decide⟩) 133 (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8181_0_0v (by simp) n8181_0_0t5
private theorem n8181_0_0j6 : SpanFeatureComponent (atomOwner ⟨8181,by decide⟩) 133 (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8181_0_0v (fun _ => activeSpan133) n8181_0_0t6
private theorem n8181_0_0j7 : SpanFeatureComponent (atomOwner ⟨8181,by decide⟩) 133 (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8181_0_0v (by simp) n8181_0_0t7
private theorem n8181_0_0j8 : SpanFeatureComponent (atomOwner ⟨8181,by decide⟩) 133 (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8181_0_0v (by simp) n8181_0_0t8
private theorem n8181_0_0j9 : SpanFeatureComponent (atomOwner ⟨8181,by decide⟩) 133 (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8181_0_0v (by simp) n8181_0_0t9
private theorem n8181_0_0j4 : SpanFeatureComponent (atomOwner ⟨8181,by decide⟩) 133 (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8181_valid endpointValue8182_valid endpointPass8181_4
private theorem n8181_0_0j10 : SpanFeatureComponent (atomOwner ⟨8181,by decide⟩) 133 (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8181_valid endpointValue8182_valid endpointPass8181_10
theorem atomReplay8181 : Numerics.SpanFeatureBounds (atomOwner ⟨8181,by decide⟩) (atomSpan ⟨8181,by decide⟩) (atomLeft ⟨8181,by decide⟩) (atomRight ⟨8181,by decide⟩) := by
  have hs : atomSpan ⟨8181,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8181,by decide⟩ = (⟨3775764347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8181,by decide⟩ = (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8181_0_0j0
  · exact n8181_0_0j1
  · exact n8181_0_0j2
  · exact n8181_0_0j3
  · exact n8181_0_0j4
  · exact n8181_0_0j5
  · exact n8181_0_0j6
  · exact n8181_0_0j7
  · exact n8181_0_0j8
  · exact n8181_0_0j9
  · exact n8181_0_0j10
private theorem n8182_0_0j0 : SpanFeatureComponent (atomOwner ⟨8182,by decide⟩) 133 (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) (⟨471983921,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8182_0_0v (by simp) n8182_0_0t0
private theorem n8182_0_0j1 : SpanFeatureComponent (atomOwner ⟨8182,by decide⟩) 133 (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) (⟨471983921,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8182_0_0v (by simp) n8182_0_0t1
private theorem n8182_0_0j2 : SpanFeatureComponent (atomOwner ⟨8182,by decide⟩) 133 (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) (⟨471983921,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8182_0_0v (by simp) n8182_0_0t2
private theorem n8182_0_0j3 : SpanFeatureComponent (atomOwner ⟨8182,by decide⟩) 133 (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) (⟨471983921,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8182_0_0v (by simp) n8182_0_0t3
private theorem n8182_0_0j5 : SpanFeatureComponent (atomOwner ⟨8182,by decide⟩) 133 (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) (⟨471983921,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8182_0_0v (by simp) n8182_0_0t5
private theorem n8182_0_0j6 : SpanFeatureComponent (atomOwner ⟨8182,by decide⟩) 133 (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) (⟨471983921,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8182_0_0v (fun _ => activeSpan133) n8182_0_0t6
private theorem n8182_0_0j7 : SpanFeatureComponent (atomOwner ⟨8182,by decide⟩) 133 (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) (⟨471983921,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8182_0_0v (by simp) n8182_0_0t7
private theorem n8182_0_0j8 : SpanFeatureComponent (atomOwner ⟨8182,by decide⟩) 133 (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) (⟨471983921,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8182_0_0v (by simp) n8182_0_0t8
private theorem n8182_0_0j9 : SpanFeatureComponent (atomOwner ⟨8182,by decide⟩) 133 (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) (⟨471983921,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8182_0_0v (by simp) n8182_0_0t9
private theorem n8182_0_0j4 : SpanFeatureComponent (atomOwner ⟨8182,by decide⟩) 133 (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) (⟨471983921,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8182_valid endpointValue8183_valid endpointPass8182_4
private theorem n8182_0_0j10 : SpanFeatureComponent (atomOwner ⟨8182,by decide⟩) 133 (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) (⟨471983921,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8182_valid endpointValue8183_valid endpointPass8182_10
theorem atomReplay8182 : Numerics.SpanFeatureBounds (atomOwner ⟨8182,by decide⟩) (atomSpan ⟨8182,by decide⟩) (atomLeft ⟨8182,by decide⟩) (atomRight ⟨8182,by decide⟩) := by
  have hs : atomSpan ⟨8182,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8182,by decide⟩ = (⟨1118760839,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8182,by decide⟩ = (⟨471983921,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8182_0_0j0
  · exact n8182_0_0j1
  · exact n8182_0_0j2
  · exact n8182_0_0j3
  · exact n8182_0_0j4
  · exact n8182_0_0j5
  · exact n8182_0_0j6
  · exact n8182_0_0j7
  · exact n8182_0_0j8
  · exact n8182_0_0j9
  · exact n8182_0_0j10
private theorem n8183_0_0j0 : SpanFeatureComponent (atomOwner ⟨8183,by decide⟩) 133 (⟨471983921,707788800,by decide,by decide⟩ : ℚ) (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8183_0_0v (by simp) n8183_0_0t0
private theorem n8183_0_0j1 : SpanFeatureComponent (atomOwner ⟨8183,by decide⟩) 133 (⟨471983921,707788800,by decide,by decide⟩ : ℚ) (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8183_0_0v (by simp) n8183_0_0t1
private theorem n8183_0_0j2 : SpanFeatureComponent (atomOwner ⟨8183,by decide⟩) 133 (⟨471983921,707788800,by decide,by decide⟩ : ℚ) (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8183_0_0v (by simp) n8183_0_0t2
private theorem n8183_0_0j3 : SpanFeatureComponent (atomOwner ⟨8183,by decide⟩) 133 (⟨471983921,707788800,by decide,by decide⟩ : ℚ) (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8183_0_0v (by simp) n8183_0_0t3
private theorem n8183_0_0j5 : SpanFeatureComponent (atomOwner ⟨8183,by decide⟩) 133 (⟨471983921,707788800,by decide,by decide⟩ : ℚ) (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8183_0_0v (by simp) n8183_0_0t5
private theorem n8183_0_0j6 : SpanFeatureComponent (atomOwner ⟨8183,by decide⟩) 133 (⟨471983921,707788800,by decide,by decide⟩ : ℚ) (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8183_0_0v (fun _ => activeSpan133) n8183_0_0t6
private theorem n8183_0_0j7 : SpanFeatureComponent (atomOwner ⟨8183,by decide⟩) 133 (⟨471983921,707788800,by decide,by decide⟩ : ℚ) (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8183_0_0v (by simp) n8183_0_0t7
private theorem n8183_0_0j8 : SpanFeatureComponent (atomOwner ⟨8183,by decide⟩) 133 (⟨471983921,707788800,by decide,by decide⟩ : ℚ) (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8183_0_0v (by simp) n8183_0_0t8
private theorem n8183_0_0j9 : SpanFeatureComponent (atomOwner ⟨8183,by decide⟩) 133 (⟨471983921,707788800,by decide,by decide⟩ : ℚ) (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8183_0_0v (by simp) n8183_0_0t9
private theorem n8183_0_0j4 : SpanFeatureComponent (atomOwner ⟨8183,by decide⟩) 133 (⟨471983921,707788800,by decide,by decide⟩ : ℚ) (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8183_valid endpointValue8184_valid endpointPass8183_4
private theorem n8183_0_0j10 : SpanFeatureComponent (atomOwner ⟨8183,by decide⟩) 133 (⟨471983921,707788800,by decide,by decide⟩ : ℚ) (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8183_valid endpointValue8184_valid endpointPass8183_10
theorem atomReplay8183 : Numerics.SpanFeatureBounds (atomOwner ⟨8183,by decide⟩) (atomSpan ⟨8183,by decide⟩) (atomLeft ⟨8183,by decide⟩) (atomRight ⟨8183,by decide⟩) := by
  have hs : atomSpan ⟨8183,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8183,by decide⟩ = (⟨471983921,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8183,by decide⟩ = (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8183_0_0j0
  · exact n8183_0_0j1
  · exact n8183_0_0j2
  · exact n8183_0_0j3
  · exact n8183_0_0j4
  · exact n8183_0_0j5
  · exact n8183_0_0j6
  · exact n8183_0_0j7
  · exact n8183_0_0j8
  · exact n8183_0_0j9
  · exact n8183_0_0j10
private theorem n8184_0_0j0 : SpanFeatureComponent (atomOwner ⟨8184,by decide⟩) 133 (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) (⟨139851059,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8184_0_0v (by simp) n8184_0_0t0
private theorem n8184_0_0j1 : SpanFeatureComponent (atomOwner ⟨8184,by decide⟩) 133 (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) (⟨139851059,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8184_0_0v (by simp) n8184_0_0t1
private theorem n8184_0_0j2 : SpanFeatureComponent (atomOwner ⟨8184,by decide⟩) 133 (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) (⟨139851059,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8184_0_0v (by simp) n8184_0_0t2
private theorem n8184_0_0j3 : SpanFeatureComponent (atomOwner ⟨8184,by decide⟩) 133 (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) (⟨139851059,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8184_0_0v (by simp) n8184_0_0t3
private theorem n8184_0_0j5 : SpanFeatureComponent (atomOwner ⟨8184,by decide⟩) 133 (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) (⟨139851059,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8184_0_0v (by simp) n8184_0_0t5
private theorem n8184_0_0j6 : SpanFeatureComponent (atomOwner ⟨8184,by decide⟩) 133 (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) (⟨139851059,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8184_0_0v (fun _ => activeSpan133) n8184_0_0t6
private theorem n8184_0_0j7 : SpanFeatureComponent (atomOwner ⟨8184,by decide⟩) 133 (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) (⟨139851059,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8184_0_0v (by simp) n8184_0_0t7
private theorem n8184_0_0j8 : SpanFeatureComponent (atomOwner ⟨8184,by decide⟩) 133 (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) (⟨139851059,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8184_0_0v (by simp) n8184_0_0t8
private theorem n8184_0_0j9 : SpanFeatureComponent (atomOwner ⟨8184,by decide⟩) 133 (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) (⟨139851059,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8184_0_0v (by simp) n8184_0_0t9
private theorem n8184_0_0j4 : SpanFeatureComponent (atomOwner ⟨8184,by decide⟩) 133 (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) (⟨139851059,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8184_valid endpointValue8185_valid endpointPass8184_4
private theorem n8184_0_0j10 : SpanFeatureComponent (atomOwner ⟨8184,by decide⟩) 133 (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) (⟨139851059,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8184_valid endpointValue8185_valid endpointPass8184_10
theorem atomReplay8184 : Numerics.SpanFeatureBounds (atomOwner ⟨8184,by decide⟩) (atomSpan ⟨8184,by decide⟩) (atomLeft ⟨8184,by decide⟩) (atomRight ⟨8184,by decide⟩) := by
  have hs : atomSpan ⟨8184,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8184,by decide⟩ = (⟨30207399643,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8184,by decide⟩ = (⟨139851059,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8184_0_0j0
  · exact n8184_0_0j1
  · exact n8184_0_0j2
  · exact n8184_0_0j3
  · exact n8184_0_0j4
  · exact n8184_0_0j5
  · exact n8184_0_0j6
  · exact n8184_0_0j7
  · exact n8184_0_0j8
  · exact n8184_0_0j9
  · exact n8184_0_0j10
private theorem n8185_0_0j0 : SpanFeatureComponent (atomOwner ⟨8185,by decide⟩) 133 (⟨139851059,209715200,by decide,by decide⟩ : ℚ) (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8185_0_0v (by simp) n8185_0_0t0
private theorem n8185_0_0j1 : SpanFeatureComponent (atomOwner ⟨8185,by decide⟩) 133 (⟨139851059,209715200,by decide,by decide⟩ : ℚ) (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8185_0_0v (by simp) n8185_0_0t1
private theorem n8185_0_0j2 : SpanFeatureComponent (atomOwner ⟨8185,by decide⟩) 133 (⟨139851059,209715200,by decide,by decide⟩ : ℚ) (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8185_0_0v (by simp) n8185_0_0t2
private theorem n8185_0_0j3 : SpanFeatureComponent (atomOwner ⟨8185,by decide⟩) 133 (⟨139851059,209715200,by decide,by decide⟩ : ℚ) (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8185_0_0v (by simp) n8185_0_0t3
private theorem n8185_0_0j5 : SpanFeatureComponent (atomOwner ⟨8185,by decide⟩) 133 (⟨139851059,209715200,by decide,by decide⟩ : ℚ) (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8185_0_0v (by simp) n8185_0_0t5
private theorem n8185_0_0j6 : SpanFeatureComponent (atomOwner ⟨8185,by decide⟩) 133 (⟨139851059,209715200,by decide,by decide⟩ : ℚ) (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8185_0_0v (fun _ => activeSpan133) n8185_0_0t6
private theorem n8185_0_0j7 : SpanFeatureComponent (atomOwner ⟨8185,by decide⟩) 133 (⟨139851059,209715200,by decide,by decide⟩ : ℚ) (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8185_0_0v (by simp) n8185_0_0t7
private theorem n8185_0_0j8 : SpanFeatureComponent (atomOwner ⟨8185,by decide⟩) 133 (⟨139851059,209715200,by decide,by decide⟩ : ℚ) (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8185_0_0v (by simp) n8185_0_0t8
private theorem n8185_0_0j9 : SpanFeatureComponent (atomOwner ⟨8185,by decide⟩) 133 (⟨139851059,209715200,by decide,by decide⟩ : ℚ) (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8185_0_0v (by simp) n8185_0_0t9
private theorem n8185_0_0j4 : SpanFeatureComponent (atomOwner ⟨8185,by decide⟩) 133 (⟨139851059,209715200,by decide,by decide⟩ : ℚ) (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8185_valid endpointValue8186_valid endpointPass8185_4
private theorem n8185_0_0j10 : SpanFeatureComponent (atomOwner ⟨8185,by decide⟩) 133 (⟨139851059,209715200,by decide,by decide⟩ : ℚ) (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8185_valid endpointValue8186_valid endpointPass8185_10
theorem atomReplay8185 : Numerics.SpanFeatureBounds (atomOwner ⟨8185,by decide⟩) (atomSpan ⟨8185,by decide⟩) (atomLeft ⟨8185,by decide⟩) (atomRight ⟨8185,by decide⟩) := by
  have hs : atomSpan ⟨8185,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8185,by decide⟩ = (⟨139851059,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8185,by decide⟩ = (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8185_0_0j0
  · exact n8185_0_0j1
  · exact n8185_0_0j2
  · exact n8185_0_0j3
  · exact n8185_0_0j4
  · exact n8185_0_0j5
  · exact n8185_0_0j6
  · exact n8185_0_0j7
  · exact n8185_0_0j8
  · exact n8185_0_0j9
  · exact n8185_0_0j10
private theorem n8186_0_0j0 : SpanFeatureComponent (atomOwner ⟨8186,by decide⟩) 133 (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) (⟨115237,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8186_0_0v (by simp) n8186_0_0t0
private theorem n8186_0_0j1 : SpanFeatureComponent (atomOwner ⟨8186,by decide⟩) 133 (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) (⟨115237,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8186_0_0v (by simp) n8186_0_0t1
private theorem n8186_0_0j2 : SpanFeatureComponent (atomOwner ⟨8186,by decide⟩) 133 (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) (⟨115237,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8186_0_0v (by simp) n8186_0_0t2
private theorem n8186_0_0j3 : SpanFeatureComponent (atomOwner ⟨8186,by decide⟩) 133 (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) (⟨115237,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8186_0_0v (by simp) n8186_0_0t3
private theorem n8186_0_0j5 : SpanFeatureComponent (atomOwner ⟨8186,by decide⟩) 133 (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) (⟨115237,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8186_0_0v (by simp) n8186_0_0t5
private theorem n8186_0_0j6 : SpanFeatureComponent (atomOwner ⟨8186,by decide⟩) 133 (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) (⟨115237,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8186_0_0v (fun _ => activeSpan133) n8186_0_0t6
private theorem n8186_0_0j7 : SpanFeatureComponent (atomOwner ⟨8186,by decide⟩) 133 (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) (⟨115237,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8186_0_0v (by simp) n8186_0_0t7
private theorem n8186_0_0j8 : SpanFeatureComponent (atomOwner ⟨8186,by decide⟩) 133 (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) (⟨115237,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8186_0_0v (by simp) n8186_0_0t8
private theorem n8186_0_0j9 : SpanFeatureComponent (atomOwner ⟨8186,by decide⟩) 133 (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) (⟨115237,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8186_0_0v (by simp) n8186_0_0t9
private theorem n8186_0_0j4 : SpanFeatureComponent (atomOwner ⟨8186,by decide⟩) 133 (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) (⟨115237,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8186_valid endpointValue8187_valid endpointPass8186_4
private theorem n8186_0_0j10 : SpanFeatureComponent (atomOwner ⟨8186,by decide⟩) 133 (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) (⟨115237,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8186_valid endpointValue8187_valid endpointPass8186_10
theorem atomReplay8186 : Numerics.SpanFeatureBounds (atomOwner ⟨8186,by decide⟩) (atomSpan ⟨8186,by decide⟩) (atomLeft ⟨8186,by decide⟩) (atomRight ⟨8186,by decide⟩) := by
  have hs : atomSpan ⟨8186,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8186,by decide⟩ = (⟨30208258241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8186,by decide⟩ = (⟨115237,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8186_0_0j0
  · exact n8186_0_0j1
  · exact n8186_0_0j2
  · exact n8186_0_0j3
  · exact n8186_0_0j4
  · exact n8186_0_0j5
  · exact n8186_0_0j6
  · exact n8186_0_0j7
  · exact n8186_0_0j8
  · exact n8186_0_0j9
  · exact n8186_0_0j10
private theorem n8187_0_0j0 : SpanFeatureComponent (atomOwner ⟨8187,by decide⟩) 133 (⟨115237,172800,by decide,by decide⟩ : ℚ) (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8187_0_0v (by simp) n8187_0_0t0
private theorem n8187_0_0j1 : SpanFeatureComponent (atomOwner ⟨8187,by decide⟩) 133 (⟨115237,172800,by decide,by decide⟩ : ℚ) (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8187_0_0v (by simp) n8187_0_0t1
private theorem n8187_0_0j2 : SpanFeatureComponent (atomOwner ⟨8187,by decide⟩) 133 (⟨115237,172800,by decide,by decide⟩ : ℚ) (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8187_0_0v (by simp) n8187_0_0t2
private theorem n8187_0_0j3 : SpanFeatureComponent (atomOwner ⟨8187,by decide⟩) 133 (⟨115237,172800,by decide,by decide⟩ : ℚ) (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8187_0_0v (by simp) n8187_0_0t3
private theorem n8187_0_0j5 : SpanFeatureComponent (atomOwner ⟨8187,by decide⟩) 133 (⟨115237,172800,by decide,by decide⟩ : ℚ) (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8187_0_0v (by simp) n8187_0_0t5
private theorem n8187_0_0j6 : SpanFeatureComponent (atomOwner ⟨8187,by decide⟩) 133 (⟨115237,172800,by decide,by decide⟩ : ℚ) (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8187_0_0v (fun _ => activeSpan133) n8187_0_0t6
private theorem n8187_0_0j7 : SpanFeatureComponent (atomOwner ⟨8187,by decide⟩) 133 (⟨115237,172800,by decide,by decide⟩ : ℚ) (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8187_0_0v (by simp) n8187_0_0t7
private theorem n8187_0_0j8 : SpanFeatureComponent (atomOwner ⟨8187,by decide⟩) 133 (⟨115237,172800,by decide,by decide⟩ : ℚ) (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8187_0_0v (by simp) n8187_0_0t8
private theorem n8187_0_0j9 : SpanFeatureComponent (atomOwner ⟨8187,by decide⟩) 133 (⟨115237,172800,by decide,by decide⟩ : ℚ) (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8187_0_0v (by simp) n8187_0_0t9
private theorem n8187_0_0j4 : SpanFeatureComponent (atomOwner ⟨8187,by decide⟩) 133 (⟨115237,172800,by decide,by decide⟩ : ℚ) (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8187_valid endpointValue8188_valid endpointPass8187_4
private theorem n8187_0_0j10 : SpanFeatureComponent (atomOwner ⟨8187,by decide⟩) 133 (⟨115237,172800,by decide,by decide⟩ : ℚ) (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8187_valid endpointValue8188_valid endpointPass8187_10
theorem atomReplay8187 : Numerics.SpanFeatureBounds (atomOwner ⟨8187,by decide⟩) (atomSpan ⟨8187,by decide⟩) (atomLeft ⟨8187,by decide⟩) (atomRight ⟨8187,by decide⟩) := by
  have hs : atomSpan ⟨8187,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8187,by decide⟩ = (⟨115237,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8187,by decide⟩ = (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8187_0_0j0
  · exact n8187_0_0j1
  · exact n8187_0_0j2
  · exact n8187_0_0j3
  · exact n8187_0_0j4
  · exact n8187_0_0j5
  · exact n8187_0_0j6
  · exact n8187_0_0j7
  · exact n8187_0_0j8
  · exact n8187_0_0j9
  · exact n8187_0_0j10
private theorem n8188_0_0j0 : SpanFeatureComponent (atomOwner ⟨8188,by decide⟩) 133 (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8188_0_0v (by simp) n8188_0_0t0
private theorem n8188_0_0j1 : SpanFeatureComponent (atomOwner ⟨8188,by decide⟩) 133 (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8188_0_0v (by simp) n8188_0_0t1
private theorem n8188_0_0j2 : SpanFeatureComponent (atomOwner ⟨8188,by decide⟩) 133 (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8188_0_0v (by simp) n8188_0_0t2
private theorem n8188_0_0j3 : SpanFeatureComponent (atomOwner ⟨8188,by decide⟩) 133 (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8188_0_0v (by simp) n8188_0_0t3
private theorem n8188_0_0j5 : SpanFeatureComponent (atomOwner ⟨8188,by decide⟩) 133 (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8188_0_0v (by simp) n8188_0_0t5
private theorem n8188_0_0j6 : SpanFeatureComponent (atomOwner ⟨8188,by decide⟩) 133 (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8188_0_0v (fun _ => activeSpan133) n8188_0_0t6
private theorem n8188_0_0j7 : SpanFeatureComponent (atomOwner ⟨8188,by decide⟩) 133 (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8188_0_0v (by simp) n8188_0_0t7
private theorem n8188_0_0j8 : SpanFeatureComponent (atomOwner ⟨8188,by decide⟩) 133 (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8188_0_0v (by simp) n8188_0_0t8
private theorem n8188_0_0j9 : SpanFeatureComponent (atomOwner ⟨8188,by decide⟩) 133 (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8188_0_0v (by simp) n8188_0_0t9
private theorem n8188_0_0j4 : SpanFeatureComponent (atomOwner ⟨8188,by decide⟩) 133 (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8188_valid endpointValue8189_valid endpointPass8188_4
private theorem n8188_0_0j10 : SpanFeatureComponent (atomOwner ⟨8188,by decide⟩) 133 (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8188_valid endpointValue8189_valid endpointPass8188_10
theorem atomReplay8188 : Numerics.SpanFeatureBounds (atomOwner ⟨8188,by decide⟩) (atomSpan ⟨8188,by decide⟩) (atomLeft ⟨8188,by decide⟩) (atomRight ⟨8188,by decide⟩) := by
  have hs : atomSpan ⟨8188,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8188,by decide⟩ = (⟨1118856237,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8188,by decide⟩ = (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8188_0_0j0
  · exact n8188_0_0j1
  · exact n8188_0_0j2
  · exact n8188_0_0j3
  · exact n8188_0_0j4
  · exact n8188_0_0j5
  · exact n8188_0_0j6
  · exact n8188_0_0j7
  · exact n8188_0_0j8
  · exact n8188_0_0j9
  · exact n8188_0_0j10
private theorem n8189_0_0j0 : SpanFeatureComponent (atomOwner ⟨8189,by decide⟩) 133 (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8189_0_0v (by simp) n8189_0_0t0
private theorem n8189_0_0j1 : SpanFeatureComponent (atomOwner ⟨8189,by decide⟩) 133 (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8189_0_0v (by simp) n8189_0_0t1
private theorem n8189_0_0j2 : SpanFeatureComponent (atomOwner ⟨8189,by decide⟩) 133 (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8189_0_0v (by simp) n8189_0_0t2
private theorem n8189_0_0j3 : SpanFeatureComponent (atomOwner ⟨8189,by decide⟩) 133 (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8189_0_0v (by simp) n8189_0_0t3
private theorem n8189_0_0j5 : SpanFeatureComponent (atomOwner ⟨8189,by decide⟩) 133 (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8189_0_0v (by simp) n8189_0_0t5
private theorem n8189_0_0j6 : SpanFeatureComponent (atomOwner ⟨8189,by decide⟩) 133 (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8189_0_0v (fun _ => activeSpan133) n8189_0_0t6
private theorem n8189_0_0j7 : SpanFeatureComponent (atomOwner ⟨8189,by decide⟩) 133 (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8189_0_0v (by simp) n8189_0_0t7
private theorem n8189_0_0j8 : SpanFeatureComponent (atomOwner ⟨8189,by decide⟩) 133 (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8189_0_0v (by simp) n8189_0_0t8
private theorem n8189_0_0j9 : SpanFeatureComponent (atomOwner ⟨8189,by decide⟩) 133 (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8189_0_0v (by simp) n8189_0_0t9
private theorem n8189_0_0j4 : SpanFeatureComponent (atomOwner ⟨8189,by decide⟩) 133 (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8189_valid endpointValue8190_valid endpointPass8189_4
private theorem n8189_0_0j10 : SpanFeatureComponent (atomOwner ⟨8189,by decide⟩) 133 (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8189_valid endpointValue8190_valid endpointPass8189_10
theorem atomReplay8189 : Numerics.SpanFeatureBounds (atomOwner ⟨8189,by decide⟩) (atomSpan ⟨8189,by decide⟩) (atomLeft ⟨8189,by decide⟩) (atomRight ⟨8189,by decide⟩) := by
  have hs : atomSpan ⟨8189,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8189,by decide⟩ = (⟨3776193631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8189,by decide⟩ = (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8189_0_0j0
  · exact n8189_0_0j1
  · exact n8189_0_0j2
  · exact n8189_0_0j3
  · exact n8189_0_0j4
  · exact n8189_0_0j5
  · exact n8189_0_0j6
  · exact n8189_0_0j7
  · exact n8189_0_0j8
  · exact n8189_0_0j9
  · exact n8189_0_0j10
private theorem n8190_0_0j0 : SpanFeatureComponent (atomOwner ⟨8190,by decide⟩) 133 (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) (⟨17482877,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8190_0_0v (by simp) n8190_0_0t0
private theorem n8190_0_0j1 : SpanFeatureComponent (atomOwner ⟨8190,by decide⟩) 133 (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) (⟨17482877,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8190_0_0v (by simp) n8190_0_0t1
private theorem n8190_0_0j2 : SpanFeatureComponent (atomOwner ⟨8190,by decide⟩) 133 (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) (⟨17482877,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8190_0_0v (by simp) n8190_0_0t2
private theorem n8190_0_0j3 : SpanFeatureComponent (atomOwner ⟨8190,by decide⟩) 133 (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) (⟨17482877,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8190_0_0v (by simp) n8190_0_0t3
private theorem n8190_0_0j5 : SpanFeatureComponent (atomOwner ⟨8190,by decide⟩) 133 (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) (⟨17482877,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8190_0_0v (by simp) n8190_0_0t5
private theorem n8190_0_0j6 : SpanFeatureComponent (atomOwner ⟨8190,by decide⟩) 133 (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) (⟨17482877,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8190_0_0v (fun _ => activeSpan133) n8190_0_0t6
private theorem n8190_0_0j7 : SpanFeatureComponent (atomOwner ⟨8190,by decide⟩) 133 (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) (⟨17482877,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8190_0_0v (by simp) n8190_0_0t7
private theorem n8190_0_0j8 : SpanFeatureComponent (atomOwner ⟨8190,by decide⟩) 133 (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) (⟨17482877,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8190_0_0v (by simp) n8190_0_0t8
private theorem n8190_0_0j9 : SpanFeatureComponent (atomOwner ⟨8190,by decide⟩) 133 (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) (⟨17482877,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8190_0_0v (by simp) n8190_0_0t9
private theorem n8190_0_0j4 : SpanFeatureComponent (atomOwner ⟨8190,by decide⟩) 133 (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) (⟨17482877,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8190_valid endpointValue8191_valid endpointPass8190_4
private theorem n8190_0_0j10 : SpanFeatureComponent (atomOwner ⟨8190,by decide⟩) 133 (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) (⟨17482877,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8190_valid endpointValue8191_valid endpointPass8190_10
theorem atomReplay8190 : Numerics.SpanFeatureBounds (atomOwner ⟨8190,by decide⟩) (atomSpan ⟨8190,by decide⟩) (atomLeft ⟨8190,by decide⟩) (atomRight ⟨8190,by decide⟩) := by
  have hs : atomSpan ⟨8190,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8190,by decide⟩ = (⟨30209980069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8190,by decide⟩ = (⟨17482877,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8190_0_0j0
  · exact n8190_0_0j1
  · exact n8190_0_0j2
  · exact n8190_0_0j3
  · exact n8190_0_0j4
  · exact n8190_0_0j5
  · exact n8190_0_0j6
  · exact n8190_0_0j7
  · exact n8190_0_0j8
  · exact n8190_0_0j9
  · exact n8190_0_0j10
private theorem n8191_0_0j0 : SpanFeatureComponent (atomOwner ⟨8191,by decide⟩) 133 (⟨17482877,26214400,by decide,by decide⟩ : ℚ) (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8191_0_0v (by simp) n8191_0_0t0
private theorem n8191_0_0j1 : SpanFeatureComponent (atomOwner ⟨8191,by decide⟩) 133 (⟨17482877,26214400,by decide,by decide⟩ : ℚ) (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8191_0_0v (by simp) n8191_0_0t1
private theorem n8191_0_0j2 : SpanFeatureComponent (atomOwner ⟨8191,by decide⟩) 133 (⟨17482877,26214400,by decide,by decide⟩ : ℚ) (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8191_0_0v (by simp) n8191_0_0t2
private theorem n8191_0_0j3 : SpanFeatureComponent (atomOwner ⟨8191,by decide⟩) 133 (⟨17482877,26214400,by decide,by decide⟩ : ℚ) (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8191_0_0v (by simp) n8191_0_0t3
private theorem n8191_0_0j5 : SpanFeatureComponent (atomOwner ⟨8191,by decide⟩) 133 (⟨17482877,26214400,by decide,by decide⟩ : ℚ) (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8191_0_0v (by simp) n8191_0_0t5
private theorem n8191_0_0j6 : SpanFeatureComponent (atomOwner ⟨8191,by decide⟩) 133 (⟨17482877,26214400,by decide,by decide⟩ : ℚ) (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8191_0_0v (fun _ => activeSpan133) n8191_0_0t6
private theorem n8191_0_0j7 : SpanFeatureComponent (atomOwner ⟨8191,by decide⟩) 133 (⟨17482877,26214400,by decide,by decide⟩ : ℚ) (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8191_0_0v (by simp) n8191_0_0t7
private theorem n8191_0_0j8 : SpanFeatureComponent (atomOwner ⟨8191,by decide⟩) 133 (⟨17482877,26214400,by decide,by decide⟩ : ℚ) (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8191_0_0v (by simp) n8191_0_0t8
private theorem n8191_0_0j9 : SpanFeatureComponent (atomOwner ⟨8191,by decide⟩) 133 (⟨17482877,26214400,by decide,by decide⟩ : ℚ) (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8191_0_0v (by simp) n8191_0_0t9
private theorem n8191_0_0j4 : SpanFeatureComponent (atomOwner ⟨8191,by decide⟩) 133 (⟨17482877,26214400,by decide,by decide⟩ : ℚ) (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8191_valid endpointValue8192_valid endpointPass8191_4
private theorem n8191_0_0j10 : SpanFeatureComponent (atomOwner ⟨8191,by decide⟩) 133 (⟨17482877,26214400,by decide,by decide⟩ : ℚ) (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8191_valid endpointValue8192_valid endpointPass8191_10
theorem atomReplay8191 : Numerics.SpanFeatureBounds (atomOwner ⟨8191,by decide⟩) (atomSpan ⟨8191,by decide⟩) (atomLeft ⟨8191,by decide⟩) (atomRight ⟨8191,by decide⟩) := by
  have hs : atomSpan ⟨8191,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8191,by decide⟩ = (⟨17482877,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8191,by decide⟩ = (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8191_0_0j0
  · exact n8191_0_0j1
  · exact n8191_0_0j2
  · exact n8191_0_0j3
  · exact n8191_0_0j4
  · exact n8191_0_0j5
  · exact n8191_0_0j6
  · exact n8191_0_0j7
  · exact n8191_0_0j8
  · exact n8191_0_0j9
  · exact n8191_0_0j10

theorem replayPart255 : CoversIndices AtomReplayed 8160 8192 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8160 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8160
  · intro h
    exact atomReplay8161
  · intro h
    exact atomReplay8162
  · intro h
    exact atomReplay8163
  · intro h
    exact atomReplay8164
  · intro h
    exact atomReplay8165
  · intro h
    exact atomReplay8166
  · intro h
    exact atomReplay8167
  · intro h
    exact atomReplay8168
  · intro h
    exact atomReplay8169
  · intro h
    exact atomReplay8170
  · intro h
    exact atomReplay8171
  · intro h
    exact atomReplay8172
  · intro h
    exact atomReplay8173
  · intro h
    exact atomReplay8174
  · intro h
    exact atomReplay8175
  · intro h
    exact atomReplay8176
  · intro h
    exact atomReplay8177
  · intro h
    exact atomReplay8178
  · intro h
    exact atomReplay8179
  · intro h
    exact atomReplay8180
  · intro h
    exact atomReplay8181
  · intro h
    exact atomReplay8182
  · intro h
    exact atomReplay8183
  · intro h
    exact atomReplay8184
  · intro h
    exact atomReplay8185
  · intro h
    exact atomReplay8186
  · intro h
    exact atomReplay8187
  · intro h
    exact atomReplay8188
  · intro h
    exact atomReplay8189
  · intro h
    exact atomReplay8190
  · intro h
    exact atomReplay8191
end Frankl.CertificateFeature
