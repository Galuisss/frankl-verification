import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part261
import Frankl.CertificateFeatureReplay.Part259
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8352_0_0j0 : SpanFeatureComponent (atomOwner ⟨8352,by decide⟩) 133 (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) (⟨140188879,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8352_0_0v (by simp) n8352_0_0t0
private theorem n8352_0_0j1 : SpanFeatureComponent (atomOwner ⟨8352,by decide⟩) 133 (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) (⟨140188879,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8352_0_0v (by simp) n8352_0_0t1
private theorem n8352_0_0j2 : SpanFeatureComponent (atomOwner ⟨8352,by decide⟩) 133 (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) (⟨140188879,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8352_0_0v (by simp) n8352_0_0t2
private theorem n8352_0_0j3 : SpanFeatureComponent (atomOwner ⟨8352,by decide⟩) 133 (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) (⟨140188879,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8352_0_0v (by simp) n8352_0_0t3
private theorem n8352_0_0j5 : SpanFeatureComponent (atomOwner ⟨8352,by decide⟩) 133 (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) (⟨140188879,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8352_0_0v (by simp) n8352_0_0t5
private theorem n8352_0_0j6 : SpanFeatureComponent (atomOwner ⟨8352,by decide⟩) 133 (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) (⟨140188879,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8352_0_0v (fun _ => activeSpan133) n8352_0_0t6
private theorem n8352_0_0j7 : SpanFeatureComponent (atomOwner ⟨8352,by decide⟩) 133 (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) (⟨140188879,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8352_0_0v (by simp) n8352_0_0t7
private theorem n8352_0_0j8 : SpanFeatureComponent (atomOwner ⟨8352,by decide⟩) 133 (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) (⟨140188879,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8352_0_0v (by simp) n8352_0_0t8
private theorem n8352_0_0j9 : SpanFeatureComponent (atomOwner ⟨8352,by decide⟩) 133 (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) (⟨140188879,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8352_0_0v (by simp) n8352_0_0t9
private theorem n8352_0_0j4 : SpanFeatureComponent (atomOwner ⟨8352,by decide⟩) 133 (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) (⟨140188879,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8352_valid endpointValue8353_valid endpointPass8352_4
private theorem n8352_0_0j10 : SpanFeatureComponent (atomOwner ⟨8352,by decide⟩) 133 (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) (⟨140188879,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8352_valid endpointValue8353_valid endpointPass8352_10
theorem atomReplay8352 : Numerics.SpanFeatureBounds (atomOwner ⟨8352,by decide⟩) (atomSpan ⟨8352,by decide⟩) (atomLeft ⟨8352,by decide⟩) (atomRight ⟨8352,by decide⟩) := by
  have hs : atomSpan ⟨8352,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8352,by decide⟩ = (⟨30280386403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8352,by decide⟩ = (⟨140188879,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8352_0_0j0
  · exact n8352_0_0j1
  · exact n8352_0_0j2
  · exact n8352_0_0j3
  · exact n8352_0_0j4
  · exact n8352_0_0j5
  · exact n8352_0_0j6
  · exact n8352_0_0j7
  · exact n8352_0_0j8
  · exact n8352_0_0j9
  · exact n8352_0_0j10
private theorem n8353_0_0j0 : SpanFeatureComponent (atomOwner ⟨8353,by decide⟩) 133 (⟨140188879,209715200,by decide,by decide⟩ : ℚ) (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8353_0_0v (by simp) n8353_0_0t0
private theorem n8353_0_0j1 : SpanFeatureComponent (atomOwner ⟨8353,by decide⟩) 133 (⟨140188879,209715200,by decide,by decide⟩ : ℚ) (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8353_0_0v (by simp) n8353_0_0t1
private theorem n8353_0_0j2 : SpanFeatureComponent (atomOwner ⟨8353,by decide⟩) 133 (⟨140188879,209715200,by decide,by decide⟩ : ℚ) (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8353_0_0v (by simp) n8353_0_0t2
private theorem n8353_0_0j3 : SpanFeatureComponent (atomOwner ⟨8353,by decide⟩) 133 (⟨140188879,209715200,by decide,by decide⟩ : ℚ) (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8353_0_0v (by simp) n8353_0_0t3
private theorem n8353_0_0j5 : SpanFeatureComponent (atomOwner ⟨8353,by decide⟩) 133 (⟨140188879,209715200,by decide,by decide⟩ : ℚ) (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8353_0_0v (by simp) n8353_0_0t5
private theorem n8353_0_0j6 : SpanFeatureComponent (atomOwner ⟨8353,by decide⟩) 133 (⟨140188879,209715200,by decide,by decide⟩ : ℚ) (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8353_0_0v (fun _ => activeSpan133) n8353_0_0t6
private theorem n8353_0_0j7 : SpanFeatureComponent (atomOwner ⟨8353,by decide⟩) 133 (⟨140188879,209715200,by decide,by decide⟩ : ℚ) (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8353_0_0v (by simp) n8353_0_0t7
private theorem n8353_0_0j8 : SpanFeatureComponent (atomOwner ⟨8353,by decide⟩) 133 (⟨140188879,209715200,by decide,by decide⟩ : ℚ) (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8353_0_0v (by simp) n8353_0_0t8
private theorem n8353_0_0j9 : SpanFeatureComponent (atomOwner ⟨8353,by decide⟩) 133 (⟨140188879,209715200,by decide,by decide⟩ : ℚ) (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8353_0_0v (by simp) n8353_0_0t9
private theorem n8353_0_0j4 : SpanFeatureComponent (atomOwner ⟨8353,by decide⟩) 133 (⟨140188879,209715200,by decide,by decide⟩ : ℚ) (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8353_valid endpointValue8354_valid endpointPass8353_4
private theorem n8353_0_0j10 : SpanFeatureComponent (atomOwner ⟨8353,by decide⟩) 133 (⟨140188879,209715200,by decide,by decide⟩ : ℚ) (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8353_valid endpointValue8354_valid endpointPass8353_10
theorem atomReplay8353 : Numerics.SpanFeatureBounds (atomOwner ⟨8353,by decide⟩) (atomSpan ⟨8353,by decide⟩) (atomLeft ⟨8353,by decide⟩) (atomRight ⟨8353,by decide⟩) := by
  have hs : atomSpan ⟨8353,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8353,by decide⟩ = (⟨140188879,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8353,by decide⟩ = (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8353_0_0j0
  · exact n8353_0_0j1
  · exact n8353_0_0j2
  · exact n8353_0_0j3
  · exact n8353_0_0j4
  · exact n8353_0_0j5
  · exact n8353_0_0j6
  · exact n8353_0_0j7
  · exact n8353_0_0j8
  · exact n8353_0_0j9
  · exact n8353_0_0j10
private theorem n8354_0_0j0 : SpanFeatureComponent (atomOwner ⟨8354,by decide⟩) 133 (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) (⟨59143787,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8354_0_0v (by simp) n8354_0_0t0
private theorem n8354_0_0j1 : SpanFeatureComponent (atomOwner ⟨8354,by decide⟩) 133 (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) (⟨59143787,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8354_0_0v (by simp) n8354_0_0t1
private theorem n8354_0_0j2 : SpanFeatureComponent (atomOwner ⟨8354,by decide⟩) 133 (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) (⟨59143787,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8354_0_0v (by simp) n8354_0_0t2
private theorem n8354_0_0j3 : SpanFeatureComponent (atomOwner ⟨8354,by decide⟩) 133 (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) (⟨59143787,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8354_0_0v (by simp) n8354_0_0t3
private theorem n8354_0_0j5 : SpanFeatureComponent (atomOwner ⟨8354,by decide⟩) 133 (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) (⟨59143787,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8354_0_0v (by simp) n8354_0_0t5
private theorem n8354_0_0j6 : SpanFeatureComponent (atomOwner ⟨8354,by decide⟩) 133 (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) (⟨59143787,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8354_0_0v (fun _ => activeSpan133) n8354_0_0t6
private theorem n8354_0_0j7 : SpanFeatureComponent (atomOwner ⟨8354,by decide⟩) 133 (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) (⟨59143787,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8354_0_0v (by simp) n8354_0_0t7
private theorem n8354_0_0j8 : SpanFeatureComponent (atomOwner ⟨8354,by decide⟩) 133 (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) (⟨59143787,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8354_0_0v (by simp) n8354_0_0t8
private theorem n8354_0_0j9 : SpanFeatureComponent (atomOwner ⟨8354,by decide⟩) 133 (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) (⟨59143787,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8354_0_0v (by simp) n8354_0_0t9
private theorem n8354_0_0j4 : SpanFeatureComponent (atomOwner ⟨8354,by decide⟩) 133 (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) (⟨59143787,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8354_valid endpointValue8355_valid endpointPass8354_4
private theorem n8354_0_0j10 : SpanFeatureComponent (atomOwner ⟨8354,by decide⟩) 133 (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) (⟨59143787,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8354_valid endpointValue8355_valid endpointPass8354_10
theorem atomReplay8354 : Numerics.SpanFeatureBounds (atomOwner ⟨8354,by decide⟩) (atomSpan ⟨8354,by decide⟩) (atomLeft ⟨8354,by decide⟩) (atomRight ⟨8354,by decide⟩) := by
  have hs : atomSpan ⟨8354,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8354,by decide⟩ = (⟨30281208713,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8354,by decide⟩ = (⟨59143787,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8354_0_0j0
  · exact n8354_0_0j1
  · exact n8354_0_0j2
  · exact n8354_0_0j3
  · exact n8354_0_0j4
  · exact n8354_0_0j5
  · exact n8354_0_0j6
  · exact n8354_0_0j7
  · exact n8354_0_0j8
  · exact n8354_0_0j9
  · exact n8354_0_0j10
private theorem n8355_0_0j0 : SpanFeatureComponent (atomOwner ⟨8355,by decide⟩) 133 (⟨59143787,88473600,by decide,by decide⟩ : ℚ) (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8355_0_0v (by simp) n8355_0_0t0
private theorem n8355_0_0j1 : SpanFeatureComponent (atomOwner ⟨8355,by decide⟩) 133 (⟨59143787,88473600,by decide,by decide⟩ : ℚ) (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8355_0_0v (by simp) n8355_0_0t1
private theorem n8355_0_0j2 : SpanFeatureComponent (atomOwner ⟨8355,by decide⟩) 133 (⟨59143787,88473600,by decide,by decide⟩ : ℚ) (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8355_0_0v (by simp) n8355_0_0t2
private theorem n8355_0_0j3 : SpanFeatureComponent (atomOwner ⟨8355,by decide⟩) 133 (⟨59143787,88473600,by decide,by decide⟩ : ℚ) (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8355_0_0v (by simp) n8355_0_0t3
private theorem n8355_0_0j5 : SpanFeatureComponent (atomOwner ⟨8355,by decide⟩) 133 (⟨59143787,88473600,by decide,by decide⟩ : ℚ) (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8355_0_0v (by simp) n8355_0_0t5
private theorem n8355_0_0j6 : SpanFeatureComponent (atomOwner ⟨8355,by decide⟩) 133 (⟨59143787,88473600,by decide,by decide⟩ : ℚ) (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8355_0_0v (fun _ => activeSpan133) n8355_0_0t6
private theorem n8355_0_0j7 : SpanFeatureComponent (atomOwner ⟨8355,by decide⟩) 133 (⟨59143787,88473600,by decide,by decide⟩ : ℚ) (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8355_0_0v (by simp) n8355_0_0t7
private theorem n8355_0_0j8 : SpanFeatureComponent (atomOwner ⟨8355,by decide⟩) 133 (⟨59143787,88473600,by decide,by decide⟩ : ℚ) (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8355_0_0v (by simp) n8355_0_0t8
private theorem n8355_0_0j9 : SpanFeatureComponent (atomOwner ⟨8355,by decide⟩) 133 (⟨59143787,88473600,by decide,by decide⟩ : ℚ) (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8355_0_0v (by simp) n8355_0_0t9
private theorem n8355_0_0j4 : SpanFeatureComponent (atomOwner ⟨8355,by decide⟩) 133 (⟨59143787,88473600,by decide,by decide⟩ : ℚ) (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8355_valid endpointValue8356_valid endpointPass8355_4
private theorem n8355_0_0j10 : SpanFeatureComponent (atomOwner ⟨8355,by decide⟩) 133 (⟨59143787,88473600,by decide,by decide⟩ : ℚ) (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8355_valid endpointValue8356_valid endpointPass8355_10
theorem atomReplay8355 : Numerics.SpanFeatureBounds (atomOwner ⟨8355,by decide⟩) (atomSpan ⟨8355,by decide⟩) (atomLeft ⟨8355,by decide⟩) (atomRight ⟨8355,by decide⟩) := by
  have hs : atomSpan ⟨8355,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8355,by decide⟩ = (⟨59143787,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8355,by decide⟩ = (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8355_0_0j0
  · exact n8355_0_0j1
  · exact n8355_0_0j2
  · exact n8355_0_0j3
  · exact n8355_0_0j4
  · exact n8355_0_0j5
  · exact n8355_0_0j6
  · exact n8355_0_0j7
  · exact n8355_0_0j8
  · exact n8355_0_0j9
  · exact n8355_0_0j10
private theorem n8356_0_0j0 : SpanFeatureComponent (atomOwner ⟨8356,by decide⟩) 133 (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8356_0_0v (by simp) n8356_0_0t0
private theorem n8356_0_0j1 : SpanFeatureComponent (atomOwner ⟨8356,by decide⟩) 133 (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8356_0_0v (by simp) n8356_0_0t1
private theorem n8356_0_0j2 : SpanFeatureComponent (atomOwner ⟨8356,by decide⟩) 133 (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8356_0_0v (by simp) n8356_0_0t2
private theorem n8356_0_0j3 : SpanFeatureComponent (atomOwner ⟨8356,by decide⟩) 133 (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8356_0_0v (by simp) n8356_0_0t3
private theorem n8356_0_0j5 : SpanFeatureComponent (atomOwner ⟨8356,by decide⟩) 133 (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8356_0_0v (by simp) n8356_0_0t5
private theorem n8356_0_0j6 : SpanFeatureComponent (atomOwner ⟨8356,by decide⟩) 133 (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8356_0_0v (fun _ => activeSpan133) n8356_0_0t6
private theorem n8356_0_0j7 : SpanFeatureComponent (atomOwner ⟨8356,by decide⟩) 133 (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8356_0_0v (by simp) n8356_0_0t7
private theorem n8356_0_0j8 : SpanFeatureComponent (atomOwner ⟨8356,by decide⟩) 133 (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8356_0_0v (by simp) n8356_0_0t8
private theorem n8356_0_0j9 : SpanFeatureComponent (atomOwner ⟨8356,by decide⟩) 133 (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8356_0_0v (by simp) n8356_0_0t9
private theorem n8356_0_0j4 : SpanFeatureComponent (atomOwner ⟨8356,by decide⟩) 133 (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8356_valid endpointValue8357_valid endpointPass8356_4
private theorem n8356_0_0j10 : SpanFeatureComponent (atomOwner ⟨8356,by decide⟩) 133 (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8356_valid endpointValue8357_valid endpointPass8356_10
theorem atomReplay8356 : Numerics.SpanFeatureBounds (atomOwner ⟨8356,by decide⟩) (atomSpan ⟨8356,by decide⟩) (atomLeft ⟨8356,by decide⟩) (atomRight ⟨8356,by decide⟩) := by
  have hs : atomSpan ⟨8356,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8356,by decide⟩ = (⟨1121556613,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8356,by decide⟩ = (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8356_0_0j0
  · exact n8356_0_0j1
  · exact n8356_0_0j2
  · exact n8356_0_0j3
  · exact n8356_0_0j4
  · exact n8356_0_0j5
  · exact n8356_0_0j6
  · exact n8356_0_0j7
  · exact n8356_0_0j8
  · exact n8356_0_0j9
  · exact n8356_0_0j10
private theorem n8357_0_0j0 : SpanFeatureComponent (atomOwner ⟨8357,by decide⟩) 133 (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8357_0_0v (by simp) n8357_0_0t0
private theorem n8357_0_0j1 : SpanFeatureComponent (atomOwner ⟨8357,by decide⟩) 133 (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8357_0_0v (by simp) n8357_0_0t1
private theorem n8357_0_0j2 : SpanFeatureComponent (atomOwner ⟨8357,by decide⟩) 133 (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8357_0_0v (by simp) n8357_0_0t2
private theorem n8357_0_0j3 : SpanFeatureComponent (atomOwner ⟨8357,by decide⟩) 133 (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8357_0_0v (by simp) n8357_0_0t3
private theorem n8357_0_0j5 : SpanFeatureComponent (atomOwner ⟨8357,by decide⟩) 133 (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8357_0_0v (by simp) n8357_0_0t5
private theorem n8357_0_0j6 : SpanFeatureComponent (atomOwner ⟨8357,by decide⟩) 133 (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8357_0_0v (fun _ => activeSpan133) n8357_0_0t6
private theorem n8357_0_0j7 : SpanFeatureComponent (atomOwner ⟨8357,by decide⟩) 133 (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8357_0_0v (by simp) n8357_0_0t7
private theorem n8357_0_0j8 : SpanFeatureComponent (atomOwner ⟨8357,by decide⟩) 133 (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8357_0_0v (by simp) n8357_0_0t8
private theorem n8357_0_0j9 : SpanFeatureComponent (atomOwner ⟨8357,by decide⟩) 133 (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8357_0_0v (by simp) n8357_0_0t9
private theorem n8357_0_0j4 : SpanFeatureComponent (atomOwner ⟨8357,by decide⟩) 133 (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8357_valid endpointValue8358_valid endpointPass8357_4
private theorem n8357_0_0j10 : SpanFeatureComponent (atomOwner ⟨8357,by decide⟩) 133 (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8357_valid endpointValue8358_valid endpointPass8357_10
theorem atomReplay8357 : Numerics.SpanFeatureBounds (atomOwner ⟨8357,by decide⟩) (atomSpan ⟨8357,by decide⟩) (atomLeft ⟨8357,by decide⟩) (atomRight ⟨8357,by decide⟩) := by
  have hs : atomSpan ⟨8357,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8357,by decide⟩ = (⟨3785304691,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8357,by decide⟩ = (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8357_0_0j0
  · exact n8357_0_0j1
  · exact n8357_0_0j2
  · exact n8357_0_0j3
  · exact n8357_0_0j4
  · exact n8357_0_0j5
  · exact n8357_0_0j6
  · exact n8357_0_0j7
  · exact n8357_0_0j8
  · exact n8357_0_0j9
  · exact n8357_0_0j10
private theorem n8358_0_0j0 : SpanFeatureComponent (atomOwner ⟨8358,by decide⟩) 133 (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) (⟨17525031,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8358_0_0v (by simp) n8358_0_0t0
private theorem n8358_0_0j1 : SpanFeatureComponent (atomOwner ⟨8358,by decide⟩) 133 (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) (⟨17525031,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8358_0_0v (by simp) n8358_0_0t1
private theorem n8358_0_0j2 : SpanFeatureComponent (atomOwner ⟨8358,by decide⟩) 133 (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) (⟨17525031,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8358_0_0v (by simp) n8358_0_0t2
private theorem n8358_0_0j3 : SpanFeatureComponent (atomOwner ⟨8358,by decide⟩) 133 (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) (⟨17525031,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8358_0_0v (by simp) n8358_0_0t3
private theorem n8358_0_0j5 : SpanFeatureComponent (atomOwner ⟨8358,by decide⟩) 133 (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) (⟨17525031,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8358_0_0v (by simp) n8358_0_0t5
private theorem n8358_0_0j6 : SpanFeatureComponent (atomOwner ⟨8358,by decide⟩) 133 (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) (⟨17525031,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8358_0_0v (fun _ => activeSpan133) n8358_0_0t6
private theorem n8358_0_0j7 : SpanFeatureComponent (atomOwner ⟨8358,by decide⟩) 133 (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) (⟨17525031,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8358_0_0v (by simp) n8358_0_0t7
private theorem n8358_0_0j8 : SpanFeatureComponent (atomOwner ⟨8358,by decide⟩) 133 (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) (⟨17525031,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8358_0_0v (by simp) n8358_0_0t8
private theorem n8358_0_0j9 : SpanFeatureComponent (atomOwner ⟨8358,by decide⟩) 133 (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) (⟨17525031,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8358_0_0v (by simp) n8358_0_0t9
private theorem n8358_0_0j4 : SpanFeatureComponent (atomOwner ⟨8358,by decide⟩) 133 (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) (⟨17525031,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8358_valid endpointValue8359_valid endpointPass8358_4
private theorem n8358_0_0j10 : SpanFeatureComponent (atomOwner ⟨8358,by decide⟩) 133 (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) (⟨17525031,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8358_valid endpointValue8359_valid endpointPass8358_10
theorem atomReplay8358 : Numerics.SpanFeatureBounds (atomOwner ⟨8358,by decide⟩) (atomSpan ⟨8358,by decide⟩) (atomLeft ⟨8358,by decide⟩) (atomRight ⟨8358,by decide⟩) := by
  have hs : atomSpan ⟨8358,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8358,by decide⟩ = (⟨30282845869,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8358,by decide⟩ = (⟨17525031,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8358_0_0j0
  · exact n8358_0_0j1
  · exact n8358_0_0j2
  · exact n8358_0_0j3
  · exact n8358_0_0j4
  · exact n8358_0_0j5
  · exact n8358_0_0j6
  · exact n8358_0_0j7
  · exact n8358_0_0j8
  · exact n8358_0_0j9
  · exact n8358_0_0j10
private theorem n8359_0_0j0 : SpanFeatureComponent (atomOwner ⟨8359,by decide⟩) 133 (⟨17525031,26214400,by decide,by decide⟩ : ℚ) (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8359_0_0v (by simp) n8359_0_0t0
private theorem n8359_0_0j1 : SpanFeatureComponent (atomOwner ⟨8359,by decide⟩) 133 (⟨17525031,26214400,by decide,by decide⟩ : ℚ) (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8359_0_0v (by simp) n8359_0_0t1
private theorem n8359_0_0j2 : SpanFeatureComponent (atomOwner ⟨8359,by decide⟩) 133 (⟨17525031,26214400,by decide,by decide⟩ : ℚ) (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8359_0_0v (by simp) n8359_0_0t2
private theorem n8359_0_0j3 : SpanFeatureComponent (atomOwner ⟨8359,by decide⟩) 133 (⟨17525031,26214400,by decide,by decide⟩ : ℚ) (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8359_0_0v (by simp) n8359_0_0t3
private theorem n8359_0_0j5 : SpanFeatureComponent (atomOwner ⟨8359,by decide⟩) 133 (⟨17525031,26214400,by decide,by decide⟩ : ℚ) (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8359_0_0v (by simp) n8359_0_0t5
private theorem n8359_0_0j6 : SpanFeatureComponent (atomOwner ⟨8359,by decide⟩) 133 (⟨17525031,26214400,by decide,by decide⟩ : ℚ) (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8359_0_0v (fun _ => activeSpan133) n8359_0_0t6
private theorem n8359_0_0j7 : SpanFeatureComponent (atomOwner ⟨8359,by decide⟩) 133 (⟨17525031,26214400,by decide,by decide⟩ : ℚ) (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8359_0_0v (by simp) n8359_0_0t7
private theorem n8359_0_0j8 : SpanFeatureComponent (atomOwner ⟨8359,by decide⟩) 133 (⟨17525031,26214400,by decide,by decide⟩ : ℚ) (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8359_0_0v (by simp) n8359_0_0t8
private theorem n8359_0_0j9 : SpanFeatureComponent (atomOwner ⟨8359,by decide⟩) 133 (⟨17525031,26214400,by decide,by decide⟩ : ℚ) (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8359_0_0v (by simp) n8359_0_0t9
private theorem n8359_0_0j4 : SpanFeatureComponent (atomOwner ⟨8359,by decide⟩) 133 (⟨17525031,26214400,by decide,by decide⟩ : ℚ) (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8359_valid endpointValue8360_valid endpointPass8359_4
private theorem n8359_0_0j10 : SpanFeatureComponent (atomOwner ⟨8359,by decide⟩) 133 (⟨17525031,26214400,by decide,by decide⟩ : ℚ) (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8359_valid endpointValue8360_valid endpointPass8359_10
theorem atomReplay8359 : Numerics.SpanFeatureBounds (atomOwner ⟨8359,by decide⟩) (atomSpan ⟨8359,by decide⟩) (atomLeft ⟨8359,by decide⟩) (atomRight ⟨8359,by decide⟩) := by
  have hs : atomSpan ⟨8359,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8359,by decide⟩ = (⟨17525031,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8359,by decide⟩ = (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8359_0_0j0
  · exact n8359_0_0j1
  · exact n8359_0_0j2
  · exact n8359_0_0j3
  · exact n8359_0_0j4
  · exact n8359_0_0j5
  · exact n8359_0_0j6
  · exact n8359_0_0j7
  · exact n8359_0_0j8
  · exact n8359_0_0j9
  · exact n8359_0_0j10
private theorem n8360_0_0j0 : SpanFeatureComponent (atomOwner ⟨8360,by decide⟩) 133 (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8360_0_0v (by simp) n8360_0_0t0
private theorem n8360_0_0j1 : SpanFeatureComponent (atomOwner ⟨8360,by decide⟩) 133 (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8360_0_0v (by simp) n8360_0_0t1
private theorem n8360_0_0j2 : SpanFeatureComponent (atomOwner ⟨8360,by decide⟩) 133 (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8360_0_0v (by simp) n8360_0_0t2
private theorem n8360_0_0j3 : SpanFeatureComponent (atomOwner ⟨8360,by decide⟩) 133 (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8360_0_0v (by simp) n8360_0_0t3
private theorem n8360_0_0j5 : SpanFeatureComponent (atomOwner ⟨8360,by decide⟩) 133 (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8360_0_0v (by simp) n8360_0_0t5
private theorem n8360_0_0j6 : SpanFeatureComponent (atomOwner ⟨8360,by decide⟩) 133 (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8360_0_0v (fun _ => activeSpan133) n8360_0_0t6
private theorem n8360_0_0j7 : SpanFeatureComponent (atomOwner ⟨8360,by decide⟩) 133 (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8360_0_0v (by simp) n8360_0_0t7
private theorem n8360_0_0j8 : SpanFeatureComponent (atomOwner ⟨8360,by decide⟩) 133 (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8360_0_0v (by simp) n8360_0_0t8
private theorem n8360_0_0j9 : SpanFeatureComponent (atomOwner ⟨8360,by decide⟩) 133 (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8360_0_0v (by simp) n8360_0_0t9
private theorem n8360_0_0j4 : SpanFeatureComponent (atomOwner ⟨8360,by decide⟩) 133 (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8360_valid endpointValue8361_valid endpointPass8360_4
private theorem n8360_0_0j10 : SpanFeatureComponent (atomOwner ⟨8360,by decide⟩) 133 (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8360_valid endpointValue8361_valid endpointPass8360_10
theorem atomReplay8360 : Numerics.SpanFeatureBounds (atomOwner ⟨8360,by decide⟩) (atomSpan ⟨8360,by decide⟩) (atomLeft ⟨8360,by decide⟩) (atomRight ⟨8360,by decide⟩) := by
  have hs : atomSpan ⟨8360,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8360,by decide⟩ = (⟨30283660619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8360,by decide⟩ = (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8360_0_0j0
  · exact n8360_0_0j1
  · exact n8360_0_0j2
  · exact n8360_0_0j3
  · exact n8360_0_0j4
  · exact n8360_0_0j5
  · exact n8360_0_0j6
  · exact n8360_0_0j7
  · exact n8360_0_0j8
  · exact n8360_0_0j9
  · exact n8360_0_0j10
private theorem n8361_0_0j0 : SpanFeatureComponent (atomOwner ⟨8361,by decide⟩) 133 (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8361_0_0v (by simp) n8361_0_0t0
private theorem n8361_0_0j1 : SpanFeatureComponent (atomOwner ⟨8361,by decide⟩) 133 (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8361_0_0v (by simp) n8361_0_0t1
private theorem n8361_0_0j2 : SpanFeatureComponent (atomOwner ⟨8361,by decide⟩) 133 (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8361_0_0v (by simp) n8361_0_0t2
private theorem n8361_0_0j3 : SpanFeatureComponent (atomOwner ⟨8361,by decide⟩) 133 (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8361_0_0v (by simp) n8361_0_0t3
private theorem n8361_0_0j5 : SpanFeatureComponent (atomOwner ⟨8361,by decide⟩) 133 (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8361_0_0v (by simp) n8361_0_0t5
private theorem n8361_0_0j6 : SpanFeatureComponent (atomOwner ⟨8361,by decide⟩) 133 (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8361_0_0v (fun _ => activeSpan133) n8361_0_0t6
private theorem n8361_0_0j7 : SpanFeatureComponent (atomOwner ⟨8361,by decide⟩) 133 (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8361_0_0v (by simp) n8361_0_0t7
private theorem n8361_0_0j8 : SpanFeatureComponent (atomOwner ⟨8361,by decide⟩) 133 (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8361_0_0v (by simp) n8361_0_0t8
private theorem n8361_0_0j9 : SpanFeatureComponent (atomOwner ⟨8361,by decide⟩) 133 (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8361_0_0v (by simp) n8361_0_0t9
private theorem n8361_0_0j4 : SpanFeatureComponent (atomOwner ⟨8361,by decide⟩) 133 (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8361_valid endpointValue8362_valid endpointPass8361_4
private theorem n8361_0_0j10 : SpanFeatureComponent (atomOwner ⟨8361,by decide⟩) 133 (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8361_valid endpointValue8362_valid endpointPass8361_10
theorem atomReplay8361 : Numerics.SpanFeatureBounds (atomOwner ⟨8361,by decide⟩) (atomSpan ⟨8361,by decide⟩) (atomLeft ⟨8361,by decide⟩) (atomRight ⟨8361,by decide⟩) := by
  have hs : atomSpan ⟨8361,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8361,by decide⟩ = (⟨3785508377,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8361,by decide⟩ = (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8361_0_0j0
  · exact n8361_0_0j1
  · exact n8361_0_0j2
  · exact n8361_0_0j3
  · exact n8361_0_0j4
  · exact n8361_0_0j5
  · exact n8361_0_0j6
  · exact n8361_0_0j7
  · exact n8361_0_0j8
  · exact n8361_0_0j9
  · exact n8361_0_0j10
private theorem n8362_0_0j0 : SpanFeatureComponent (atomOwner ⟨8362,by decide⟩) 133 (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) (⟨7393769,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8362_0_0v (by simp) n8362_0_0t0
private theorem n8362_0_0j1 : SpanFeatureComponent (atomOwner ⟨8362,by decide⟩) 133 (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) (⟨7393769,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8362_0_0v (by simp) n8362_0_0t1
private theorem n8362_0_0j2 : SpanFeatureComponent (atomOwner ⟨8362,by decide⟩) 133 (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) (⟨7393769,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8362_0_0v (by simp) n8362_0_0t2
private theorem n8362_0_0j3 : SpanFeatureComponent (atomOwner ⟨8362,by decide⟩) 133 (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) (⟨7393769,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8362_0_0v (by simp) n8362_0_0t3
private theorem n8362_0_0j5 : SpanFeatureComponent (atomOwner ⟨8362,by decide⟩) 133 (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) (⟨7393769,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8362_0_0v (by simp) n8362_0_0t5
private theorem n8362_0_0j6 : SpanFeatureComponent (atomOwner ⟨8362,by decide⟩) 133 (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) (⟨7393769,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8362_0_0v (fun _ => activeSpan133) n8362_0_0t6
private theorem n8362_0_0j7 : SpanFeatureComponent (atomOwner ⟨8362,by decide⟩) 133 (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) (⟨7393769,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8362_0_0v (by simp) n8362_0_0t7
private theorem n8362_0_0j8 : SpanFeatureComponent (atomOwner ⟨8362,by decide⟩) 133 (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) (⟨7393769,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8362_0_0v (by simp) n8362_0_0t8
private theorem n8362_0_0j9 : SpanFeatureComponent (atomOwner ⟨8362,by decide⟩) 133 (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) (⟨7393769,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8362_0_0v (by simp) n8362_0_0t9
private theorem n8362_0_0j4 : SpanFeatureComponent (atomOwner ⟨8362,by decide⟩) 133 (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) (⟨7393769,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8362_valid endpointValue8363_valid endpointPass8362_4
private theorem n8362_0_0j10 : SpanFeatureComponent (atomOwner ⟨8362,by decide⟩) 133 (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) (⟨7393769,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8362_valid endpointValue8363_valid endpointPass8362_10
theorem atomReplay8362 : Numerics.SpanFeatureBounds (atomOwner ⟨8362,by decide⟩) (atomSpan ⟨8362,by decide⟩) (atomLeft ⟨8362,by decide⟩) (atomRight ⟨8362,by decide⟩) := by
  have hs : atomSpan ⟨8362,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8362,by decide⟩ = (⟨1121647139,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8362,by decide⟩ = (⟨7393769,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8362_0_0j0
  · exact n8362_0_0j1
  · exact n8362_0_0j2
  · exact n8362_0_0j3
  · exact n8362_0_0j4
  · exact n8362_0_0j5
  · exact n8362_0_0j6
  · exact n8362_0_0j7
  · exact n8362_0_0j8
  · exact n8362_0_0j9
  · exact n8362_0_0j10
private theorem n8363_0_0j0 : SpanFeatureComponent (atomOwner ⟨8363,by decide⟩) 133 (⟨7393769,11059200,by decide,by decide⟩ : ℚ) (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8363_0_0v (by simp) n8363_0_0t0
private theorem n8363_0_0j1 : SpanFeatureComponent (atomOwner ⟨8363,by decide⟩) 133 (⟨7393769,11059200,by decide,by decide⟩ : ℚ) (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8363_0_0v (by simp) n8363_0_0t1
private theorem n8363_0_0j2 : SpanFeatureComponent (atomOwner ⟨8363,by decide⟩) 133 (⟨7393769,11059200,by decide,by decide⟩ : ℚ) (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8363_0_0v (by simp) n8363_0_0t2
private theorem n8363_0_0j3 : SpanFeatureComponent (atomOwner ⟨8363,by decide⟩) 133 (⟨7393769,11059200,by decide,by decide⟩ : ℚ) (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8363_0_0v (by simp) n8363_0_0t3
private theorem n8363_0_0j5 : SpanFeatureComponent (atomOwner ⟨8363,by decide⟩) 133 (⟨7393769,11059200,by decide,by decide⟩ : ℚ) (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8363_0_0v (by simp) n8363_0_0t5
private theorem n8363_0_0j6 : SpanFeatureComponent (atomOwner ⟨8363,by decide⟩) 133 (⟨7393769,11059200,by decide,by decide⟩ : ℚ) (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8363_0_0v (fun _ => activeSpan133) n8363_0_0t6
private theorem n8363_0_0j7 : SpanFeatureComponent (atomOwner ⟨8363,by decide⟩) 133 (⟨7393769,11059200,by decide,by decide⟩ : ℚ) (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8363_0_0v (by simp) n8363_0_0t7
private theorem n8363_0_0j8 : SpanFeatureComponent (atomOwner ⟨8363,by decide⟩) 133 (⟨7393769,11059200,by decide,by decide⟩ : ℚ) (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8363_0_0v (by simp) n8363_0_0t8
private theorem n8363_0_0j9 : SpanFeatureComponent (atomOwner ⟨8363,by decide⟩) 133 (⟨7393769,11059200,by decide,by decide⟩ : ℚ) (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8363_0_0v (by simp) n8363_0_0t9
private theorem n8363_0_0j4 : SpanFeatureComponent (atomOwner ⟨8363,by decide⟩) 133 (⟨7393769,11059200,by decide,by decide⟩ : ℚ) (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8363_valid endpointValue8364_valid endpointPass8363_4
private theorem n8363_0_0j10 : SpanFeatureComponent (atomOwner ⟨8363,by decide⟩) 133 (⟨7393769,11059200,by decide,by decide⟩ : ℚ) (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8363_valid endpointValue8364_valid endpointPass8363_10
theorem atomReplay8363 : Numerics.SpanFeatureBounds (atomOwner ⟨8363,by decide⟩) (atomSpan ⟨8363,by decide⟩) (atomLeft ⟨8363,by decide⟩) (atomRight ⟨8363,by decide⟩) := by
  have hs : atomSpan ⟨8363,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8363,by decide⟩ = (⟨7393769,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8363,by decide⟩ = (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8363_0_0j0
  · exact n8363_0_0j1
  · exact n8363_0_0j2
  · exact n8363_0_0j3
  · exact n8363_0_0j4
  · exact n8363_0_0j5
  · exact n8363_0_0j6
  · exact n8363_0_0j7
  · exact n8363_0_0j8
  · exact n8363_0_0j9
  · exact n8363_0_0j10
private theorem n8364_0_0j0 : SpanFeatureComponent (atomOwner ⟨8364,by decide⟩) 133 (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) (⟨140211509,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8364_0_0v (by simp) n8364_0_0t0
private theorem n8364_0_0j1 : SpanFeatureComponent (atomOwner ⟨8364,by decide⟩) 133 (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) (⟨140211509,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8364_0_0v (by simp) n8364_0_0t1
private theorem n8364_0_0j2 : SpanFeatureComponent (atomOwner ⟨8364,by decide⟩) 133 (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) (⟨140211509,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8364_0_0v (by simp) n8364_0_0t2
private theorem n8364_0_0j3 : SpanFeatureComponent (atomOwner ⟨8364,by decide⟩) 133 (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) (⟨140211509,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8364_0_0v (by simp) n8364_0_0t3
private theorem n8364_0_0j5 : SpanFeatureComponent (atomOwner ⟨8364,by decide⟩) 133 (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) (⟨140211509,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8364_0_0v (by simp) n8364_0_0t5
private theorem n8364_0_0j6 : SpanFeatureComponent (atomOwner ⟨8364,by decide⟩) 133 (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) (⟨140211509,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8364_0_0v (fun _ => activeSpan133) n8364_0_0t6
private theorem n8364_0_0j7 : SpanFeatureComponent (atomOwner ⟨8364,by decide⟩) 133 (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) (⟨140211509,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8364_0_0v (by simp) n8364_0_0t7
private theorem n8364_0_0j8 : SpanFeatureComponent (atomOwner ⟨8364,by decide⟩) 133 (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) (⟨140211509,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8364_0_0v (by simp) n8364_0_0t8
private theorem n8364_0_0j9 : SpanFeatureComponent (atomOwner ⟨8364,by decide⟩) 133 (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) (⟨140211509,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8364_0_0v (by simp) n8364_0_0t9
private theorem n8364_0_0j4 : SpanFeatureComponent (atomOwner ⟨8364,by decide⟩) 133 (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) (⟨140211509,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8364_valid endpointValue8365_valid endpointPass8364_4
private theorem n8364_0_0j10 : SpanFeatureComponent (atomOwner ⟨8364,by decide⟩) 133 (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) (⟨140211509,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8364_valid endpointValue8365_valid endpointPass8364_10
theorem atomReplay8364 : Numerics.SpanFeatureBounds (atomOwner ⟨8364,by decide⟩) (atomSpan ⟨8364,by decide⟩) (atomLeft ⟨8364,by decide⟩) (atomRight ⟨8364,by decide⟩) := by
  have hs : atomSpan ⟨8364,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8364,by decide⟩ = (⟨30285282223,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8364,by decide⟩ = (⟨140211509,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8364_0_0j0
  · exact n8364_0_0j1
  · exact n8364_0_0j2
  · exact n8364_0_0j3
  · exact n8364_0_0j4
  · exact n8364_0_0j5
  · exact n8364_0_0j6
  · exact n8364_0_0j7
  · exact n8364_0_0j8
  · exact n8364_0_0j9
  · exact n8364_0_0j10
private theorem n8365_0_0j0 : SpanFeatureComponent (atomOwner ⟨8365,by decide⟩) 133 (⟨140211509,209715200,by decide,by decide⟩ : ℚ) (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8365_0_0v (by simp) n8365_0_0t0
private theorem n8365_0_0j1 : SpanFeatureComponent (atomOwner ⟨8365,by decide⟩) 133 (⟨140211509,209715200,by decide,by decide⟩ : ℚ) (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8365_0_0v (by simp) n8365_0_0t1
private theorem n8365_0_0j2 : SpanFeatureComponent (atomOwner ⟨8365,by decide⟩) 133 (⟨140211509,209715200,by decide,by decide⟩ : ℚ) (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8365_0_0v (by simp) n8365_0_0t2
private theorem n8365_0_0j3 : SpanFeatureComponent (atomOwner ⟨8365,by decide⟩) 133 (⟨140211509,209715200,by decide,by decide⟩ : ℚ) (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8365_0_0v (by simp) n8365_0_0t3
private theorem n8365_0_0j5 : SpanFeatureComponent (atomOwner ⟨8365,by decide⟩) 133 (⟨140211509,209715200,by decide,by decide⟩ : ℚ) (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8365_0_0v (by simp) n8365_0_0t5
private theorem n8365_0_0j6 : SpanFeatureComponent (atomOwner ⟨8365,by decide⟩) 133 (⟨140211509,209715200,by decide,by decide⟩ : ℚ) (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8365_0_0v (fun _ => activeSpan133) n8365_0_0t6
private theorem n8365_0_0j7 : SpanFeatureComponent (atomOwner ⟨8365,by decide⟩) 133 (⟨140211509,209715200,by decide,by decide⟩ : ℚ) (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8365_0_0v (by simp) n8365_0_0t7
private theorem n8365_0_0j8 : SpanFeatureComponent (atomOwner ⟨8365,by decide⟩) 133 (⟨140211509,209715200,by decide,by decide⟩ : ℚ) (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8365_0_0v (by simp) n8365_0_0t8
private theorem n8365_0_0j9 : SpanFeatureComponent (atomOwner ⟨8365,by decide⟩) 133 (⟨140211509,209715200,by decide,by decide⟩ : ℚ) (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8365_0_0v (by simp) n8365_0_0t9
private theorem n8365_0_0j4 : SpanFeatureComponent (atomOwner ⟨8365,by decide⟩) 133 (⟨140211509,209715200,by decide,by decide⟩ : ℚ) (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8365_valid endpointValue8366_valid endpointPass8365_4
private theorem n8365_0_0j10 : SpanFeatureComponent (atomOwner ⟨8365,by decide⟩) 133 (⟨140211509,209715200,by decide,by decide⟩ : ℚ) (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8365_valid endpointValue8366_valid endpointPass8365_10
theorem atomReplay8365 : Numerics.SpanFeatureBounds (atomOwner ⟨8365,by decide⟩) (atomSpan ⟨8365,by decide⟩) (atomLeft ⟨8365,by decide⟩) (atomRight ⟨8365,by decide⟩) := by
  have hs : atomSpan ⟨8365,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8365,by decide⟩ = (⟨140211509,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8365,by decide⟩ = (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8365_0_0j0
  · exact n8365_0_0j1
  · exact n8365_0_0j2
  · exact n8365_0_0j3
  · exact n8365_0_0j4
  · exact n8365_0_0j5
  · exact n8365_0_0j6
  · exact n8365_0_0j7
  · exact n8365_0_0j8
  · exact n8365_0_0j9
  · exact n8365_0_0j10
private theorem n8366_0_0j0 : SpanFeatureComponent (atomOwner ⟨8366,by decide⟩) 133 (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) (⟨473226427,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8366_0_0v (by simp) n8366_0_0t0
private theorem n8366_0_0j1 : SpanFeatureComponent (atomOwner ⟨8366,by decide⟩) 133 (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) (⟨473226427,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8366_0_0v (by simp) n8366_0_0t1
private theorem n8366_0_0j2 : SpanFeatureComponent (atomOwner ⟨8366,by decide⟩) 133 (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) (⟨473226427,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8366_0_0v (by simp) n8366_0_0t2
private theorem n8366_0_0j3 : SpanFeatureComponent (atomOwner ⟨8366,by decide⟩) 133 (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) (⟨473226427,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8366_0_0v (by simp) n8366_0_0t3
private theorem n8366_0_0j5 : SpanFeatureComponent (atomOwner ⟨8366,by decide⟩) 133 (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) (⟨473226427,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8366_0_0v (by simp) n8366_0_0t5
private theorem n8366_0_0j6 : SpanFeatureComponent (atomOwner ⟨8366,by decide⟩) 133 (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) (⟨473226427,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8366_0_0v (fun _ => activeSpan133) n8366_0_0t6
private theorem n8366_0_0j7 : SpanFeatureComponent (atomOwner ⟨8366,by decide⟩) 133 (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) (⟨473226427,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8366_0_0v (by simp) n8366_0_0t7
private theorem n8366_0_0j8 : SpanFeatureComponent (atomOwner ⟨8366,by decide⟩) 133 (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) (⟨473226427,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8366_0_0v (by simp) n8366_0_0t8
private theorem n8366_0_0j9 : SpanFeatureComponent (atomOwner ⟨8366,by decide⟩) 133 (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) (⟨473226427,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8366_0_0v (by simp) n8366_0_0t9
private theorem n8366_0_0j4 : SpanFeatureComponent (atomOwner ⟨8366,by decide⟩) 133 (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) (⟨473226427,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8366_valid endpointValue8367_valid endpointPass8366_4
private theorem n8366_0_0j10 : SpanFeatureComponent (atomOwner ⟨8366,by decide⟩) 133 (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) (⟨473226427,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8366_valid endpointValue8367_valid endpointPass8366_10
theorem atomReplay8366 : Numerics.SpanFeatureBounds (atomOwner ⟨8366,by decide⟩) (atomSpan ⟨8366,by decide⟩) (atomLeft ⟨8366,by decide⟩) (atomRight ⟨8366,by decide⟩) := by
  have hs : atomSpan ⟨8366,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8366,by decide⟩ = (⟨30286088981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8366,by decide⟩ = (⟨473226427,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8366_0_0j0
  · exact n8366_0_0j1
  · exact n8366_0_0j2
  · exact n8366_0_0j3
  · exact n8366_0_0j4
  · exact n8366_0_0j5
  · exact n8366_0_0j6
  · exact n8366_0_0j7
  · exact n8366_0_0j8
  · exact n8366_0_0j9
  · exact n8366_0_0j10
private theorem n8367_0_0j0 : SpanFeatureComponent (atomOwner ⟨8367,by decide⟩) 133 (⟨473226427,707788800,by decide,by decide⟩ : ℚ) (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8367_0_0v (by simp) n8367_0_0t0
private theorem n8367_0_0j1 : SpanFeatureComponent (atomOwner ⟨8367,by decide⟩) 133 (⟨473226427,707788800,by decide,by decide⟩ : ℚ) (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8367_0_0v (by simp) n8367_0_0t1
private theorem n8367_0_0j2 : SpanFeatureComponent (atomOwner ⟨8367,by decide⟩) 133 (⟨473226427,707788800,by decide,by decide⟩ : ℚ) (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8367_0_0v (by simp) n8367_0_0t2
private theorem n8367_0_0j3 : SpanFeatureComponent (atomOwner ⟨8367,by decide⟩) 133 (⟨473226427,707788800,by decide,by decide⟩ : ℚ) (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8367_0_0v (by simp) n8367_0_0t3
private theorem n8367_0_0j5 : SpanFeatureComponent (atomOwner ⟨8367,by decide⟩) 133 (⟨473226427,707788800,by decide,by decide⟩ : ℚ) (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8367_0_0v (by simp) n8367_0_0t5
private theorem n8367_0_0j6 : SpanFeatureComponent (atomOwner ⟨8367,by decide⟩) 133 (⟨473226427,707788800,by decide,by decide⟩ : ℚ) (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8367_0_0v (fun _ => activeSpan133) n8367_0_0t6
private theorem n8367_0_0j7 : SpanFeatureComponent (atomOwner ⟨8367,by decide⟩) 133 (⟨473226427,707788800,by decide,by decide⟩ : ℚ) (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8367_0_0v (by simp) n8367_0_0t7
private theorem n8367_0_0j8 : SpanFeatureComponent (atomOwner ⟨8367,by decide⟩) 133 (⟨473226427,707788800,by decide,by decide⟩ : ℚ) (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8367_0_0v (by simp) n8367_0_0t8
private theorem n8367_0_0j9 : SpanFeatureComponent (atomOwner ⟨8367,by decide⟩) 133 (⟨473226427,707788800,by decide,by decide⟩ : ℚ) (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8367_0_0v (by simp) n8367_0_0t9
private theorem n8367_0_0j4 : SpanFeatureComponent (atomOwner ⟨8367,by decide⟩) 133 (⟨473226427,707788800,by decide,by decide⟩ : ℚ) (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8367_valid endpointValue8368_valid endpointPass8367_4
private theorem n8367_0_0j10 : SpanFeatureComponent (atomOwner ⟨8367,by decide⟩) 133 (⟨473226427,707788800,by decide,by decide⟩ : ℚ) (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8367_valid endpointValue8368_valid endpointPass8367_10
theorem atomReplay8367 : Numerics.SpanFeatureBounds (atomOwner ⟨8367,by decide⟩) (atomSpan ⟨8367,by decide⟩) (atomLeft ⟨8367,by decide⟩) (atomRight ⟨8367,by decide⟩) := by
  have hs : atomSpan ⟨8367,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8367,by decide⟩ = (⟨473226427,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8367,by decide⟩ = (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8367_0_0j0
  · exact n8367_0_0j1
  · exact n8367_0_0j2
  · exact n8367_0_0j3
  · exact n8367_0_0j4
  · exact n8367_0_0j5
  · exact n8367_0_0j6
  · exact n8367_0_0j7
  · exact n8367_0_0j8
  · exact n8367_0_0j9
  · exact n8367_0_0j10
private theorem n8368_0_0j0 : SpanFeatureComponent (atomOwner ⟨8368,by decide⟩) 133 (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8368_0_0v (by simp) n8368_0_0t0
private theorem n8368_0_0j1 : SpanFeatureComponent (atomOwner ⟨8368,by decide⟩) 133 (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8368_0_0v (by simp) n8368_0_0t1
private theorem n8368_0_0j2 : SpanFeatureComponent (atomOwner ⟨8368,by decide⟩) 133 (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8368_0_0v (by simp) n8368_0_0t2
private theorem n8368_0_0j3 : SpanFeatureComponent (atomOwner ⟨8368,by decide⟩) 133 (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8368_0_0v (by simp) n8368_0_0t3
private theorem n8368_0_0j5 : SpanFeatureComponent (atomOwner ⟨8368,by decide⟩) 133 (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8368_0_0v (by simp) n8368_0_0t5
private theorem n8368_0_0j6 : SpanFeatureComponent (atomOwner ⟨8368,by decide⟩) 133 (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8368_0_0v (fun _ => activeSpan133) n8368_0_0t6
private theorem n8368_0_0j7 : SpanFeatureComponent (atomOwner ⟨8368,by decide⟩) 133 (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8368_0_0v (by simp) n8368_0_0t7
private theorem n8368_0_0j8 : SpanFeatureComponent (atomOwner ⟨8368,by decide⟩) 133 (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8368_0_0v (by simp) n8368_0_0t8
private theorem n8368_0_0j9 : SpanFeatureComponent (atomOwner ⟨8368,by decide⟩) 133 (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8368_0_0v (by simp) n8368_0_0t9
private theorem n8368_0_0j4 : SpanFeatureComponent (atomOwner ⟨8368,by decide⟩) 133 (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8368_valid endpointValue8369_valid endpointPass8368_4
private theorem n8368_0_0j10 : SpanFeatureComponent (atomOwner ⟨8368,by decide⟩) 133 (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8368_valid endpointValue8369_valid endpointPass8368_10
theorem atomReplay8368 : Numerics.SpanFeatureBounds (atomOwner ⟨8368,by decide⟩) (atomSpan ⟨8368,by decide⟩) (atomLeft ⟨8368,by decide⟩) (atomRight ⟨8368,by decide⟩) := by
  have hs : atomSpan ⟨8368,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8368,by decide⟩ = (⟨1121736777,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8368,by decide⟩ = (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8368_0_0j0
  · exact n8368_0_0j1
  · exact n8368_0_0j2
  · exact n8368_0_0j3
  · exact n8368_0_0j4
  · exact n8368_0_0j5
  · exact n8368_0_0j6
  · exact n8368_0_0j7
  · exact n8368_0_0j8
  · exact n8368_0_0j9
  · exact n8368_0_0j10
private theorem n8369_0_0j0 : SpanFeatureComponent (atomOwner ⟨8369,by decide⟩) 133 (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8369_0_0v (by simp) n8369_0_0t0
private theorem n8369_0_0j1 : SpanFeatureComponent (atomOwner ⟨8369,by decide⟩) 133 (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8369_0_0v (by simp) n8369_0_0t1
private theorem n8369_0_0j2 : SpanFeatureComponent (atomOwner ⟨8369,by decide⟩) 133 (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8369_0_0v (by simp) n8369_0_0t2
private theorem n8369_0_0j3 : SpanFeatureComponent (atomOwner ⟨8369,by decide⟩) 133 (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8369_0_0v (by simp) n8369_0_0t3
private theorem n8369_0_0j5 : SpanFeatureComponent (atomOwner ⟨8369,by decide⟩) 133 (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8369_0_0v (by simp) n8369_0_0t5
private theorem n8369_0_0j6 : SpanFeatureComponent (atomOwner ⟨8369,by decide⟩) 133 (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8369_0_0v (fun _ => activeSpan133) n8369_0_0t6
private theorem n8369_0_0j7 : SpanFeatureComponent (atomOwner ⟨8369,by decide⟩) 133 (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8369_0_0v (by simp) n8369_0_0t7
private theorem n8369_0_0j8 : SpanFeatureComponent (atomOwner ⟨8369,by decide⟩) 133 (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8369_0_0v (by simp) n8369_0_0t8
private theorem n8369_0_0j9 : SpanFeatureComponent (atomOwner ⟨8369,by decide⟩) 133 (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8369_0_0v (by simp) n8369_0_0t9
private theorem n8369_0_0j4 : SpanFeatureComponent (atomOwner ⟨8369,by decide⟩) 133 (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8369_valid endpointValue8370_valid endpointPass8369_4
private theorem n8369_0_0j10 : SpanFeatureComponent (atomOwner ⟨8369,by decide⟩) 133 (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8369_valid endpointValue8370_valid endpointPass8369_10
theorem atomReplay8369 : Numerics.SpanFeatureBounds (atomOwner ⟨8369,by decide⟩) (atomSpan ⟨8369,by decide⟩) (atomLeft ⟨8369,by decide⟩) (atomRight ⟨8369,by decide⟩) := by
  have hs : atomSpan ⟨8369,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8369,by decide⟩ = (⟨3785911741,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8369,by decide⟩ = (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8369_0_0j0
  · exact n8369_0_0j1
  · exact n8369_0_0j2
  · exact n8369_0_0j3
  · exact n8369_0_0j4
  · exact n8369_0_0j5
  · exact n8369_0_0j6
  · exact n8369_0_0j7
  · exact n8369_0_0j8
  · exact n8369_0_0j9
  · exact n8369_0_0j10
private theorem n8370_0_0j0 : SpanFeatureComponent (atomOwner ⟨8370,by decide⟩) 133 (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) (⟨2190979,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8370_0_0v (by simp) n8370_0_0t0
private theorem n8370_0_0j1 : SpanFeatureComponent (atomOwner ⟨8370,by decide⟩) 133 (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) (⟨2190979,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8370_0_0v (by simp) n8370_0_0t1
private theorem n8370_0_0j2 : SpanFeatureComponent (atomOwner ⟨8370,by decide⟩) 133 (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) (⟨2190979,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8370_0_0v (by simp) n8370_0_0t2
private theorem n8370_0_0j3 : SpanFeatureComponent (atomOwner ⟨8370,by decide⟩) 133 (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) (⟨2190979,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8370_0_0v (by simp) n8370_0_0t3
private theorem n8370_0_0j5 : SpanFeatureComponent (atomOwner ⟨8370,by decide⟩) 133 (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) (⟨2190979,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8370_0_0v (by simp) n8370_0_0t5
private theorem n8370_0_0j6 : SpanFeatureComponent (atomOwner ⟨8370,by decide⟩) 133 (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) (⟨2190979,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8370_0_0v (fun _ => activeSpan133) n8370_0_0t6
private theorem n8370_0_0j7 : SpanFeatureComponent (atomOwner ⟨8370,by decide⟩) 133 (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) (⟨2190979,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8370_0_0v (by simp) n8370_0_0t7
private theorem n8370_0_0j8 : SpanFeatureComponent (atomOwner ⟨8370,by decide⟩) 133 (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) (⟨2190979,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8370_0_0v (by simp) n8370_0_0t8
private theorem n8370_0_0j9 : SpanFeatureComponent (atomOwner ⟨8370,by decide⟩) 133 (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) (⟨2190979,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8370_0_0v (by simp) n8370_0_0t9
private theorem n8370_0_0j4 : SpanFeatureComponent (atomOwner ⟨8370,by decide⟩) 133 (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) (⟨2190979,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8370_valid endpointValue8371_valid endpointPass8370_4
private theorem n8370_0_0j10 : SpanFeatureComponent (atomOwner ⟨8370,by decide⟩) 133 (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) (⟨2190979,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8370_valid endpointValue8371_valid endpointPass8370_10
theorem atomReplay8370 : Numerics.SpanFeatureBounds (atomOwner ⟨8370,by decide⟩) (atomSpan ⟨8370,by decide⟩) (atomLeft ⟨8370,by decide⟩) (atomRight ⟨8370,by decide⟩) := by
  have hs : atomSpan ⟨8370,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8370,by decide⟩ = (⟨30287694169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8370,by decide⟩ = (⟨2190979,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8370_0_0j0
  · exact n8370_0_0j1
  · exact n8370_0_0j2
  · exact n8370_0_0j3
  · exact n8370_0_0j4
  · exact n8370_0_0j5
  · exact n8370_0_0j6
  · exact n8370_0_0j7
  · exact n8370_0_0j8
  · exact n8370_0_0j9
  · exact n8370_0_0j10
private theorem n8371_0_0j0 : SpanFeatureComponent (atomOwner ⟨8371,by decide⟩) 133 (⟨2190979,3276800,by decide,by decide⟩ : ℚ) (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8371_0_0v (by simp) n8371_0_0t0
private theorem n8371_0_0j1 : SpanFeatureComponent (atomOwner ⟨8371,by decide⟩) 133 (⟨2190979,3276800,by decide,by decide⟩ : ℚ) (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8371_0_0v (by simp) n8371_0_0t1
private theorem n8371_0_0j2 : SpanFeatureComponent (atomOwner ⟨8371,by decide⟩) 133 (⟨2190979,3276800,by decide,by decide⟩ : ℚ) (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8371_0_0v (by simp) n8371_0_0t2
private theorem n8371_0_0j3 : SpanFeatureComponent (atomOwner ⟨8371,by decide⟩) 133 (⟨2190979,3276800,by decide,by decide⟩ : ℚ) (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8371_0_0v (by simp) n8371_0_0t3
private theorem n8371_0_0j5 : SpanFeatureComponent (atomOwner ⟨8371,by decide⟩) 133 (⟨2190979,3276800,by decide,by decide⟩ : ℚ) (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8371_0_0v (by simp) n8371_0_0t5
private theorem n8371_0_0j6 : SpanFeatureComponent (atomOwner ⟨8371,by decide⟩) 133 (⟨2190979,3276800,by decide,by decide⟩ : ℚ) (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8371_0_0v (fun _ => activeSpan133) n8371_0_0t6
private theorem n8371_0_0j7 : SpanFeatureComponent (atomOwner ⟨8371,by decide⟩) 133 (⟨2190979,3276800,by decide,by decide⟩ : ℚ) (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8371_0_0v (by simp) n8371_0_0t7
private theorem n8371_0_0j8 : SpanFeatureComponent (atomOwner ⟨8371,by decide⟩) 133 (⟨2190979,3276800,by decide,by decide⟩ : ℚ) (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8371_0_0v (by simp) n8371_0_0t8
private theorem n8371_0_0j9 : SpanFeatureComponent (atomOwner ⟨8371,by decide⟩) 133 (⟨2190979,3276800,by decide,by decide⟩ : ℚ) (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8371_0_0v (by simp) n8371_0_0t9
private theorem n8371_0_0j4 : SpanFeatureComponent (atomOwner ⟨8371,by decide⟩) 133 (⟨2190979,3276800,by decide,by decide⟩ : ℚ) (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8371_valid endpointValue8372_valid endpointPass8371_4
private theorem n8371_0_0j10 : SpanFeatureComponent (atomOwner ⟨8371,by decide⟩) 133 (⟨2190979,3276800,by decide,by decide⟩ : ℚ) (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8371_valid endpointValue8372_valid endpointPass8371_10
theorem atomReplay8371 : Numerics.SpanFeatureBounds (atomOwner ⟨8371,by decide⟩) (atomSpan ⟨8371,by decide⟩) (atomLeft ⟨8371,by decide⟩) (atomRight ⟨8371,by decide⟩) := by
  have hs : atomSpan ⟨8371,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8371,by decide⟩ = (⟨2190979,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8371,by decide⟩ = (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8371_0_0j0
  · exact n8371_0_0j1
  · exact n8371_0_0j2
  · exact n8371_0_0j3
  · exact n8371_0_0j4
  · exact n8371_0_0j5
  · exact n8371_0_0j6
  · exact n8371_0_0j7
  · exact n8371_0_0j8
  · exact n8371_0_0j9
  · exact n8371_0_0j10
private theorem n8372_0_0j0 : SpanFeatureComponent (atomOwner ⟨8372,by decide⟩) 133 (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8372_0_0v (by simp) n8372_0_0t0
private theorem n8372_0_0j1 : SpanFeatureComponent (atomOwner ⟨8372,by decide⟩) 133 (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8372_0_0v (by simp) n8372_0_0t1
private theorem n8372_0_0j2 : SpanFeatureComponent (atomOwner ⟨8372,by decide⟩) 133 (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8372_0_0v (by simp) n8372_0_0t2
private theorem n8372_0_0j3 : SpanFeatureComponent (atomOwner ⟨8372,by decide⟩) 133 (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8372_0_0v (by simp) n8372_0_0t3
private theorem n8372_0_0j5 : SpanFeatureComponent (atomOwner ⟨8372,by decide⟩) 133 (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8372_0_0v (by simp) n8372_0_0t5
private theorem n8372_0_0j6 : SpanFeatureComponent (atomOwner ⟨8372,by decide⟩) 133 (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8372_0_0v (fun _ => activeSpan133) n8372_0_0t6
private theorem n8372_0_0j7 : SpanFeatureComponent (atomOwner ⟨8372,by decide⟩) 133 (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8372_0_0v (by simp) n8372_0_0t7
private theorem n8372_0_0j8 : SpanFeatureComponent (atomOwner ⟨8372,by decide⟩) 133 (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8372_0_0v (by simp) n8372_0_0t8
private theorem n8372_0_0j9 : SpanFeatureComponent (atomOwner ⟨8372,by decide⟩) 133 (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8372_0_0v (by simp) n8372_0_0t9
private theorem n8372_0_0j4 : SpanFeatureComponent (atomOwner ⟨8372,by decide⟩) 133 (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8372_valid endpointValue8373_valid endpointPass8372_4
private theorem n8372_0_0j10 : SpanFeatureComponent (atomOwner ⟨8372,by decide⟩) 133 (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8372_valid endpointValue8373_valid endpointPass8372_10
theorem atomReplay8372 : Numerics.SpanFeatureBounds (atomOwner ⟨8372,by decide⟩) (atomSpan ⟨8372,by decide⟩) (atomLeft ⟨8372,by decide⟩) (atomRight ⟨8372,by decide⟩) := by
  have hs : atomSpan ⟨8372,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8372,by decide⟩ = (⟨30288492503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8372,by decide⟩ = (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8372_0_0j0
  · exact n8372_0_0j1
  · exact n8372_0_0j2
  · exact n8372_0_0j3
  · exact n8372_0_0j4
  · exact n8372_0_0j5
  · exact n8372_0_0j6
  · exact n8372_0_0j7
  · exact n8372_0_0j8
  · exact n8372_0_0j9
  · exact n8372_0_0j10
private theorem n8373_0_0j0 : SpanFeatureComponent (atomOwner ⟨8373,by decide⟩) 133 (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8373_0_0v (by simp) n8373_0_0t0
private theorem n8373_0_0j1 : SpanFeatureComponent (atomOwner ⟨8373,by decide⟩) 133 (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8373_0_0v (by simp) n8373_0_0t1
private theorem n8373_0_0j2 : SpanFeatureComponent (atomOwner ⟨8373,by decide⟩) 133 (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8373_0_0v (by simp) n8373_0_0t2
private theorem n8373_0_0j3 : SpanFeatureComponent (atomOwner ⟨8373,by decide⟩) 133 (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8373_0_0v (by simp) n8373_0_0t3
private theorem n8373_0_0j5 : SpanFeatureComponent (atomOwner ⟨8373,by decide⟩) 133 (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8373_0_0v (by simp) n8373_0_0t5
private theorem n8373_0_0j6 : SpanFeatureComponent (atomOwner ⟨8373,by decide⟩) 133 (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8373_0_0v (fun _ => activeSpan133) n8373_0_0t6
private theorem n8373_0_0j7 : SpanFeatureComponent (atomOwner ⟨8373,by decide⟩) 133 (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8373_0_0v (by simp) n8373_0_0t7
private theorem n8373_0_0j8 : SpanFeatureComponent (atomOwner ⟨8373,by decide⟩) 133 (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8373_0_0v (by simp) n8373_0_0t8
private theorem n8373_0_0j9 : SpanFeatureComponent (atomOwner ⟨8373,by decide⟩) 133 (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8373_0_0v (by simp) n8373_0_0t9
private theorem n8373_0_0j4 : SpanFeatureComponent (atomOwner ⟨8373,by decide⟩) 133 (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8373_valid endpointValue8374_valid endpointPass8373_4
private theorem n8373_0_0j10 : SpanFeatureComponent (atomOwner ⟨8373,by decide⟩) 133 (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8373_valid endpointValue8374_valid endpointPass8373_10
theorem atomReplay8373 : Numerics.SpanFeatureBounds (atomOwner ⟨8373,by decide⟩) (atomSpan ⟨8373,by decide⟩) (atomLeft ⟨8373,by decide⟩) (atomRight ⟨8373,by decide⟩) := by
  have hs : atomSpan ⟨8373,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8373,by decide⟩ = (⟨3786111323,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8373,by decide⟩ = (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8373_0_0j0
  · exact n8373_0_0j1
  · exact n8373_0_0j2
  · exact n8373_0_0j3
  · exact n8373_0_0j4
  · exact n8373_0_0j5
  · exact n8373_0_0j6
  · exact n8373_0_0j7
  · exact n8373_0_0j8
  · exact n8373_0_0j9
  · exact n8373_0_0j10
private theorem n8374_0_0j0 : SpanFeatureComponent (atomOwner ⟨8374,by decide⟩) 133 (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) (⟨473276321,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8374_0_0v (by simp) n8374_0_0t0
private theorem n8374_0_0j1 : SpanFeatureComponent (atomOwner ⟨8374,by decide⟩) 133 (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) (⟨473276321,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8374_0_0v (by simp) n8374_0_0t1
private theorem n8374_0_0j2 : SpanFeatureComponent (atomOwner ⟨8374,by decide⟩) 133 (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) (⟨473276321,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8374_0_0v (by simp) n8374_0_0t2
private theorem n8374_0_0j3 : SpanFeatureComponent (atomOwner ⟨8374,by decide⟩) 133 (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) (⟨473276321,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8374_0_0v (by simp) n8374_0_0t3
private theorem n8374_0_0j5 : SpanFeatureComponent (atomOwner ⟨8374,by decide⟩) 133 (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) (⟨473276321,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8374_0_0v (by simp) n8374_0_0t5
private theorem n8374_0_0j6 : SpanFeatureComponent (atomOwner ⟨8374,by decide⟩) 133 (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) (⟨473276321,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8374_0_0v (fun _ => activeSpan133) n8374_0_0t6
private theorem n8374_0_0j7 : SpanFeatureComponent (atomOwner ⟨8374,by decide⟩) 133 (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) (⟨473276321,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8374_0_0v (by simp) n8374_0_0t7
private theorem n8374_0_0j8 : SpanFeatureComponent (atomOwner ⟨8374,by decide⟩) 133 (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) (⟨473276321,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8374_0_0v (by simp) n8374_0_0t8
private theorem n8374_0_0j9 : SpanFeatureComponent (atomOwner ⟨8374,by decide⟩) 133 (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) (⟨473276321,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8374_0_0v (by simp) n8374_0_0t9
private theorem n8374_0_0j4 : SpanFeatureComponent (atomOwner ⟨8374,by decide⟩) 133 (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) (⟨473276321,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8374_valid endpointValue8375_valid endpointPass8374_4
private theorem n8374_0_0j10 : SpanFeatureComponent (atomOwner ⟨8374,by decide⟩) 133 (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) (⟨473276321,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8374_valid endpointValue8375_valid endpointPass8374_10
theorem atomReplay8374 : Numerics.SpanFeatureBounds (atomOwner ⟨8374,by decide⟩) (atomSpan ⟨8374,by decide⟩) (atomLeft ⟨8374,by decide⟩) (atomRight ⟨8374,by decide⟩) := by
  have hs : atomSpan ⟨8374,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8374,by decide⟩ = (⟨1121825479,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8374,by decide⟩ = (⟨473276321,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8374_0_0j0
  · exact n8374_0_0j1
  · exact n8374_0_0j2
  · exact n8374_0_0j3
  · exact n8374_0_0j4
  · exact n8374_0_0j5
  · exact n8374_0_0j6
  · exact n8374_0_0j7
  · exact n8374_0_0j8
  · exact n8374_0_0j9
  · exact n8374_0_0j10
private theorem n8375_0_0j0 : SpanFeatureComponent (atomOwner ⟨8375,by decide⟩) 133 (⟨473276321,707788800,by decide,by decide⟩ : ℚ) (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8375_0_0v (by simp) n8375_0_0t0
private theorem n8375_0_0j1 : SpanFeatureComponent (atomOwner ⟨8375,by decide⟩) 133 (⟨473276321,707788800,by decide,by decide⟩ : ℚ) (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8375_0_0v (by simp) n8375_0_0t1
private theorem n8375_0_0j2 : SpanFeatureComponent (atomOwner ⟨8375,by decide⟩) 133 (⟨473276321,707788800,by decide,by decide⟩ : ℚ) (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8375_0_0v (by simp) n8375_0_0t2
private theorem n8375_0_0j3 : SpanFeatureComponent (atomOwner ⟨8375,by decide⟩) 133 (⟨473276321,707788800,by decide,by decide⟩ : ℚ) (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8375_0_0v (by simp) n8375_0_0t3
private theorem n8375_0_0j5 : SpanFeatureComponent (atomOwner ⟨8375,by decide⟩) 133 (⟨473276321,707788800,by decide,by decide⟩ : ℚ) (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8375_0_0v (by simp) n8375_0_0t5
private theorem n8375_0_0j6 : SpanFeatureComponent (atomOwner ⟨8375,by decide⟩) 133 (⟨473276321,707788800,by decide,by decide⟩ : ℚ) (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8375_0_0v (fun _ => activeSpan133) n8375_0_0t6
private theorem n8375_0_0j7 : SpanFeatureComponent (atomOwner ⟨8375,by decide⟩) 133 (⟨473276321,707788800,by decide,by decide⟩ : ℚ) (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8375_0_0v (by simp) n8375_0_0t7
private theorem n8375_0_0j8 : SpanFeatureComponent (atomOwner ⟨8375,by decide⟩) 133 (⟨473276321,707788800,by decide,by decide⟩ : ℚ) (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8375_0_0v (by simp) n8375_0_0t8
private theorem n8375_0_0j9 : SpanFeatureComponent (atomOwner ⟨8375,by decide⟩) 133 (⟨473276321,707788800,by decide,by decide⟩ : ℚ) (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8375_0_0v (by simp) n8375_0_0t9
private theorem n8375_0_0j4 : SpanFeatureComponent (atomOwner ⟨8375,by decide⟩) 133 (⟨473276321,707788800,by decide,by decide⟩ : ℚ) (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8375_valid endpointValue8376_valid endpointPass8375_4
private theorem n8375_0_0j10 : SpanFeatureComponent (atomOwner ⟨8375,by decide⟩) 133 (⟨473276321,707788800,by decide,by decide⟩ : ℚ) (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8375_valid endpointValue8376_valid endpointPass8375_10
theorem atomReplay8375 : Numerics.SpanFeatureBounds (atomOwner ⟨8375,by decide⟩) (atomSpan ⟨8375,by decide⟩) (atomLeft ⟨8375,by decide⟩) (atomRight ⟨8375,by decide⟩) := by
  have hs : atomSpan ⟨8375,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8375,by decide⟩ = (⟨473276321,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8375,by decide⟩ = (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8375_0_0j0
  · exact n8375_0_0j1
  · exact n8375_0_0j2
  · exact n8375_0_0j3
  · exact n8375_0_0j4
  · exact n8375_0_0j5
  · exact n8375_0_0j6
  · exact n8375_0_0j7
  · exact n8375_0_0j8
  · exact n8375_0_0j9
  · exact n8375_0_0j10
private theorem n8376_0_0j0 : SpanFeatureComponent (atomOwner ⟨8376,by decide⟩) 133 (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) (⟨140233683,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8376_0_0v (by simp) n8376_0_0t0
private theorem n8376_0_0j1 : SpanFeatureComponent (atomOwner ⟨8376,by decide⟩) 133 (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) (⟨140233683,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8376_0_0v (by simp) n8376_0_0t1
private theorem n8376_0_0j2 : SpanFeatureComponent (atomOwner ⟨8376,by decide⟩) 133 (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) (⟨140233683,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8376_0_0v (by simp) n8376_0_0t2
private theorem n8376_0_0j3 : SpanFeatureComponent (atomOwner ⟨8376,by decide⟩) 133 (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) (⟨140233683,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8376_0_0v (by simp) n8376_0_0t3
private theorem n8376_0_0j5 : SpanFeatureComponent (atomOwner ⟨8376,by decide⟩) 133 (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) (⟨140233683,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8376_0_0v (by simp) n8376_0_0t5
private theorem n8376_0_0j6 : SpanFeatureComponent (atomOwner ⟨8376,by decide⟩) 133 (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) (⟨140233683,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8376_0_0v (fun _ => activeSpan133) n8376_0_0t6
private theorem n8376_0_0j7 : SpanFeatureComponent (atomOwner ⟨8376,by decide⟩) 133 (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) (⟨140233683,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8376_0_0v (by simp) n8376_0_0t7
private theorem n8376_0_0j8 : SpanFeatureComponent (atomOwner ⟨8376,by decide⟩) 133 (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) (⟨140233683,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8376_0_0v (by simp) n8376_0_0t8
private theorem n8376_0_0j9 : SpanFeatureComponent (atomOwner ⟨8376,by decide⟩) 133 (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) (⟨140233683,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8376_0_0v (by simp) n8376_0_0t9
private theorem n8376_0_0j4 : SpanFeatureComponent (atomOwner ⟨8376,by decide⟩) 133 (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) (⟨140233683,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8376_valid endpointValue8377_valid endpointPass8376_4
private theorem n8376_0_0j10 : SpanFeatureComponent (atomOwner ⟨8376,by decide⟩) 133 (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) (⟨140233683,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8376_valid endpointValue8377_valid endpointPass8376_10
theorem atomReplay8376 : Numerics.SpanFeatureBounds (atomOwner ⟨8376,by decide⟩) (atomSpan ⟨8376,by decide⟩) (atomLeft ⟨8376,by decide⟩) (atomRight ⟨8376,by decide⟩) := by
  have hs : atomSpan ⟨8376,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8376,by decide⟩ = (⟨30290080411,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8376,by decide⟩ = (⟨140233683,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8376_0_0j0
  · exact n8376_0_0j1
  · exact n8376_0_0j2
  · exact n8376_0_0j3
  · exact n8376_0_0j4
  · exact n8376_0_0j5
  · exact n8376_0_0j6
  · exact n8376_0_0j7
  · exact n8376_0_0j8
  · exact n8376_0_0j9
  · exact n8376_0_0j10
private theorem n8377_0_0j0 : SpanFeatureComponent (atomOwner ⟨8377,by decide⟩) 133 (⟨140233683,209715200,by decide,by decide⟩ : ℚ) (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8377_0_0v (by simp) n8377_0_0t0
private theorem n8377_0_0j1 : SpanFeatureComponent (atomOwner ⟨8377,by decide⟩) 133 (⟨140233683,209715200,by decide,by decide⟩ : ℚ) (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8377_0_0v (by simp) n8377_0_0t1
private theorem n8377_0_0j2 : SpanFeatureComponent (atomOwner ⟨8377,by decide⟩) 133 (⟨140233683,209715200,by decide,by decide⟩ : ℚ) (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8377_0_0v (by simp) n8377_0_0t2
private theorem n8377_0_0j3 : SpanFeatureComponent (atomOwner ⟨8377,by decide⟩) 133 (⟨140233683,209715200,by decide,by decide⟩ : ℚ) (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8377_0_0v (by simp) n8377_0_0t3
private theorem n8377_0_0j5 : SpanFeatureComponent (atomOwner ⟨8377,by decide⟩) 133 (⟨140233683,209715200,by decide,by decide⟩ : ℚ) (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8377_0_0v (by simp) n8377_0_0t5
private theorem n8377_0_0j6 : SpanFeatureComponent (atomOwner ⟨8377,by decide⟩) 133 (⟨140233683,209715200,by decide,by decide⟩ : ℚ) (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8377_0_0v (fun _ => activeSpan133) n8377_0_0t6
private theorem n8377_0_0j7 : SpanFeatureComponent (atomOwner ⟨8377,by decide⟩) 133 (⟨140233683,209715200,by decide,by decide⟩ : ℚ) (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8377_0_0v (by simp) n8377_0_0t7
private theorem n8377_0_0j8 : SpanFeatureComponent (atomOwner ⟨8377,by decide⟩) 133 (⟨140233683,209715200,by decide,by decide⟩ : ℚ) (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8377_0_0v (by simp) n8377_0_0t8
private theorem n8377_0_0j9 : SpanFeatureComponent (atomOwner ⟨8377,by decide⟩) 133 (⟨140233683,209715200,by decide,by decide⟩ : ℚ) (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8377_0_0v (by simp) n8377_0_0t9
private theorem n8377_0_0j4 : SpanFeatureComponent (atomOwner ⟨8377,by decide⟩) 133 (⟨140233683,209715200,by decide,by decide⟩ : ℚ) (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8377_valid endpointValue8378_valid endpointPass8377_4
private theorem n8377_0_0j10 : SpanFeatureComponent (atomOwner ⟨8377,by decide⟩) 133 (⟨140233683,209715200,by decide,by decide⟩ : ℚ) (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8377_valid endpointValue8378_valid endpointPass8377_10
theorem atomReplay8377 : Numerics.SpanFeatureBounds (atomOwner ⟨8377,by decide⟩) (atomSpan ⟨8377,by decide⟩) (atomLeft ⟨8377,by decide⟩) (atomRight ⟨8377,by decide⟩) := by
  have hs : atomSpan ⟨8377,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8377,by decide⟩ = (⟨140233683,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8377,by decide⟩ = (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8377_0_0j0
  · exact n8377_0_0j1
  · exact n8377_0_0j2
  · exact n8377_0_0j3
  · exact n8377_0_0j4
  · exact n8377_0_0j5
  · exact n8377_0_0j6
  · exact n8377_0_0j7
  · exact n8377_0_0j8
  · exact n8377_0_0j9
  · exact n8377_0_0j10
private theorem n8378_0_0j0 : SpanFeatureComponent (atomOwner ⟨8378,by decide⟩) 133 (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) (⟨3611,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8378_0_0v (by simp) n8378_0_0t0
private theorem n8378_0_0j1 : SpanFeatureComponent (atomOwner ⟨8378,by decide⟩) 133 (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) (⟨3611,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8378_0_0v (by simp) n8378_0_0t1
private theorem n8378_0_0j2 : SpanFeatureComponent (atomOwner ⟨8378,by decide⟩) 133 (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) (⟨3611,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8378_0_0v (by simp) n8378_0_0t2
private theorem n8378_0_0j3 : SpanFeatureComponent (atomOwner ⟨8378,by decide⟩) 133 (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) (⟨3611,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8378_0_0v (by simp) n8378_0_0t3
private theorem n8378_0_0j5 : SpanFeatureComponent (atomOwner ⟨8378,by decide⟩) 133 (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) (⟨3611,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8378_0_0v (by simp) n8378_0_0t5
private theorem n8378_0_0j6 : SpanFeatureComponent (atomOwner ⟨8378,by decide⟩) 133 (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) (⟨3611,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8378_0_0v (fun _ => activeSpan133) n8378_0_0t6
private theorem n8378_0_0j7 : SpanFeatureComponent (atomOwner ⟨8378,by decide⟩) 133 (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) (⟨3611,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8378_0_0v (by simp) n8378_0_0t7
private theorem n8378_0_0j8 : SpanFeatureComponent (atomOwner ⟨8378,by decide⟩) 133 (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) (⟨3611,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8378_0_0v (by simp) n8378_0_0t8
private theorem n8378_0_0j9 : SpanFeatureComponent (atomOwner ⟨8378,by decide⟩) 133 (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) (⟨3611,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8378_0_0v (by simp) n8378_0_0t9
private theorem n8378_0_0j4 : SpanFeatureComponent (atomOwner ⟨8378,by decide⟩) 133 (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) (⟨3611,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8378_valid endpointValue8379_valid endpointPass8378_4
private theorem n8378_0_0j10 : SpanFeatureComponent (atomOwner ⟨8378,by decide⟩) 133 (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) (⟨3611,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8378_valid endpointValue8379_valid endpointPass8378_10
theorem atomReplay8378 : Numerics.SpanFeatureBounds (atomOwner ⟨8378,by decide⟩) (atomSpan ⟨8378,by decide⟩) (atomLeft ⟨8378,by decide⟩) (atomRight ⟨8378,by decide⟩) := by
  have hs : atomSpan ⟨8378,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8378,by decide⟩ = (⟨30290869889,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8378,by decide⟩ = (⟨3611,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8378_0_0j0
  · exact n8378_0_0j1
  · exact n8378_0_0j2
  · exact n8378_0_0j3
  · exact n8378_0_0j4
  · exact n8378_0_0j5
  · exact n8378_0_0j6
  · exact n8378_0_0j7
  · exact n8378_0_0j8
  · exact n8378_0_0j9
  · exact n8378_0_0j10
private theorem n8379_0_0j0 : SpanFeatureComponent (atomOwner ⟨8379,by decide⟩) 133 (⟨3611,5400,by decide,by decide⟩ : ℚ) (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8379_0_0v (by simp) n8379_0_0t0
private theorem n8379_0_0j1 : SpanFeatureComponent (atomOwner ⟨8379,by decide⟩) 133 (⟨3611,5400,by decide,by decide⟩ : ℚ) (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8379_0_0v (by simp) n8379_0_0t1
private theorem n8379_0_0j2 : SpanFeatureComponent (atomOwner ⟨8379,by decide⟩) 133 (⟨3611,5400,by decide,by decide⟩ : ℚ) (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8379_0_0v (by simp) n8379_0_0t2
private theorem n8379_0_0j3 : SpanFeatureComponent (atomOwner ⟨8379,by decide⟩) 133 (⟨3611,5400,by decide,by decide⟩ : ℚ) (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8379_0_0v (by simp) n8379_0_0t3
private theorem n8379_0_0j5 : SpanFeatureComponent (atomOwner ⟨8379,by decide⟩) 133 (⟨3611,5400,by decide,by decide⟩ : ℚ) (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8379_0_0v (by simp) n8379_0_0t5
private theorem n8379_0_0j6 : SpanFeatureComponent (atomOwner ⟨8379,by decide⟩) 133 (⟨3611,5400,by decide,by decide⟩ : ℚ) (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8379_0_0v (fun _ => activeSpan133) n8379_0_0t6
private theorem n8379_0_0j7 : SpanFeatureComponent (atomOwner ⟨8379,by decide⟩) 133 (⟨3611,5400,by decide,by decide⟩ : ℚ) (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8379_0_0v (by simp) n8379_0_0t7
private theorem n8379_0_0j8 : SpanFeatureComponent (atomOwner ⟨8379,by decide⟩) 133 (⟨3611,5400,by decide,by decide⟩ : ℚ) (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8379_0_0v (by simp) n8379_0_0t8
private theorem n8379_0_0j9 : SpanFeatureComponent (atomOwner ⟨8379,by decide⟩) 133 (⟨3611,5400,by decide,by decide⟩ : ℚ) (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8379_0_0v (by simp) n8379_0_0t9
private theorem n8379_0_0j4 : SpanFeatureComponent (atomOwner ⟨8379,by decide⟩) 133 (⟨3611,5400,by decide,by decide⟩ : ℚ) (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8379_valid endpointValue8380_valid endpointPass8379_4
private theorem n8379_0_0j10 : SpanFeatureComponent (atomOwner ⟨8379,by decide⟩) 133 (⟨3611,5400,by decide,by decide⟩ : ℚ) (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8379_valid endpointValue8380_valid endpointPass8379_10
theorem atomReplay8379 : Numerics.SpanFeatureBounds (atomOwner ⟨8379,by decide⟩) (atomSpan ⟨8379,by decide⟩) (atomLeft ⟨8379,by decide⟩) (atomRight ⟨8379,by decide⟩) := by
  have hs : atomSpan ⟨8379,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8379,by decide⟩ = (⟨3611,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8379,by decide⟩ = (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8379_0_0j0
  · exact n8379_0_0j1
  · exact n8379_0_0j2
  · exact n8379_0_0j3
  · exact n8379_0_0j4
  · exact n8379_0_0j5
  · exact n8379_0_0j6
  · exact n8379_0_0j7
  · exact n8379_0_0j8
  · exact n8379_0_0j9
  · exact n8379_0_0j10
private theorem n8380_0_0j0 : SpanFeatureComponent (atomOwner ⟨8380,by decide⟩) 133 (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8380_0_0v (by simp) n8380_0_0t0
private theorem n8380_0_0j1 : SpanFeatureComponent (atomOwner ⟨8380,by decide⟩) 133 (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8380_0_0v (by simp) n8380_0_0t1
private theorem n8380_0_0j2 : SpanFeatureComponent (atomOwner ⟨8380,by decide⟩) 133 (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8380_0_0v (by simp) n8380_0_0t2
private theorem n8380_0_0j3 : SpanFeatureComponent (atomOwner ⟨8380,by decide⟩) 133 (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8380_0_0v (by simp) n8380_0_0t3
private theorem n8380_0_0j5 : SpanFeatureComponent (atomOwner ⟨8380,by decide⟩) 133 (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8380_0_0v (by simp) n8380_0_0t5
private theorem n8380_0_0j6 : SpanFeatureComponent (atomOwner ⟨8380,by decide⟩) 133 (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8380_0_0v (fun _ => activeSpan133) n8380_0_0t6
private theorem n8380_0_0j7 : SpanFeatureComponent (atomOwner ⟨8380,by decide⟩) 133 (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8380_0_0v (by simp) n8380_0_0t7
private theorem n8380_0_0j8 : SpanFeatureComponent (atomOwner ⟨8380,by decide⟩) 133 (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8380_0_0v (by simp) n8380_0_0t8
private theorem n8380_0_0j9 : SpanFeatureComponent (atomOwner ⟨8380,by decide⟩) 133 (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8380_0_0v (by simp) n8380_0_0t9
private theorem n8380_0_0j4 : SpanFeatureComponent (atomOwner ⟨8380,by decide⟩) 133 (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8380_valid endpointValue8381_valid endpointPass8380_4
private theorem n8380_0_0j10 : SpanFeatureComponent (atomOwner ⟨8380,by decide⟩) 133 (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8380_valid endpointValue8381_valid endpointPass8380_10
theorem atomReplay8380 : Numerics.SpanFeatureBounds (atomOwner ⟨8380,by decide⟩) (atomSpan ⟨8380,by decide⟩) (atomLeft ⟨8380,by decide⟩) (atomRight ⟨8380,by decide⟩) := by
  have hs : atomSpan ⟨8380,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8380,by decide⟩ = (⟨1121913197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8380,by decide⟩ = (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8380_0_0j0
  · exact n8380_0_0j1
  · exact n8380_0_0j2
  · exact n8380_0_0j3
  · exact n8380_0_0j4
  · exact n8380_0_0j5
  · exact n8380_0_0j6
  · exact n8380_0_0j7
  · exact n8380_0_0j8
  · exact n8380_0_0j9
  · exact n8380_0_0j10
private theorem n8381_0_0j0 : SpanFeatureComponent (atomOwner ⟨8381,by decide⟩) 133 (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8381_0_0v (by simp) n8381_0_0t0
private theorem n8381_0_0j1 : SpanFeatureComponent (atomOwner ⟨8381,by decide⟩) 133 (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8381_0_0v (by simp) n8381_0_0t1
private theorem n8381_0_0j2 : SpanFeatureComponent (atomOwner ⟨8381,by decide⟩) 133 (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8381_0_0v (by simp) n8381_0_0t2
private theorem n8381_0_0j3 : SpanFeatureComponent (atomOwner ⟨8381,by decide⟩) 133 (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8381_0_0v (by simp) n8381_0_0t3
private theorem n8381_0_0j5 : SpanFeatureComponent (atomOwner ⟨8381,by decide⟩) 133 (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8381_0_0v (by simp) n8381_0_0t5
private theorem n8381_0_0j6 : SpanFeatureComponent (atomOwner ⟨8381,by decide⟩) 133 (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8381_0_0v (fun _ => activeSpan133) n8381_0_0t6
private theorem n8381_0_0j7 : SpanFeatureComponent (atomOwner ⟨8381,by decide⟩) 133 (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8381_0_0v (by simp) n8381_0_0t7
private theorem n8381_0_0j8 : SpanFeatureComponent (atomOwner ⟨8381,by decide⟩) 133 (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8381_0_0v (by simp) n8381_0_0t8
private theorem n8381_0_0j9 : SpanFeatureComponent (atomOwner ⟨8381,by decide⟩) 133 (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8381_0_0v (by simp) n8381_0_0t9
private theorem n8381_0_0j4 : SpanFeatureComponent (atomOwner ⟨8381,by decide⟩) 133 (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8381_valid endpointValue8382_valid endpointPass8381_4
private theorem n8381_0_0j10 : SpanFeatureComponent (atomOwner ⟨8381,by decide⟩) 133 (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8381_valid endpointValue8382_valid endpointPass8381_10
theorem atomReplay8381 : Numerics.SpanFeatureBounds (atomOwner ⟨8381,by decide⟩) (atomSpan ⟨8381,by decide⟩) (atomLeft ⟨8381,by decide⟩) (atomRight ⟨8381,by decide⟩) := by
  have hs : atomSpan ⟨8381,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8381,by decide⟩ = (⟨3786506047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8381,by decide⟩ = (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8381_0_0j0
  · exact n8381_0_0j1
  · exact n8381_0_0j2
  · exact n8381_0_0j3
  · exact n8381_0_0j4
  · exact n8381_0_0j5
  · exact n8381_0_0j6
  · exact n8381_0_0j7
  · exact n8381_0_0j8
  · exact n8381_0_0j9
  · exact n8381_0_0j10
private theorem n8382_0_0j0 : SpanFeatureComponent (atomOwner ⟨8382,by decide⟩) 133 (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) (⟨17530573,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8382_0_0v (by simp) n8382_0_0t0
private theorem n8382_0_0j1 : SpanFeatureComponent (atomOwner ⟨8382,by decide⟩) 133 (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) (⟨17530573,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8382_0_0v (by simp) n8382_0_0t1
private theorem n8382_0_0j2 : SpanFeatureComponent (atomOwner ⟨8382,by decide⟩) 133 (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) (⟨17530573,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8382_0_0v (by simp) n8382_0_0t2
private theorem n8382_0_0j3 : SpanFeatureComponent (atomOwner ⟨8382,by decide⟩) 133 (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) (⟨17530573,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8382_0_0v (by simp) n8382_0_0t3
private theorem n8382_0_0j5 : SpanFeatureComponent (atomOwner ⟨8382,by decide⟩) 133 (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) (⟨17530573,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8382_0_0v (by simp) n8382_0_0t5
private theorem n8382_0_0j6 : SpanFeatureComponent (atomOwner ⟨8382,by decide⟩) 133 (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) (⟨17530573,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8382_0_0v (fun _ => activeSpan133) n8382_0_0t6
private theorem n8382_0_0j7 : SpanFeatureComponent (atomOwner ⟨8382,by decide⟩) 133 (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) (⟨17530573,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8382_0_0v (by simp) n8382_0_0t7
private theorem n8382_0_0j8 : SpanFeatureComponent (atomOwner ⟨8382,by decide⟩) 133 (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) (⟨17530573,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8382_0_0v (by simp) n8382_0_0t8
private theorem n8382_0_0j9 : SpanFeatureComponent (atomOwner ⟨8382,by decide⟩) 133 (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) (⟨17530573,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8382_0_0v (by simp) n8382_0_0t9
private theorem n8382_0_0j4 : SpanFeatureComponent (atomOwner ⟨8382,by decide⟩) 133 (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) (⟨17530573,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8382_valid endpointValue8383_valid endpointPass8382_4
private theorem n8382_0_0j10 : SpanFeatureComponent (atomOwner ⟨8382,by decide⟩) 133 (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) (⟨17530573,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8382_valid endpointValue8383_valid endpointPass8382_10
theorem atomReplay8382 : Numerics.SpanFeatureBounds (atomOwner ⟨8382,by decide⟩) (atomSpan ⟨8382,by decide⟩) (atomLeft ⟨8382,by decide⟩) (atomRight ⟨8382,by decide⟩) := by
  have hs : atomSpan ⟨8382,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8382,by decide⟩ = (⟨30292439653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8382,by decide⟩ = (⟨17530573,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8382_0_0j0
  · exact n8382_0_0j1
  · exact n8382_0_0j2
  · exact n8382_0_0j3
  · exact n8382_0_0j4
  · exact n8382_0_0j5
  · exact n8382_0_0j6
  · exact n8382_0_0j7
  · exact n8382_0_0j8
  · exact n8382_0_0j9
  · exact n8382_0_0j10
private theorem n8383_0_0j0 : SpanFeatureComponent (atomOwner ⟨8383,by decide⟩) 133 (⟨17530573,26214400,by decide,by decide⟩ : ℚ) (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8383_0_0v (by simp) n8383_0_0t0
private theorem n8383_0_0j1 : SpanFeatureComponent (atomOwner ⟨8383,by decide⟩) 133 (⟨17530573,26214400,by decide,by decide⟩ : ℚ) (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8383_0_0v (by simp) n8383_0_0t1
private theorem n8383_0_0j2 : SpanFeatureComponent (atomOwner ⟨8383,by decide⟩) 133 (⟨17530573,26214400,by decide,by decide⟩ : ℚ) (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8383_0_0v (by simp) n8383_0_0t2
private theorem n8383_0_0j3 : SpanFeatureComponent (atomOwner ⟨8383,by decide⟩) 133 (⟨17530573,26214400,by decide,by decide⟩ : ℚ) (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8383_0_0v (by simp) n8383_0_0t3
private theorem n8383_0_0j5 : SpanFeatureComponent (atomOwner ⟨8383,by decide⟩) 133 (⟨17530573,26214400,by decide,by decide⟩ : ℚ) (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8383_0_0v (by simp) n8383_0_0t5
private theorem n8383_0_0j6 : SpanFeatureComponent (atomOwner ⟨8383,by decide⟩) 133 (⟨17530573,26214400,by decide,by decide⟩ : ℚ) (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8383_0_0v (fun _ => activeSpan133) n8383_0_0t6
private theorem n8383_0_0j7 : SpanFeatureComponent (atomOwner ⟨8383,by decide⟩) 133 (⟨17530573,26214400,by decide,by decide⟩ : ℚ) (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8383_0_0v (by simp) n8383_0_0t7
private theorem n8383_0_0j8 : SpanFeatureComponent (atomOwner ⟨8383,by decide⟩) 133 (⟨17530573,26214400,by decide,by decide⟩ : ℚ) (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8383_0_0v (by simp) n8383_0_0t8
private theorem n8383_0_0j9 : SpanFeatureComponent (atomOwner ⟨8383,by decide⟩) 133 (⟨17530573,26214400,by decide,by decide⟩ : ℚ) (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8383_0_0v (by simp) n8383_0_0t9
private theorem n8383_0_0j4 : SpanFeatureComponent (atomOwner ⟨8383,by decide⟩) 133 (⟨17530573,26214400,by decide,by decide⟩ : ℚ) (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8383_valid endpointValue8384_valid endpointPass8383_4
private theorem n8383_0_0j10 : SpanFeatureComponent (atomOwner ⟨8383,by decide⟩) 133 (⟨17530573,26214400,by decide,by decide⟩ : ℚ) (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8383_valid endpointValue8384_valid endpointPass8383_10
theorem atomReplay8383 : Numerics.SpanFeatureBounds (atomOwner ⟨8383,by decide⟩) (atomSpan ⟨8383,by decide⟩) (atomLeft ⟨8383,by decide⟩) (atomRight ⟨8383,by decide⟩) := by
  have hs : atomSpan ⟨8383,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8383,by decide⟩ = (⟨17530573,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8383,by decide⟩ = (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8383_0_0j0
  · exact n8383_0_0j1
  · exact n8383_0_0j2
  · exact n8383_0_0j3
  · exact n8383_0_0j4
  · exact n8383_0_0j5
  · exact n8383_0_0j6
  · exact n8383_0_0j7
  · exact n8383_0_0j8
  · exact n8383_0_0j9
  · exact n8383_0_0j10

theorem replayPart261 : CoversIndices AtomReplayed 8352 8384 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8352 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8352
  · intro h
    exact atomReplay8353
  · intro h
    exact atomReplay8354
  · intro h
    exact atomReplay8355
  · intro h
    exact atomReplay8356
  · intro h
    exact atomReplay8357
  · intro h
    exact atomReplay8358
  · intro h
    exact atomReplay8359
  · intro h
    exact atomReplay8360
  · intro h
    exact atomReplay8361
  · intro h
    exact atomReplay8362
  · intro h
    exact atomReplay8363
  · intro h
    exact atomReplay8364
  · intro h
    exact atomReplay8365
  · intro h
    exact atomReplay8366
  · intro h
    exact atomReplay8367
  · intro h
    exact atomReplay8368
  · intro h
    exact atomReplay8369
  · intro h
    exact atomReplay8370
  · intro h
    exact atomReplay8371
  · intro h
    exact atomReplay8372
  · intro h
    exact atomReplay8373
  · intro h
    exact atomReplay8374
  · intro h
    exact atomReplay8375
  · intro h
    exact atomReplay8376
  · intro h
    exact atomReplay8377
  · intro h
    exact atomReplay8378
  · intro h
    exact atomReplay8379
  · intro h
    exact atomReplay8380
  · intro h
    exact atomReplay8381
  · intro h
    exact atomReplay8382
  · intro h
    exact atomReplay8383
end Frankl.CertificateFeature
