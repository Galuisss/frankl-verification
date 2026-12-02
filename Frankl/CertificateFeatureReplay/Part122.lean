import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part122
import Frankl.CertificateFeatureReplay.Part120
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3904_0_0j0 : SpanFeatureComponent (atomOwner ⟨3904,by decide⟩) 126 (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) (⟨55966463,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3904_0_0v (by simp) n3904_0_0t0
private theorem n3904_0_0j1 : SpanFeatureComponent (atomOwner ⟨3904,by decide⟩) 126 (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) (⟨55966463,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3904_0_0v (by simp) n3904_0_0t1
private theorem n3904_0_0j2 : SpanFeatureComponent (atomOwner ⟨3904,by decide⟩) 126 (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) (⟨55966463,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3904_0_0v (by simp) n3904_0_0t2
private theorem n3904_0_0j3 : SpanFeatureComponent (atomOwner ⟨3904,by decide⟩) 126 (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) (⟨55966463,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3904_0_0v (by simp) n3904_0_0t3
private theorem n3904_0_0j5 : SpanFeatureComponent (atomOwner ⟨3904,by decide⟩) 126 (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) (⟨55966463,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3904_0_0v (by simp) n3904_0_0t5
private theorem n3904_0_0j6 : SpanFeatureComponent (atomOwner ⟨3904,by decide⟩) 126 (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) (⟨55966463,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3904_0_0v (fun _ => activeSpan126) n3904_0_0t6
private theorem n3904_0_0j7 : SpanFeatureComponent (atomOwner ⟨3904,by decide⟩) 126 (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) (⟨55966463,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3904_0_0v (by simp) n3904_0_0t7
private theorem n3904_0_0j8 : SpanFeatureComponent (atomOwner ⟨3904,by decide⟩) 126 (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) (⟨55966463,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3904_0_0v (by simp) n3904_0_0t8
private theorem n3904_0_0j9 : SpanFeatureComponent (atomOwner ⟨3904,by decide⟩) 126 (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) (⟨55966463,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3904_0_0v (by simp) n3904_0_0t9
private theorem n3904_0_0j4 : SpanFeatureComponent (atomOwner ⟨3904,by decide⟩) 126 (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) (⟨55966463,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3904_valid endpointValue3905_valid endpointPass3904_4
private theorem n3904_0_0j10 : SpanFeatureComponent (atomOwner ⟨3904,by decide⟩) 126 (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) (⟨55966463,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3904_valid endpointValue3905_valid endpointPass3904_10
theorem atomReplay3904 : Numerics.SpanFeatureBounds (atomOwner ⟨3904,by decide⟩) (atomSpan ⟨3904,by decide⟩) (atomLeft ⟨3904,by decide⟩) (atomRight ⟨3904,by decide⟩) := by
  have hs : atomSpan ⟨3904,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3904,by decide⟩ = (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3904,by decide⟩ = (⟨55966463,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3904_0_0j0
  · exact n3904_0_0j1
  · exact n3904_0_0j2
  · exact n3904_0_0j3
  · exact n3904_0_0j4
  · exact n3904_0_0j5
  · exact n3904_0_0j6
  · exact n3904_0_0j7
  · exact n3904_0_0j8
  · exact n3904_0_0j9
  · exact n3904_0_0j10
private theorem n3905_0_0j0 : SpanFeatureComponent (atomOwner ⟨3905,by decide⟩) 126 (⟨55966463,88473600,by decide,by decide⟩ : ℚ) (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3905_0_0v (by simp) n3905_0_0t0
private theorem n3905_0_0j1 : SpanFeatureComponent (atomOwner ⟨3905,by decide⟩) 126 (⟨55966463,88473600,by decide,by decide⟩ : ℚ) (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3905_0_0v (by simp) n3905_0_0t1
private theorem n3905_0_0j2 : SpanFeatureComponent (atomOwner ⟨3905,by decide⟩) 126 (⟨55966463,88473600,by decide,by decide⟩ : ℚ) (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3905_0_0v (by simp) n3905_0_0t2
private theorem n3905_0_0j3 : SpanFeatureComponent (atomOwner ⟨3905,by decide⟩) 126 (⟨55966463,88473600,by decide,by decide⟩ : ℚ) (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3905_0_0v (by simp) n3905_0_0t3
private theorem n3905_0_0j5 : SpanFeatureComponent (atomOwner ⟨3905,by decide⟩) 126 (⟨55966463,88473600,by decide,by decide⟩ : ℚ) (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3905_0_0v (by simp) n3905_0_0t5
private theorem n3905_0_0j6 : SpanFeatureComponent (atomOwner ⟨3905,by decide⟩) 126 (⟨55966463,88473600,by decide,by decide⟩ : ℚ) (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3905_0_0v (fun _ => activeSpan126) n3905_0_0t6
private theorem n3905_0_0j7 : SpanFeatureComponent (atomOwner ⟨3905,by decide⟩) 126 (⟨55966463,88473600,by decide,by decide⟩ : ℚ) (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3905_0_0v (by simp) n3905_0_0t7
private theorem n3905_0_0j8 : SpanFeatureComponent (atomOwner ⟨3905,by decide⟩) 126 (⟨55966463,88473600,by decide,by decide⟩ : ℚ) (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3905_0_0v (by simp) n3905_0_0t8
private theorem n3905_0_0j9 : SpanFeatureComponent (atomOwner ⟨3905,by decide⟩) 126 (⟨55966463,88473600,by decide,by decide⟩ : ℚ) (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3905_0_0v (by simp) n3905_0_0t9
private theorem n3905_0_0j4 : SpanFeatureComponent (atomOwner ⟨3905,by decide⟩) 126 (⟨55966463,88473600,by decide,by decide⟩ : ℚ) (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3905_valid endpointValue3906_valid endpointPass3905_4
private theorem n3905_0_0j10 : SpanFeatureComponent (atomOwner ⟨3905,by decide⟩) 126 (⟨55966463,88473600,by decide,by decide⟩ : ℚ) (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3905_valid endpointValue3906_valid endpointPass3905_10
theorem atomReplay3905 : Numerics.SpanFeatureBounds (atomOwner ⟨3905,by decide⟩) (atomSpan ⟨3905,by decide⟩) (atomLeft ⟨3905,by decide⟩) (atomRight ⟨3905,by decide⟩) := by
  have hs : atomSpan ⟨3905,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3905,by decide⟩ = (⟨55966463,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3905,by decide⟩ = (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3905_0_0j0
  · exact n3905_0_0j1
  · exact n3905_0_0j2
  · exact n3905_0_0j3
  · exact n3905_0_0j4
  · exact n3905_0_0j5
  · exact n3905_0_0j6
  · exact n3905_0_0j7
  · exact n3905_0_0j8
  · exact n3905_0_0j9
  · exact n3905_0_0j10
private theorem n3906_0_0j0 : SpanFeatureComponent (atomOwner ⟨3906,by decide⟩) 126 (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3906_0_0v (by simp) n3906_0_0t0
private theorem n3906_0_0j1 : SpanFeatureComponent (atomOwner ⟨3906,by decide⟩) 126 (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3906_0_0v (by simp) n3906_0_0t1
private theorem n3906_0_0j2 : SpanFeatureComponent (atomOwner ⟨3906,by decide⟩) 126 (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3906_0_0v (by simp) n3906_0_0t2
private theorem n3906_0_0j3 : SpanFeatureComponent (atomOwner ⟨3906,by decide⟩) 126 (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3906_0_0v (by simp) n3906_0_0t3
private theorem n3906_0_0j5 : SpanFeatureComponent (atomOwner ⟨3906,by decide⟩) 126 (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3906_0_0v (by simp) n3906_0_0t5
private theorem n3906_0_0j6 : SpanFeatureComponent (atomOwner ⟨3906,by decide⟩) 126 (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3906_0_0v (fun _ => activeSpan126) n3906_0_0t6
private theorem n3906_0_0j7 : SpanFeatureComponent (atomOwner ⟨3906,by decide⟩) 126 (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3906_0_0v (by simp) n3906_0_0t7
private theorem n3906_0_0j8 : SpanFeatureComponent (atomOwner ⟨3906,by decide⟩) 126 (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3906_0_0v (by simp) n3906_0_0t8
private theorem n3906_0_0j9 : SpanFeatureComponent (atomOwner ⟨3906,by decide⟩) 126 (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3906_0_0v (by simp) n3906_0_0t9
private theorem n3906_0_0j4 : SpanFeatureComponent (atomOwner ⟨3906,by decide⟩) 126 (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3906_valid endpointValue3907_valid endpointPass3906_4
private theorem n3906_0_0j10 : SpanFeatureComponent (atomOwner ⟨3906,by decide⟩) 126 (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3906_valid endpointValue3907_valid endpointPass3906_10
theorem atomReplay3906 : Numerics.SpanFeatureBounds (atomOwner ⟨3906,by decide⟩) (atomSpan ⟨3906,by decide⟩) (atomLeft ⟨3906,by decide⟩) (atomRight ⟨3906,by decide⟩) := by
  have hs : atomSpan ⟨3906,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3906,by decide⟩ = (⟨1061306341,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3906,by decide⟩ = (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3906_0_0j0
  · exact n3906_0_0j1
  · exact n3906_0_0j2
  · exact n3906_0_0j3
  · exact n3906_0_0j4
  · exact n3906_0_0j5
  · exact n3906_0_0j6
  · exact n3906_0_0j7
  · exact n3906_0_0j8
  · exact n3906_0_0j9
  · exact n3906_0_0j10
private theorem n3907_0_0j0 : SpanFeatureComponent (atomOwner ⟨3907,by decide⟩) 126 (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3907_0_0v (by simp) n3907_0_0t0
private theorem n3907_0_0j1 : SpanFeatureComponent (atomOwner ⟨3907,by decide⟩) 126 (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3907_0_0v (by simp) n3907_0_0t1
private theorem n3907_0_0j2 : SpanFeatureComponent (atomOwner ⟨3907,by decide⟩) 126 (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3907_0_0v (by simp) n3907_0_0t2
private theorem n3907_0_0j3 : SpanFeatureComponent (atomOwner ⟨3907,by decide⟩) 126 (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3907_0_0v (by simp) n3907_0_0t3
private theorem n3907_0_0j5 : SpanFeatureComponent (atomOwner ⟨3907,by decide⟩) 126 (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3907_0_0v (by simp) n3907_0_0t5
private theorem n3907_0_0j6 : SpanFeatureComponent (atomOwner ⟨3907,by decide⟩) 126 (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3907_0_0v (fun _ => activeSpan126) n3907_0_0t6
private theorem n3907_0_0j7 : SpanFeatureComponent (atomOwner ⟨3907,by decide⟩) 126 (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3907_0_0v (by simp) n3907_0_0t7
private theorem n3907_0_0j8 : SpanFeatureComponent (atomOwner ⟨3907,by decide⟩) 126 (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3907_0_0v (by simp) n3907_0_0t8
private theorem n3907_0_0j9 : SpanFeatureComponent (atomOwner ⟨3907,by decide⟩) 126 (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3907_0_0v (by simp) n3907_0_0t9
private theorem n3907_0_0j4 : SpanFeatureComponent (atomOwner ⟨3907,by decide⟩) 126 (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3907_valid endpointValue3908_valid endpointPass3907_4
private theorem n3907_0_0j10 : SpanFeatureComponent (atomOwner ⟨3907,by decide⟩) 126 (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3907_valid endpointValue3908_valid endpointPass3907_10
theorem atomReplay3907 : Numerics.SpanFeatureBounds (atomOwner ⟨3907,by decide⟩) (atomSpan ⟨3907,by decide⟩) (atomLeft ⟨3907,by decide⟩) (atomRight ⟨3907,by decide⟩) := by
  have hs : atomSpan ⟨3907,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3907,by decide⟩ = (⟨3581964163,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3907,by decide⟩ = (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3907_0_0j0
  · exact n3907_0_0j1
  · exact n3907_0_0j2
  · exact n3907_0_0j3
  · exact n3907_0_0j4
  · exact n3907_0_0j5
  · exact n3907_0_0j6
  · exact n3907_0_0j7
  · exact n3907_0_0j8
  · exact n3907_0_0j9
  · exact n3907_0_0j10
private theorem n3908_0_0j0 : SpanFeatureComponent (atomOwner ⟨3908,by decide⟩) 126 (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) (⟨16583679,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3908_0_0v (by simp) n3908_0_0t0
private theorem n3908_0_0j1 : SpanFeatureComponent (atomOwner ⟨3908,by decide⟩) 126 (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) (⟨16583679,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3908_0_0v (by simp) n3908_0_0t1
private theorem n3908_0_0j2 : SpanFeatureComponent (atomOwner ⟨3908,by decide⟩) 126 (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) (⟨16583679,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3908_0_0v (by simp) n3908_0_0t2
private theorem n3908_0_0j3 : SpanFeatureComponent (atomOwner ⟨3908,by decide⟩) 126 (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) (⟨16583679,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3908_0_0v (by simp) n3908_0_0t3
private theorem n3908_0_0j5 : SpanFeatureComponent (atomOwner ⟨3908,by decide⟩) 126 (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) (⟨16583679,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3908_0_0v (by simp) n3908_0_0t5
private theorem n3908_0_0j6 : SpanFeatureComponent (atomOwner ⟨3908,by decide⟩) 126 (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) (⟨16583679,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3908_0_0v (fun _ => activeSpan126) n3908_0_0t6
private theorem n3908_0_0j7 : SpanFeatureComponent (atomOwner ⟨3908,by decide⟩) 126 (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) (⟨16583679,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3908_0_0v (by simp) n3908_0_0t7
private theorem n3908_0_0j8 : SpanFeatureComponent (atomOwner ⟨3908,by decide⟩) 126 (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) (⟨16583679,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3908_0_0v (by simp) n3908_0_0t8
private theorem n3908_0_0j9 : SpanFeatureComponent (atomOwner ⟨3908,by decide⟩) 126 (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) (⟨16583679,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3908_0_0v (by simp) n3908_0_0t9
private theorem n3908_0_0j4 : SpanFeatureComponent (atomOwner ⟨3908,by decide⟩) 126 (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) (⟨16583679,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3908_valid endpointValue3909_valid endpointPass3908_4
private theorem n3908_0_0j10 : SpanFeatureComponent (atomOwner ⟨3908,by decide⟩) 126 (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) (⟨16583679,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3908_valid endpointValue3909_valid endpointPass3908_10
theorem atomReplay3908 : Numerics.SpanFeatureBounds (atomOwner ⟨3908,by decide⟩) (atomSpan ⟨3908,by decide⟩) (atomLeft ⟨3908,by decide⟩) (atomRight ⟨3908,by decide⟩) := by
  have hs : atomSpan ⟨3908,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3908,by decide⟩ = (⟨28656155341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3908,by decide⟩ = (⟨16583679,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3908_0_0j0
  · exact n3908_0_0j1
  · exact n3908_0_0j2
  · exact n3908_0_0j3
  · exact n3908_0_0j4
  · exact n3908_0_0j5
  · exact n3908_0_0j6
  · exact n3908_0_0j7
  · exact n3908_0_0j8
  · exact n3908_0_0j9
  · exact n3908_0_0j10
private theorem n3909_0_0j0 : SpanFeatureComponent (atomOwner ⟨3909,by decide⟩) 126 (⟨16583679,26214400,by decide,by decide⟩ : ℚ) (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3909_0_0v (by simp) n3909_0_0t0
private theorem n3909_0_0j1 : SpanFeatureComponent (atomOwner ⟨3909,by decide⟩) 126 (⟨16583679,26214400,by decide,by decide⟩ : ℚ) (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3909_0_0v (by simp) n3909_0_0t1
private theorem n3909_0_0j2 : SpanFeatureComponent (atomOwner ⟨3909,by decide⟩) 126 (⟨16583679,26214400,by decide,by decide⟩ : ℚ) (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3909_0_0v (by simp) n3909_0_0t2
private theorem n3909_0_0j3 : SpanFeatureComponent (atomOwner ⟨3909,by decide⟩) 126 (⟨16583679,26214400,by decide,by decide⟩ : ℚ) (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3909_0_0v (by simp) n3909_0_0t3
private theorem n3909_0_0j5 : SpanFeatureComponent (atomOwner ⟨3909,by decide⟩) 126 (⟨16583679,26214400,by decide,by decide⟩ : ℚ) (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3909_0_0v (by simp) n3909_0_0t5
private theorem n3909_0_0j6 : SpanFeatureComponent (atomOwner ⟨3909,by decide⟩) 126 (⟨16583679,26214400,by decide,by decide⟩ : ℚ) (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3909_0_0v (fun _ => activeSpan126) n3909_0_0t6
private theorem n3909_0_0j7 : SpanFeatureComponent (atomOwner ⟨3909,by decide⟩) 126 (⟨16583679,26214400,by decide,by decide⟩ : ℚ) (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3909_0_0v (by simp) n3909_0_0t7
private theorem n3909_0_0j8 : SpanFeatureComponent (atomOwner ⟨3909,by decide⟩) 126 (⟨16583679,26214400,by decide,by decide⟩ : ℚ) (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3909_0_0v (by simp) n3909_0_0t8
private theorem n3909_0_0j9 : SpanFeatureComponent (atomOwner ⟨3909,by decide⟩) 126 (⟨16583679,26214400,by decide,by decide⟩ : ℚ) (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3909_0_0v (by simp) n3909_0_0t9
private theorem n3909_0_0j4 : SpanFeatureComponent (atomOwner ⟨3909,by decide⟩) 126 (⟨16583679,26214400,by decide,by decide⟩ : ℚ) (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3909_valid endpointValue3910_valid endpointPass3909_4
private theorem n3909_0_0j10 : SpanFeatureComponent (atomOwner ⟨3909,by decide⟩) 126 (⟨16583679,26214400,by decide,by decide⟩ : ℚ) (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3909_valid endpointValue3910_valid endpointPass3909_10
theorem atomReplay3909 : Numerics.SpanFeatureBounds (atomOwner ⟨3909,by decide⟩) (atomSpan ⟨3909,by decide⟩) (atomLeft ⟨3909,by decide⟩) (atomRight ⟨3909,by decide⟩) := by
  have hs : atomSpan ⟨3909,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3909,by decide⟩ = (⟨16583679,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3909,by decide⟩ = (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3909_0_0j0
  · exact n3909_0_0j1
  · exact n3909_0_0j2
  · exact n3909_0_0j3
  · exact n3909_0_0j4
  · exact n3909_0_0j5
  · exact n3909_0_0j6
  · exact n3909_0_0j7
  · exact n3909_0_0j8
  · exact n3909_0_0j9
  · exact n3909_0_0j10
private theorem n3910_0_0j0 : SpanFeatureComponent (atomOwner ⟨3910,by decide⟩) 126 (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3910_0_0v (by simp) n3910_0_0t0
private theorem n3910_0_0j1 : SpanFeatureComponent (atomOwner ⟨3910,by decide⟩) 126 (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3910_0_0v (by simp) n3910_0_0t1
private theorem n3910_0_0j2 : SpanFeatureComponent (atomOwner ⟨3910,by decide⟩) 126 (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3910_0_0v (by simp) n3910_0_0t2
private theorem n3910_0_0j3 : SpanFeatureComponent (atomOwner ⟨3910,by decide⟩) 126 (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3910_0_0v (by simp) n3910_0_0t3
private theorem n3910_0_0j5 : SpanFeatureComponent (atomOwner ⟨3910,by decide⟩) 126 (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3910_0_0v (by simp) n3910_0_0t5
private theorem n3910_0_0j6 : SpanFeatureComponent (atomOwner ⟨3910,by decide⟩) 126 (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3910_0_0v (fun _ => activeSpan126) n3910_0_0t6
private theorem n3910_0_0j7 : SpanFeatureComponent (atomOwner ⟨3910,by decide⟩) 126 (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3910_0_0v (by simp) n3910_0_0t7
private theorem n3910_0_0j8 : SpanFeatureComponent (atomOwner ⟨3910,by decide⟩) 126 (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3910_0_0v (by simp) n3910_0_0t8
private theorem n3910_0_0j9 : SpanFeatureComponent (atomOwner ⟨3910,by decide⟩) 126 (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3910_0_0v (by simp) n3910_0_0t9
private theorem n3910_0_0j4 : SpanFeatureComponent (atomOwner ⟨3910,by decide⟩) 126 (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3910_valid endpointValue3911_valid endpointPass3910_4
private theorem n3910_0_0j10 : SpanFeatureComponent (atomOwner ⟨3910,by decide⟩) 126 (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3910_valid endpointValue3911_valid endpointPass3910_10
theorem atomReplay3910 : Numerics.SpanFeatureBounds (atomOwner ⟨3910,by decide⟩) (atomSpan ⟨3910,by decide⟩) (atomLeft ⟨3910,by decide⟩) (atomRight ⟨3910,by decide⟩) := by
  have hs : atomSpan ⟨3910,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3910,by decide⟩ = (⟨28657039211,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3910,by decide⟩ = (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3910_0_0j0
  · exact n3910_0_0j1
  · exact n3910_0_0j2
  · exact n3910_0_0j3
  · exact n3910_0_0j4
  · exact n3910_0_0j5
  · exact n3910_0_0j6
  · exact n3910_0_0j7
  · exact n3910_0_0j8
  · exact n3910_0_0j9
  · exact n3910_0_0j10
private theorem n3911_0_0j0 : SpanFeatureComponent (atomOwner ⟨3911,by decide⟩) 126 (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3911_0_0v (by simp) n3911_0_0t0
private theorem n3911_0_0j1 : SpanFeatureComponent (atomOwner ⟨3911,by decide⟩) 126 (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3911_0_0v (by simp) n3911_0_0t1
private theorem n3911_0_0j2 : SpanFeatureComponent (atomOwner ⟨3911,by decide⟩) 126 (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3911_0_0v (by simp) n3911_0_0t2
private theorem n3911_0_0j3 : SpanFeatureComponent (atomOwner ⟨3911,by decide⟩) 126 (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3911_0_0v (by simp) n3911_0_0t3
private theorem n3911_0_0j5 : SpanFeatureComponent (atomOwner ⟨3911,by decide⟩) 126 (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3911_0_0v (by simp) n3911_0_0t5
private theorem n3911_0_0j6 : SpanFeatureComponent (atomOwner ⟨3911,by decide⟩) 126 (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3911_0_0v (fun _ => activeSpan126) n3911_0_0t6
private theorem n3911_0_0j7 : SpanFeatureComponent (atomOwner ⟨3911,by decide⟩) 126 (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3911_0_0v (by simp) n3911_0_0t7
private theorem n3911_0_0j8 : SpanFeatureComponent (atomOwner ⟨3911,by decide⟩) 126 (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3911_0_0v (by simp) n3911_0_0t8
private theorem n3911_0_0j9 : SpanFeatureComponent (atomOwner ⟨3911,by decide⟩) 126 (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3911_0_0v (by simp) n3911_0_0t9
private theorem n3911_0_0j4 : SpanFeatureComponent (atomOwner ⟨3911,by decide⟩) 126 (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3911_valid endpointValue3912_valid endpointPass3911_4
private theorem n3911_0_0j10 : SpanFeatureComponent (atomOwner ⟨3911,by decide⟩) 126 (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3911_valid endpointValue3912_valid endpointPass3911_10
theorem atomReplay3911 : Numerics.SpanFeatureBounds (atomOwner ⟨3911,by decide⟩) (atomSpan ⟨3911,by decide⟩) (atomLeft ⟨3911,by decide⟩) (atomRight ⟨3911,by decide⟩) := by
  have hs : atomSpan ⟨3911,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3911,by decide⟩ = (⟨3582185129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3911,by decide⟩ = (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3911_0_0j0
  · exact n3911_0_0j1
  · exact n3911_0_0j2
  · exact n3911_0_0j3
  · exact n3911_0_0j4
  · exact n3911_0_0j5
  · exact n3911_0_0j6
  · exact n3911_0_0j7
  · exact n3911_0_0j8
  · exact n3911_0_0j9
  · exact n3911_0_0j10
private theorem n3912_0_0j0 : SpanFeatureComponent (atomOwner ⟨3912,by decide⟩) 126 (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) (⟨6996671,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3912_0_0v (by simp) n3912_0_0t0
private theorem n3912_0_0j1 : SpanFeatureComponent (atomOwner ⟨3912,by decide⟩) 126 (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) (⟨6996671,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3912_0_0v (by simp) n3912_0_0t1
private theorem n3912_0_0j2 : SpanFeatureComponent (atomOwner ⟨3912,by decide⟩) 126 (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) (⟨6996671,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3912_0_0v (by simp) n3912_0_0t2
private theorem n3912_0_0j3 : SpanFeatureComponent (atomOwner ⟨3912,by decide⟩) 126 (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) (⟨6996671,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3912_0_0v (by simp) n3912_0_0t3
private theorem n3912_0_0j5 : SpanFeatureComponent (atomOwner ⟨3912,by decide⟩) 126 (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) (⟨6996671,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3912_0_0v (by simp) n3912_0_0t5
private theorem n3912_0_0j6 : SpanFeatureComponent (atomOwner ⟨3912,by decide⟩) 126 (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) (⟨6996671,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3912_0_0v (fun _ => activeSpan126) n3912_0_0t6
private theorem n3912_0_0j7 : SpanFeatureComponent (atomOwner ⟨3912,by decide⟩) 126 (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) (⟨6996671,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3912_0_0v (by simp) n3912_0_0t7
private theorem n3912_0_0j8 : SpanFeatureComponent (atomOwner ⟨3912,by decide⟩) 126 (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) (⟨6996671,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3912_0_0v (by simp) n3912_0_0t8
private theorem n3912_0_0j9 : SpanFeatureComponent (atomOwner ⟨3912,by decide⟩) 126 (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) (⟨6996671,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3912_0_0v (by simp) n3912_0_0t9
private theorem n3912_0_0j4 : SpanFeatureComponent (atomOwner ⟨3912,by decide⟩) 126 (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) (⟨6996671,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3912_valid endpointValue3913_valid endpointPass3912_4
private theorem n3912_0_0j10 : SpanFeatureComponent (atomOwner ⟨3912,by decide⟩) 126 (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) (⟨6996671,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3912_valid endpointValue3913_valid endpointPass3912_10
theorem atomReplay3912 : Numerics.SpanFeatureBounds (atomOwner ⟨3912,by decide⟩) (atomSpan ⟨3912,by decide⟩) (atomLeft ⟨3912,by decide⟩) (atomRight ⟨3912,by decide⟩) := by
  have hs : atomSpan ⟨3912,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3912,by decide⟩ = (⟨1061404547,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3912,by decide⟩ = (⟨6996671,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3912_0_0j0
  · exact n3912_0_0j1
  · exact n3912_0_0j2
  · exact n3912_0_0j3
  · exact n3912_0_0j4
  · exact n3912_0_0j5
  · exact n3912_0_0j6
  · exact n3912_0_0j7
  · exact n3912_0_0j8
  · exact n3912_0_0j9
  · exact n3912_0_0j10
private theorem n3913_0_0j0 : SpanFeatureComponent (atomOwner ⟨3913,by decide⟩) 126 (⟨6996671,11059200,by decide,by decide⟩ : ℚ) (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3913_0_0v (by simp) n3913_0_0t0
private theorem n3913_0_0j1 : SpanFeatureComponent (atomOwner ⟨3913,by decide⟩) 126 (⟨6996671,11059200,by decide,by decide⟩ : ℚ) (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3913_0_0v (by simp) n3913_0_0t1
private theorem n3913_0_0j2 : SpanFeatureComponent (atomOwner ⟨3913,by decide⟩) 126 (⟨6996671,11059200,by decide,by decide⟩ : ℚ) (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3913_0_0v (by simp) n3913_0_0t2
private theorem n3913_0_0j3 : SpanFeatureComponent (atomOwner ⟨3913,by decide⟩) 126 (⟨6996671,11059200,by decide,by decide⟩ : ℚ) (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3913_0_0v (by simp) n3913_0_0t3
private theorem n3913_0_0j5 : SpanFeatureComponent (atomOwner ⟨3913,by decide⟩) 126 (⟨6996671,11059200,by decide,by decide⟩ : ℚ) (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3913_0_0v (by simp) n3913_0_0t5
private theorem n3913_0_0j6 : SpanFeatureComponent (atomOwner ⟨3913,by decide⟩) 126 (⟨6996671,11059200,by decide,by decide⟩ : ℚ) (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3913_0_0v (fun _ => activeSpan126) n3913_0_0t6
private theorem n3913_0_0j7 : SpanFeatureComponent (atomOwner ⟨3913,by decide⟩) 126 (⟨6996671,11059200,by decide,by decide⟩ : ℚ) (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3913_0_0v (by simp) n3913_0_0t7
private theorem n3913_0_0j8 : SpanFeatureComponent (atomOwner ⟨3913,by decide⟩) 126 (⟨6996671,11059200,by decide,by decide⟩ : ℚ) (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3913_0_0v (by simp) n3913_0_0t8
private theorem n3913_0_0j9 : SpanFeatureComponent (atomOwner ⟨3913,by decide⟩) 126 (⟨6996671,11059200,by decide,by decide⟩ : ℚ) (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3913_0_0v (by simp) n3913_0_0t9
private theorem n3913_0_0j4 : SpanFeatureComponent (atomOwner ⟨3913,by decide⟩) 126 (⟨6996671,11059200,by decide,by decide⟩ : ℚ) (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3913_valid endpointValue3914_valid endpointPass3913_4
private theorem n3913_0_0j10 : SpanFeatureComponent (atomOwner ⟨3913,by decide⟩) 126 (⟨6996671,11059200,by decide,by decide⟩ : ℚ) (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3913_valid endpointValue3914_valid endpointPass3913_10
theorem atomReplay3913 : Numerics.SpanFeatureBounds (atomOwner ⟨3913,by decide⟩) (atomSpan ⟨3913,by decide⟩) (atomLeft ⟨3913,by decide⟩) (atomRight ⟨3913,by decide⟩) := by
  have hs : atomSpan ⟨3913,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3913,by decide⟩ = (⟨6996671,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3913,by decide⟩ = (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3913_0_0j0
  · exact n3913_0_0j1
  · exact n3913_0_0j2
  · exact n3913_0_0j3
  · exact n3913_0_0j4
  · exact n3913_0_0j5
  · exact n3913_0_0j6
  · exact n3913_0_0j7
  · exact n3913_0_0j8
  · exact n3913_0_0j9
  · exact n3913_0_0j10
private theorem n3914_0_0j0 : SpanFeatureComponent (atomOwner ⟨3914,by decide⟩) 126 (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) (⟨132681701,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3914_0_0v (by simp) n3914_0_0t0
private theorem n3914_0_0j1 : SpanFeatureComponent (atomOwner ⟨3914,by decide⟩) 126 (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) (⟨132681701,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3914_0_0v (by simp) n3914_0_0t1
private theorem n3914_0_0j2 : SpanFeatureComponent (atomOwner ⟨3914,by decide⟩) 126 (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) (⟨132681701,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3914_0_0v (by simp) n3914_0_0t2
private theorem n3914_0_0j3 : SpanFeatureComponent (atomOwner ⟨3914,by decide⟩) 126 (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) (⟨132681701,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3914_0_0v (by simp) n3914_0_0t3
private theorem n3914_0_0j5 : SpanFeatureComponent (atomOwner ⟨3914,by decide⟩) 126 (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) (⟨132681701,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3914_0_0v (by simp) n3914_0_0t5
private theorem n3914_0_0j6 : SpanFeatureComponent (atomOwner ⟨3914,by decide⟩) 126 (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) (⟨132681701,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3914_0_0v (fun _ => activeSpan126) n3914_0_0t6
private theorem n3914_0_0j7 : SpanFeatureComponent (atomOwner ⟨3914,by decide⟩) 126 (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) (⟨132681701,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3914_0_0v (by simp) n3914_0_0t7
private theorem n3914_0_0j8 : SpanFeatureComponent (atomOwner ⟨3914,by decide⟩) 126 (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) (⟨132681701,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3914_0_0v (by simp) n3914_0_0t8
private theorem n3914_0_0j9 : SpanFeatureComponent (atomOwner ⟨3914,by decide⟩) 126 (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) (⟨132681701,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3914_0_0v (by simp) n3914_0_0t9
private theorem n3914_0_0j4 : SpanFeatureComponent (atomOwner ⟨3914,by decide⟩) 126 (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) (⟨132681701,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3914_valid endpointValue3915_valid endpointPass3914_4
private theorem n3914_0_0j10 : SpanFeatureComponent (atomOwner ⟨3914,by decide⟩) 126 (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) (⟨132681701,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3914_valid endpointValue3915_valid endpointPass3914_10
theorem atomReplay3914 : Numerics.SpanFeatureBounds (atomOwner ⟨3914,by decide⟩) (atomSpan ⟨3914,by decide⟩) (atomLeft ⟨3914,by decide⟩) (atomRight ⟨3914,by decide⟩) := by
  have hs : atomSpan ⟨3914,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3914,by decide⟩ = (⟨28658805967,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3914,by decide⟩ = (⟨132681701,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3914_0_0j0
  · exact n3914_0_0j1
  · exact n3914_0_0j2
  · exact n3914_0_0j3
  · exact n3914_0_0j4
  · exact n3914_0_0j5
  · exact n3914_0_0j6
  · exact n3914_0_0j7
  · exact n3914_0_0j8
  · exact n3914_0_0j9
  · exact n3914_0_0j10
private theorem n3915_0_0j0 : SpanFeatureComponent (atomOwner ⟨3915,by decide⟩) 126 (⟨132681701,209715200,by decide,by decide⟩ : ℚ) (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3915_0_0v (by simp) n3915_0_0t0
private theorem n3915_0_0j1 : SpanFeatureComponent (atomOwner ⟨3915,by decide⟩) 126 (⟨132681701,209715200,by decide,by decide⟩ : ℚ) (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3915_0_0v (by simp) n3915_0_0t1
private theorem n3915_0_0j2 : SpanFeatureComponent (atomOwner ⟨3915,by decide⟩) 126 (⟨132681701,209715200,by decide,by decide⟩ : ℚ) (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3915_0_0v (by simp) n3915_0_0t2
private theorem n3915_0_0j3 : SpanFeatureComponent (atomOwner ⟨3915,by decide⟩) 126 (⟨132681701,209715200,by decide,by decide⟩ : ℚ) (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3915_0_0v (by simp) n3915_0_0t3
private theorem n3915_0_0j5 : SpanFeatureComponent (atomOwner ⟨3915,by decide⟩) 126 (⟨132681701,209715200,by decide,by decide⟩ : ℚ) (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3915_0_0v (by simp) n3915_0_0t5
private theorem n3915_0_0j6 : SpanFeatureComponent (atomOwner ⟨3915,by decide⟩) 126 (⟨132681701,209715200,by decide,by decide⟩ : ℚ) (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3915_0_0v (fun _ => activeSpan126) n3915_0_0t6
private theorem n3915_0_0j7 : SpanFeatureComponent (atomOwner ⟨3915,by decide⟩) 126 (⟨132681701,209715200,by decide,by decide⟩ : ℚ) (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3915_0_0v (by simp) n3915_0_0t7
private theorem n3915_0_0j8 : SpanFeatureComponent (atomOwner ⟨3915,by decide⟩) 126 (⟨132681701,209715200,by decide,by decide⟩ : ℚ) (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3915_0_0v (by simp) n3915_0_0t8
private theorem n3915_0_0j9 : SpanFeatureComponent (atomOwner ⟨3915,by decide⟩) 126 (⟨132681701,209715200,by decide,by decide⟩ : ℚ) (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3915_0_0v (by simp) n3915_0_0t9
private theorem n3915_0_0j4 : SpanFeatureComponent (atomOwner ⟨3915,by decide⟩) 126 (⟨132681701,209715200,by decide,by decide⟩ : ℚ) (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3915_valid endpointValue3916_valid endpointPass3915_4
private theorem n3915_0_0j10 : SpanFeatureComponent (atomOwner ⟨3915,by decide⟩) 126 (⟨132681701,209715200,by decide,by decide⟩ : ℚ) (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3915_valid endpointValue3916_valid endpointPass3915_10
theorem atomReplay3915 : Numerics.SpanFeatureBounds (atomOwner ⟨3915,by decide⟩) (atomSpan ⟨3915,by decide⟩) (atomLeft ⟨3915,by decide⟩) (atomRight ⟨3915,by decide⟩) := by
  have hs : atomSpan ⟨3915,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3915,by decide⟩ = (⟨132681701,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3915,by decide⟩ = (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3915_0_0j0
  · exact n3915_0_0j1
  · exact n3915_0_0j2
  · exact n3915_0_0j3
  · exact n3915_0_0j4
  · exact n3915_0_0j5
  · exact n3915_0_0j6
  · exact n3915_0_0j7
  · exact n3915_0_0j8
  · exact n3915_0_0j9
  · exact n3915_0_0j10
private theorem n3916_0_0j0 : SpanFeatureComponent (atomOwner ⟨3916,by decide⟩) 126 (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) (⟨447814531,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3916_0_0v (by simp) n3916_0_0t0
private theorem n3916_0_0j1 : SpanFeatureComponent (atomOwner ⟨3916,by decide⟩) 126 (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) (⟨447814531,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3916_0_0v (by simp) n3916_0_0t1
private theorem n3916_0_0j2 : SpanFeatureComponent (atomOwner ⟨3916,by decide⟩) 126 (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) (⟨447814531,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3916_0_0v (by simp) n3916_0_0t2
private theorem n3916_0_0j3 : SpanFeatureComponent (atomOwner ⟨3916,by decide⟩) 126 (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) (⟨447814531,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3916_0_0v (by simp) n3916_0_0t3
private theorem n3916_0_0j5 : SpanFeatureComponent (atomOwner ⟨3916,by decide⟩) 126 (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) (⟨447814531,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3916_0_0v (by simp) n3916_0_0t5
private theorem n3916_0_0j6 : SpanFeatureComponent (atomOwner ⟨3916,by decide⟩) 126 (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) (⟨447814531,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3916_0_0v (fun _ => activeSpan126) n3916_0_0t6
private theorem n3916_0_0j7 : SpanFeatureComponent (atomOwner ⟨3916,by decide⟩) 126 (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) (⟨447814531,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3916_0_0v (by simp) n3916_0_0t7
private theorem n3916_0_0j8 : SpanFeatureComponent (atomOwner ⟨3916,by decide⟩) 126 (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) (⟨447814531,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3916_0_0v (by simp) n3916_0_0t8
private theorem n3916_0_0j9 : SpanFeatureComponent (atomOwner ⟨3916,by decide⟩) 126 (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) (⟨447814531,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3916_0_0v (by simp) n3916_0_0t9
private theorem n3916_0_0j4 : SpanFeatureComponent (atomOwner ⟨3916,by decide⟩) 126 (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) (⟨447814531,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3916_valid endpointValue3917_valid endpointPass3916_4
private theorem n3916_0_0j10 : SpanFeatureComponent (atomOwner ⟨3916,by decide⟩) 126 (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) (⟨447814531,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3916_valid endpointValue3917_valid endpointPass3916_10
theorem atomReplay3916 : Numerics.SpanFeatureBounds (atomOwner ⟨3916,by decide⟩) (atomSpan ⟨3916,by decide⟩) (atomLeft ⟨3916,by decide⟩) (atomRight ⟨3916,by decide⟩) := by
  have hs : atomSpan ⟨3916,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3916,by decide⟩ = (⟨28659688757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3916,by decide⟩ = (⟨447814531,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3916_0_0j0
  · exact n3916_0_0j1
  · exact n3916_0_0j2
  · exact n3916_0_0j3
  · exact n3916_0_0j4
  · exact n3916_0_0j5
  · exact n3916_0_0j6
  · exact n3916_0_0j7
  · exact n3916_0_0j8
  · exact n3916_0_0j9
  · exact n3916_0_0j10
private theorem n3917_0_0j0 : SpanFeatureComponent (atomOwner ⟨3917,by decide⟩) 126 (⟨447814531,707788800,by decide,by decide⟩ : ℚ) (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3917_0_0v (by simp) n3917_0_0t0
private theorem n3917_0_0j1 : SpanFeatureComponent (atomOwner ⟨3917,by decide⟩) 126 (⟨447814531,707788800,by decide,by decide⟩ : ℚ) (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3917_0_0v (by simp) n3917_0_0t1
private theorem n3917_0_0j2 : SpanFeatureComponent (atomOwner ⟨3917,by decide⟩) 126 (⟨447814531,707788800,by decide,by decide⟩ : ℚ) (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3917_0_0v (by simp) n3917_0_0t2
private theorem n3917_0_0j3 : SpanFeatureComponent (atomOwner ⟨3917,by decide⟩) 126 (⟨447814531,707788800,by decide,by decide⟩ : ℚ) (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3917_0_0v (by simp) n3917_0_0t3
private theorem n3917_0_0j5 : SpanFeatureComponent (atomOwner ⟨3917,by decide⟩) 126 (⟨447814531,707788800,by decide,by decide⟩ : ℚ) (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3917_0_0v (by simp) n3917_0_0t5
private theorem n3917_0_0j6 : SpanFeatureComponent (atomOwner ⟨3917,by decide⟩) 126 (⟨447814531,707788800,by decide,by decide⟩ : ℚ) (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3917_0_0v (fun _ => activeSpan126) n3917_0_0t6
private theorem n3917_0_0j7 : SpanFeatureComponent (atomOwner ⟨3917,by decide⟩) 126 (⟨447814531,707788800,by decide,by decide⟩ : ℚ) (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3917_0_0v (by simp) n3917_0_0t7
private theorem n3917_0_0j8 : SpanFeatureComponent (atomOwner ⟨3917,by decide⟩) 126 (⟨447814531,707788800,by decide,by decide⟩ : ℚ) (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3917_0_0v (by simp) n3917_0_0t8
private theorem n3917_0_0j9 : SpanFeatureComponent (atomOwner ⟨3917,by decide⟩) 126 (⟨447814531,707788800,by decide,by decide⟩ : ℚ) (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3917_0_0v (by simp) n3917_0_0t9
private theorem n3917_0_0j4 : SpanFeatureComponent (atomOwner ⟨3917,by decide⟩) 126 (⟨447814531,707788800,by decide,by decide⟩ : ℚ) (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3917_valid endpointValue3918_valid endpointPass3917_4
private theorem n3917_0_0j10 : SpanFeatureComponent (atomOwner ⟨3917,by decide⟩) 126 (⟨447814531,707788800,by decide,by decide⟩ : ℚ) (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3917_valid endpointValue3918_valid endpointPass3917_10
theorem atomReplay3917 : Numerics.SpanFeatureBounds (atomOwner ⟨3917,by decide⟩) (atomSpan ⟨3917,by decide⟩) (atomLeft ⟨3917,by decide⟩) (atomRight ⟨3917,by decide⟩) := by
  have hs : atomSpan ⟨3917,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3917,by decide⟩ = (⟨447814531,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3917,by decide⟩ = (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3917_0_0j0
  · exact n3917_0_0j1
  · exact n3917_0_0j2
  · exact n3917_0_0j3
  · exact n3917_0_0j4
  · exact n3917_0_0j5
  · exact n3917_0_0j6
  · exact n3917_0_0j7
  · exact n3917_0_0j8
  · exact n3917_0_0j9
  · exact n3917_0_0j10
private theorem n3918_0_0j0 : SpanFeatureComponent (atomOwner ⟨3918,by decide⟩) 126 (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3918_0_0v (by simp) n3918_0_0t0
private theorem n3918_0_0j1 : SpanFeatureComponent (atomOwner ⟨3918,by decide⟩) 126 (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3918_0_0v (by simp) n3918_0_0t1
private theorem n3918_0_0j2 : SpanFeatureComponent (atomOwner ⟨3918,by decide⟩) 126 (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3918_0_0v (by simp) n3918_0_0t2
private theorem n3918_0_0j3 : SpanFeatureComponent (atomOwner ⟨3918,by decide⟩) 126 (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3918_0_0v (by simp) n3918_0_0t3
private theorem n3918_0_0j5 : SpanFeatureComponent (atomOwner ⟨3918,by decide⟩) 126 (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3918_0_0v (by simp) n3918_0_0t5
private theorem n3918_0_0j6 : SpanFeatureComponent (atomOwner ⟨3918,by decide⟩) 126 (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3918_0_0v (fun _ => activeSpan126) n3918_0_0t6
private theorem n3918_0_0j7 : SpanFeatureComponent (atomOwner ⟨3918,by decide⟩) 126 (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3918_0_0v (by simp) n3918_0_0t7
private theorem n3918_0_0j8 : SpanFeatureComponent (atomOwner ⟨3918,by decide⟩) 126 (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3918_0_0v (by simp) n3918_0_0t8
private theorem n3918_0_0j9 : SpanFeatureComponent (atomOwner ⟨3918,by decide⟩) 126 (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3918_0_0v (by simp) n3918_0_0t9
private theorem n3918_0_0j4 : SpanFeatureComponent (atomOwner ⟨3918,by decide⟩) 126 (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3918_valid endpointValue3919_valid endpointPass3918_4
private theorem n3918_0_0j10 : SpanFeatureComponent (atomOwner ⟨3918,by decide⟩) 126 (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3918_valid endpointValue3919_valid endpointPass3918_10
theorem atomReplay3918 : Numerics.SpanFeatureBounds (atomOwner ⟨3918,by decide⟩) (atomSpan ⟨3918,by decide⟩) (atomLeft ⟨3918,by decide⟩) (atomRight ⟨3918,by decide⟩) := by
  have hs : atomSpan ⟨3918,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3918,by decide⟩ = (⟨1061502633,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3918,by decide⟩ = (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3918_0_0j0
  · exact n3918_0_0j1
  · exact n3918_0_0j2
  · exact n3918_0_0j3
  · exact n3918_0_0j4
  · exact n3918_0_0j5
  · exact n3918_0_0j6
  · exact n3918_0_0j7
  · exact n3918_0_0j8
  · exact n3918_0_0j9
  · exact n3918_0_0j10
private theorem n3919_0_0j0 : SpanFeatureComponent (atomOwner ⟨3919,by decide⟩) 126 (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3919_0_0v (by simp) n3919_0_0t0
private theorem n3919_0_0j1 : SpanFeatureComponent (atomOwner ⟨3919,by decide⟩) 126 (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3919_0_0v (by simp) n3919_0_0t1
private theorem n3919_0_0j2 : SpanFeatureComponent (atomOwner ⟨3919,by decide⟩) 126 (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3919_0_0v (by simp) n3919_0_0t2
private theorem n3919_0_0j3 : SpanFeatureComponent (atomOwner ⟨3919,by decide⟩) 126 (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3919_0_0v (by simp) n3919_0_0t3
private theorem n3919_0_0j5 : SpanFeatureComponent (atomOwner ⟨3919,by decide⟩) 126 (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3919_0_0v (by simp) n3919_0_0t5
private theorem n3919_0_0j6 : SpanFeatureComponent (atomOwner ⟨3919,by decide⟩) 126 (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3919_0_0v (fun _ => activeSpan126) n3919_0_0t6
private theorem n3919_0_0j7 : SpanFeatureComponent (atomOwner ⟨3919,by decide⟩) 126 (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3919_0_0v (by simp) n3919_0_0t7
private theorem n3919_0_0j8 : SpanFeatureComponent (atomOwner ⟨3919,by decide⟩) 126 (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3919_0_0v (by simp) n3919_0_0t8
private theorem n3919_0_0j9 : SpanFeatureComponent (atomOwner ⟨3919,by decide⟩) 126 (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3919_0_0v (by simp) n3919_0_0t9
private theorem n3919_0_0j4 : SpanFeatureComponent (atomOwner ⟨3919,by decide⟩) 126 (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3919_valid endpointValue3920_valid endpointPass3919_4
private theorem n3919_0_0j10 : SpanFeatureComponent (atomOwner ⟨3919,by decide⟩) 126 (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3919_valid endpointValue3920_valid endpointPass3919_10
theorem atomReplay3919 : Numerics.SpanFeatureBounds (atomOwner ⟨3919,by decide⟩) (atomSpan ⟨3919,by decide⟩) (atomLeft ⟨3919,by decide⟩) (atomRight ⟨3919,by decide⟩) := by
  have hs : atomSpan ⟨3919,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3919,by decide⟩ = (⟨3582626509,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3919,by decide⟩ = (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3919_0_0j0
  · exact n3919_0_0j1
  · exact n3919_0_0j2
  · exact n3919_0_0j3
  · exact n3919_0_0j4
  · exact n3919_0_0j5
  · exact n3919_0_0j6
  · exact n3919_0_0j7
  · exact n3919_0_0j8
  · exact n3919_0_0j9
  · exact n3919_0_0j10
private theorem n3920_0_0j0 : SpanFeatureComponent (atomOwner ⟨3920,by decide⟩) 126 (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) (⟨2073343,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3920_0_0v (by simp) n3920_0_0t0
private theorem n3920_0_0j1 : SpanFeatureComponent (atomOwner ⟨3920,by decide⟩) 126 (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) (⟨2073343,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3920_0_0v (by simp) n3920_0_0t1
private theorem n3920_0_0j2 : SpanFeatureComponent (atomOwner ⟨3920,by decide⟩) 126 (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) (⟨2073343,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3920_0_0v (by simp) n3920_0_0t2
private theorem n3920_0_0j3 : SpanFeatureComponent (atomOwner ⟨3920,by decide⟩) 126 (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) (⟨2073343,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3920_0_0v (by simp) n3920_0_0t3
private theorem n3920_0_0j5 : SpanFeatureComponent (atomOwner ⟨3920,by decide⟩) 126 (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) (⟨2073343,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3920_0_0v (by simp) n3920_0_0t5
private theorem n3920_0_0j6 : SpanFeatureComponent (atomOwner ⟨3920,by decide⟩) 126 (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) (⟨2073343,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3920_0_0v (fun _ => activeSpan126) n3920_0_0t6
private theorem n3920_0_0j7 : SpanFeatureComponent (atomOwner ⟨3920,by decide⟩) 126 (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) (⟨2073343,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3920_0_0v (by simp) n3920_0_0t7
private theorem n3920_0_0j8 : SpanFeatureComponent (atomOwner ⟨3920,by decide⟩) 126 (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) (⟨2073343,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3920_0_0v (by simp) n3920_0_0t8
private theorem n3920_0_0j9 : SpanFeatureComponent (atomOwner ⟨3920,by decide⟩) 126 (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) (⟨2073343,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3920_0_0v (by simp) n3920_0_0t9
private theorem n3920_0_0j4 : SpanFeatureComponent (atomOwner ⟨3920,by decide⟩) 126 (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) (⟨2073343,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3920_valid endpointValue3921_valid endpointPass3920_4
private theorem n3920_0_0j10 : SpanFeatureComponent (atomOwner ⟨3920,by decide⟩) 126 (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) (⟨2073343,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3920_valid endpointValue3921_valid endpointPass3920_10
theorem atomReplay3920 : Numerics.SpanFeatureBounds (atomOwner ⟨3920,by decide⟩) (atomSpan ⟨3920,by decide⟩) (atomLeft ⟨3920,by decide⟩) (atomRight ⟨3920,by decide⟩) := by
  have hs : atomSpan ⟨3920,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3920,by decide⟩ = (⟨28661452921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3920,by decide⟩ = (⟨2073343,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3920_0_0j0
  · exact n3920_0_0j1
  · exact n3920_0_0j2
  · exact n3920_0_0j3
  · exact n3920_0_0j4
  · exact n3920_0_0j5
  · exact n3920_0_0j6
  · exact n3920_0_0j7
  · exact n3920_0_0j8
  · exact n3920_0_0j9
  · exact n3920_0_0j10
private theorem n3921_0_0j0 : SpanFeatureComponent (atomOwner ⟨3921,by decide⟩) 126 (⟨2073343,3276800,by decide,by decide⟩ : ℚ) (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3921_0_0v (by simp) n3921_0_0t0
private theorem n3921_0_0j1 : SpanFeatureComponent (atomOwner ⟨3921,by decide⟩) 126 (⟨2073343,3276800,by decide,by decide⟩ : ℚ) (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3921_0_0v (by simp) n3921_0_0t1
private theorem n3921_0_0j2 : SpanFeatureComponent (atomOwner ⟨3921,by decide⟩) 126 (⟨2073343,3276800,by decide,by decide⟩ : ℚ) (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3921_0_0v (by simp) n3921_0_0t2
private theorem n3921_0_0j3 : SpanFeatureComponent (atomOwner ⟨3921,by decide⟩) 126 (⟨2073343,3276800,by decide,by decide⟩ : ℚ) (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3921_0_0v (by simp) n3921_0_0t3
private theorem n3921_0_0j5 : SpanFeatureComponent (atomOwner ⟨3921,by decide⟩) 126 (⟨2073343,3276800,by decide,by decide⟩ : ℚ) (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3921_0_0v (by simp) n3921_0_0t5
private theorem n3921_0_0j6 : SpanFeatureComponent (atomOwner ⟨3921,by decide⟩) 126 (⟨2073343,3276800,by decide,by decide⟩ : ℚ) (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3921_0_0v (fun _ => activeSpan126) n3921_0_0t6
private theorem n3921_0_0j7 : SpanFeatureComponent (atomOwner ⟨3921,by decide⟩) 126 (⟨2073343,3276800,by decide,by decide⟩ : ℚ) (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3921_0_0v (by simp) n3921_0_0t7
private theorem n3921_0_0j8 : SpanFeatureComponent (atomOwner ⟨3921,by decide⟩) 126 (⟨2073343,3276800,by decide,by decide⟩ : ℚ) (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3921_0_0v (by simp) n3921_0_0t8
private theorem n3921_0_0j9 : SpanFeatureComponent (atomOwner ⟨3921,by decide⟩) 126 (⟨2073343,3276800,by decide,by decide⟩ : ℚ) (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3921_0_0v (by simp) n3921_0_0t9
private theorem n3921_0_0j4 : SpanFeatureComponent (atomOwner ⟨3921,by decide⟩) 126 (⟨2073343,3276800,by decide,by decide⟩ : ℚ) (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3921_valid endpointValue3922_valid endpointPass3921_4
private theorem n3921_0_0j10 : SpanFeatureComponent (atomOwner ⟨3921,by decide⟩) 126 (⟨2073343,3276800,by decide,by decide⟩ : ℚ) (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3921_valid endpointValue3922_valid endpointPass3921_10
theorem atomReplay3921 : Numerics.SpanFeatureBounds (atomOwner ⟨3921,by decide⟩) (atomSpan ⟨3921,by decide⟩) (atomLeft ⟨3921,by decide⟩) (atomRight ⟨3921,by decide⟩) := by
  have hs : atomSpan ⟨3921,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3921,by decide⟩ = (⟨2073343,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3921,by decide⟩ = (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3921_0_0j0
  · exact n3921_0_0j1
  · exact n3921_0_0j2
  · exact n3921_0_0j3
  · exact n3921_0_0j4
  · exact n3921_0_0j5
  · exact n3921_0_0j6
  · exact n3921_0_0j7
  · exact n3921_0_0j8
  · exact n3921_0_0j9
  · exact n3921_0_0j10
private theorem n3922_0_0j0 : SpanFeatureComponent (atomOwner ⟨3922,by decide⟩) 126 (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3922_0_0v (by simp) n3922_0_0t0
private theorem n3922_0_0j1 : SpanFeatureComponent (atomOwner ⟨3922,by decide⟩) 126 (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3922_0_0v (by simp) n3922_0_0t1
private theorem n3922_0_0j2 : SpanFeatureComponent (atomOwner ⟨3922,by decide⟩) 126 (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3922_0_0v (by simp) n3922_0_0t2
private theorem n3922_0_0j3 : SpanFeatureComponent (atomOwner ⟨3922,by decide⟩) 126 (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3922_0_0v (by simp) n3922_0_0t3
private theorem n3922_0_0j5 : SpanFeatureComponent (atomOwner ⟨3922,by decide⟩) 126 (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3922_0_0v (by simp) n3922_0_0t5
private theorem n3922_0_0j6 : SpanFeatureComponent (atomOwner ⟨3922,by decide⟩) 126 (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3922_0_0v (fun _ => activeSpan126) n3922_0_0t6
private theorem n3922_0_0j7 : SpanFeatureComponent (atomOwner ⟨3922,by decide⟩) 126 (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3922_0_0v (by simp) n3922_0_0t7
private theorem n3922_0_0j8 : SpanFeatureComponent (atomOwner ⟨3922,by decide⟩) 126 (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3922_0_0v (by simp) n3922_0_0t8
private theorem n3922_0_0j9 : SpanFeatureComponent (atomOwner ⟨3922,by decide⟩) 126 (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3922_0_0v (by simp) n3922_0_0t9
private theorem n3922_0_0j4 : SpanFeatureComponent (atomOwner ⟨3922,by decide⟩) 126 (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3922_valid endpointValue3923_valid endpointPass3922_4
private theorem n3922_0_0j10 : SpanFeatureComponent (atomOwner ⟨3922,by decide⟩) 126 (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3922_valid endpointValue3923_valid endpointPass3922_10
theorem atomReplay3922 : Numerics.SpanFeatureBounds (atomOwner ⟨3922,by decide⟩) (atomSpan ⟨3922,by decide⟩) (atomLeft ⟨3922,by decide⟩) (atomRight ⟨3922,by decide⟩) := by
  have hs : atomSpan ⟨3922,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3922,by decide⟩ = (⟨28662334199,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3922,by decide⟩ = (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3922_0_0j0
  · exact n3922_0_0j1
  · exact n3922_0_0j2
  · exact n3922_0_0j3
  · exact n3922_0_0j4
  · exact n3922_0_0j5
  · exact n3922_0_0j6
  · exact n3922_0_0j7
  · exact n3922_0_0j8
  · exact n3922_0_0j9
  · exact n3922_0_0j10
private theorem n3923_0_0j0 : SpanFeatureComponent (atomOwner ⟨3923,by decide⟩) 126 (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3923_0_0v (by simp) n3923_0_0t0
private theorem n3923_0_0j1 : SpanFeatureComponent (atomOwner ⟨3923,by decide⟩) 126 (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3923_0_0v (by simp) n3923_0_0t1
private theorem n3923_0_0j2 : SpanFeatureComponent (atomOwner ⟨3923,by decide⟩) 126 (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3923_0_0v (by simp) n3923_0_0t2
private theorem n3923_0_0j3 : SpanFeatureComponent (atomOwner ⟨3923,by decide⟩) 126 (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3923_0_0v (by simp) n3923_0_0t3
private theorem n3923_0_0j5 : SpanFeatureComponent (atomOwner ⟨3923,by decide⟩) 126 (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3923_0_0v (by simp) n3923_0_0t5
private theorem n3923_0_0j6 : SpanFeatureComponent (atomOwner ⟨3923,by decide⟩) 126 (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3923_0_0v (fun _ => activeSpan126) n3923_0_0t6
private theorem n3923_0_0j7 : SpanFeatureComponent (atomOwner ⟨3923,by decide⟩) 126 (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3923_0_0v (by simp) n3923_0_0t7
private theorem n3923_0_0j8 : SpanFeatureComponent (atomOwner ⟨3923,by decide⟩) 126 (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3923_0_0v (by simp) n3923_0_0t8
private theorem n3923_0_0j9 : SpanFeatureComponent (atomOwner ⟨3923,by decide⟩) 126 (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3923_0_0v (by simp) n3923_0_0t9
private theorem n3923_0_0j4 : SpanFeatureComponent (atomOwner ⟨3923,by decide⟩) 126 (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3923_valid endpointValue3924_valid endpointPass3923_4
private theorem n3923_0_0j10 : SpanFeatureComponent (atomOwner ⟨3923,by decide⟩) 126 (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3923_valid endpointValue3924_valid endpointPass3923_10
theorem atomReplay3923 : Numerics.SpanFeatureBounds (atomOwner ⟨3923,by decide⟩) (atomSpan ⟨3923,by decide⟩) (atomLeft ⟨3923,by decide⟩) (atomRight ⟨3923,by decide⟩) := by
  have hs : atomSpan ⟨3923,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3923,by decide⟩ = (⟨3582846827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3923,by decide⟩ = (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3923_0_0j0
  · exact n3923_0_0j1
  · exact n3923_0_0j2
  · exact n3923_0_0j3
  · exact n3923_0_0j4
  · exact n3923_0_0j5
  · exact n3923_0_0j6
  · exact n3923_0_0j7
  · exact n3923_0_0j8
  · exact n3923_0_0j9
  · exact n3923_0_0j10
private theorem n3924_0_0j0 : SpanFeatureComponent (atomOwner ⟨3924,by decide⟩) 126 (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) (⟨447869609,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3924_0_0v (by simp) n3924_0_0t0
private theorem n3924_0_0j1 : SpanFeatureComponent (atomOwner ⟨3924,by decide⟩) 126 (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) (⟨447869609,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3924_0_0v (by simp) n3924_0_0t1
private theorem n3924_0_0j2 : SpanFeatureComponent (atomOwner ⟨3924,by decide⟩) 126 (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) (⟨447869609,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3924_0_0v (by simp) n3924_0_0t2
private theorem n3924_0_0j3 : SpanFeatureComponent (atomOwner ⟨3924,by decide⟩) 126 (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) (⟨447869609,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3924_0_0v (by simp) n3924_0_0t3
private theorem n3924_0_0j5 : SpanFeatureComponent (atomOwner ⟨3924,by decide⟩) 126 (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) (⟨447869609,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3924_0_0v (by simp) n3924_0_0t5
private theorem n3924_0_0j6 : SpanFeatureComponent (atomOwner ⟨3924,by decide⟩) 126 (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) (⟨447869609,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3924_0_0v (fun _ => activeSpan126) n3924_0_0t6
private theorem n3924_0_0j7 : SpanFeatureComponent (atomOwner ⟨3924,by decide⟩) 126 (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) (⟨447869609,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3924_0_0v (by simp) n3924_0_0t7
private theorem n3924_0_0j8 : SpanFeatureComponent (atomOwner ⟨3924,by decide⟩) 126 (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) (⟨447869609,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3924_0_0v (by simp) n3924_0_0t8
private theorem n3924_0_0j9 : SpanFeatureComponent (atomOwner ⟨3924,by decide⟩) 126 (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) (⟨447869609,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3924_0_0v (by simp) n3924_0_0t9
private theorem n3924_0_0j4 : SpanFeatureComponent (atomOwner ⟨3924,by decide⟩) 126 (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) (⟨447869609,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3924_valid endpointValue3925_valid endpointPass3924_4
private theorem n3924_0_0j10 : SpanFeatureComponent (atomOwner ⟨3924,by decide⟩) 126 (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) (⟨447869609,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3924_valid endpointValue3925_valid endpointPass3924_10
theorem atomReplay3924 : Numerics.SpanFeatureBounds (atomOwner ⟨3924,by decide⟩) (atomSpan ⟨3924,by decide⟩) (atomLeft ⟨3924,by decide⟩) (atomRight ⟨3924,by decide⟩) := by
  have hs : atomSpan ⟨3924,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3924,by decide⟩ = (⟨1061600551,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3924,by decide⟩ = (⟨447869609,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3924_0_0j0
  · exact n3924_0_0j1
  · exact n3924_0_0j2
  · exact n3924_0_0j3
  · exact n3924_0_0j4
  · exact n3924_0_0j5
  · exact n3924_0_0j6
  · exact n3924_0_0j7
  · exact n3924_0_0j8
  · exact n3924_0_0j9
  · exact n3924_0_0j10
private theorem n3925_0_0j0 : SpanFeatureComponent (atomOwner ⟨3925,by decide⟩) 126 (⟨447869609,707788800,by decide,by decide⟩ : ℚ) (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3925_0_0v (by simp) n3925_0_0t0
private theorem n3925_0_0j1 : SpanFeatureComponent (atomOwner ⟨3925,by decide⟩) 126 (⟨447869609,707788800,by decide,by decide⟩ : ℚ) (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3925_0_0v (by simp) n3925_0_0t1
private theorem n3925_0_0j2 : SpanFeatureComponent (atomOwner ⟨3925,by decide⟩) 126 (⟨447869609,707788800,by decide,by decide⟩ : ℚ) (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3925_0_0v (by simp) n3925_0_0t2
private theorem n3925_0_0j3 : SpanFeatureComponent (atomOwner ⟨3925,by decide⟩) 126 (⟨447869609,707788800,by decide,by decide⟩ : ℚ) (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3925_0_0v (by simp) n3925_0_0t3
private theorem n3925_0_0j5 : SpanFeatureComponent (atomOwner ⟨3925,by decide⟩) 126 (⟨447869609,707788800,by decide,by decide⟩ : ℚ) (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3925_0_0v (by simp) n3925_0_0t5
private theorem n3925_0_0j6 : SpanFeatureComponent (atomOwner ⟨3925,by decide⟩) 126 (⟨447869609,707788800,by decide,by decide⟩ : ℚ) (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3925_0_0v (fun _ => activeSpan126) n3925_0_0t6
private theorem n3925_0_0j7 : SpanFeatureComponent (atomOwner ⟨3925,by decide⟩) 126 (⟨447869609,707788800,by decide,by decide⟩ : ℚ) (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3925_0_0v (by simp) n3925_0_0t7
private theorem n3925_0_0j8 : SpanFeatureComponent (atomOwner ⟨3925,by decide⟩) 126 (⟨447869609,707788800,by decide,by decide⟩ : ℚ) (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3925_0_0v (by simp) n3925_0_0t8
private theorem n3925_0_0j9 : SpanFeatureComponent (atomOwner ⟨3925,by decide⟩) 126 (⟨447869609,707788800,by decide,by decide⟩ : ℚ) (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3925_0_0v (by simp) n3925_0_0t9
private theorem n3925_0_0j4 : SpanFeatureComponent (atomOwner ⟨3925,by decide⟩) 126 (⟨447869609,707788800,by decide,by decide⟩ : ℚ) (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3925_valid endpointValue3926_valid endpointPass3925_4
private theorem n3925_0_0j10 : SpanFeatureComponent (atomOwner ⟨3925,by decide⟩) 126 (⟨447869609,707788800,by decide,by decide⟩ : ℚ) (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3925_valid endpointValue3926_valid endpointPass3925_10
theorem atomReplay3925 : Numerics.SpanFeatureBounds (atomOwner ⟨3925,by decide⟩) (atomSpan ⟨3925,by decide⟩) (atomLeft ⟨3925,by decide⟩) (atomRight ⟨3925,by decide⟩) := by
  have hs : atomSpan ⟨3925,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3925,by decide⟩ = (⟨447869609,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3925,by decide⟩ = (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3925_0_0j0
  · exact n3925_0_0j1
  · exact n3925_0_0j2
  · exact n3925_0_0j3
  · exact n3925_0_0j4
  · exact n3925_0_0j5
  · exact n3925_0_0j6
  · exact n3925_0_0j7
  · exact n3925_0_0j8
  · exact n3925_0_0j9
  · exact n3925_0_0j10
private theorem n3926_0_0j0 : SpanFeatureComponent (atomOwner ⟨3926,by decide⟩) 126 (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) (⟨132706179,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3926_0_0v (by simp) n3926_0_0t0
private theorem n3926_0_0j1 : SpanFeatureComponent (atomOwner ⟨3926,by decide⟩) 126 (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) (⟨132706179,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3926_0_0v (by simp) n3926_0_0t1
private theorem n3926_0_0j2 : SpanFeatureComponent (atomOwner ⟨3926,by decide⟩) 126 (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) (⟨132706179,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3926_0_0v (by simp) n3926_0_0t2
private theorem n3926_0_0j3 : SpanFeatureComponent (atomOwner ⟨3926,by decide⟩) 126 (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) (⟨132706179,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3926_0_0v (by simp) n3926_0_0t3
private theorem n3926_0_0j5 : SpanFeatureComponent (atomOwner ⟨3926,by decide⟩) 126 (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) (⟨132706179,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3926_0_0v (by simp) n3926_0_0t5
private theorem n3926_0_0j6 : SpanFeatureComponent (atomOwner ⟨3926,by decide⟩) 126 (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) (⟨132706179,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3926_0_0v (fun _ => activeSpan126) n3926_0_0t6
private theorem n3926_0_0j7 : SpanFeatureComponent (atomOwner ⟨3926,by decide⟩) 126 (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) (⟨132706179,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3926_0_0v (by simp) n3926_0_0t7
private theorem n3926_0_0j8 : SpanFeatureComponent (atomOwner ⟨3926,by decide⟩) 126 (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) (⟨132706179,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3926_0_0v (by simp) n3926_0_0t8
private theorem n3926_0_0j9 : SpanFeatureComponent (atomOwner ⟨3926,by decide⟩) 126 (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) (⟨132706179,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3926_0_0v (by simp) n3926_0_0t9
private theorem n3926_0_0j4 : SpanFeatureComponent (atomOwner ⟨3926,by decide⟩) 126 (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) (⟨132706179,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3926_valid endpointValue3927_valid endpointPass3926_4
private theorem n3926_0_0j10 : SpanFeatureComponent (atomOwner ⟨3926,by decide⟩) 126 (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) (⟨132706179,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3926_valid endpointValue3927_valid endpointPass3926_10
theorem atomReplay3926 : Numerics.SpanFeatureBounds (atomOwner ⟨3926,by decide⟩) (atomSpan ⟨3926,by decide⟩) (atomLeft ⟨3926,by decide⟩) (atomRight ⟨3926,by decide⟩) := by
  have hs : atomSpan ⟨3926,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3926,by decide⟩ = (⟨28664094907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3926,by decide⟩ = (⟨132706179,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3926_0_0j0
  · exact n3926_0_0j1
  · exact n3926_0_0j2
  · exact n3926_0_0j3
  · exact n3926_0_0j4
  · exact n3926_0_0j5
  · exact n3926_0_0j6
  · exact n3926_0_0j7
  · exact n3926_0_0j8
  · exact n3926_0_0j9
  · exact n3926_0_0j10
private theorem n3927_0_0j0 : SpanFeatureComponent (atomOwner ⟨3927,by decide⟩) 126 (⟨132706179,209715200,by decide,by decide⟩ : ℚ) (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3927_0_0v (by simp) n3927_0_0t0
private theorem n3927_0_0j1 : SpanFeatureComponent (atomOwner ⟨3927,by decide⟩) 126 (⟨132706179,209715200,by decide,by decide⟩ : ℚ) (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3927_0_0v (by simp) n3927_0_0t1
private theorem n3927_0_0j2 : SpanFeatureComponent (atomOwner ⟨3927,by decide⟩) 126 (⟨132706179,209715200,by decide,by decide⟩ : ℚ) (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3927_0_0v (by simp) n3927_0_0t2
private theorem n3927_0_0j3 : SpanFeatureComponent (atomOwner ⟨3927,by decide⟩) 126 (⟨132706179,209715200,by decide,by decide⟩ : ℚ) (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3927_0_0v (by simp) n3927_0_0t3
private theorem n3927_0_0j5 : SpanFeatureComponent (atomOwner ⟨3927,by decide⟩) 126 (⟨132706179,209715200,by decide,by decide⟩ : ℚ) (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3927_0_0v (by simp) n3927_0_0t5
private theorem n3927_0_0j6 : SpanFeatureComponent (atomOwner ⟨3927,by decide⟩) 126 (⟨132706179,209715200,by decide,by decide⟩ : ℚ) (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3927_0_0v (fun _ => activeSpan126) n3927_0_0t6
private theorem n3927_0_0j7 : SpanFeatureComponent (atomOwner ⟨3927,by decide⟩) 126 (⟨132706179,209715200,by decide,by decide⟩ : ℚ) (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3927_0_0v (by simp) n3927_0_0t7
private theorem n3927_0_0j8 : SpanFeatureComponent (atomOwner ⟨3927,by decide⟩) 126 (⟨132706179,209715200,by decide,by decide⟩ : ℚ) (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3927_0_0v (by simp) n3927_0_0t8
private theorem n3927_0_0j9 : SpanFeatureComponent (atomOwner ⟨3927,by decide⟩) 126 (⟨132706179,209715200,by decide,by decide⟩ : ℚ) (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3927_0_0v (by simp) n3927_0_0t9
private theorem n3927_0_0j4 : SpanFeatureComponent (atomOwner ⟨3927,by decide⟩) 126 (⟨132706179,209715200,by decide,by decide⟩ : ℚ) (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3927_valid endpointValue3928_valid endpointPass3927_4
private theorem n3927_0_0j10 : SpanFeatureComponent (atomOwner ⟨3927,by decide⟩) 126 (⟨132706179,209715200,by decide,by decide⟩ : ℚ) (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3927_valid endpointValue3928_valid endpointPass3927_10
theorem atomReplay3927 : Numerics.SpanFeatureBounds (atomOwner ⟨3927,by decide⟩) (atomSpan ⟨3927,by decide⟩) (atomLeft ⟨3927,by decide⟩) (atomRight ⟨3927,by decide⟩) := by
  have hs : atomSpan ⟨3927,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3927,by decide⟩ = (⟨132706179,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3927,by decide⟩ = (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3927_0_0j0
  · exact n3927_0_0j1
  · exact n3927_0_0j2
  · exact n3927_0_0j3
  · exact n3927_0_0j4
  · exact n3927_0_0j5
  · exact n3927_0_0j6
  · exact n3927_0_0j7
  · exact n3927_0_0j8
  · exact n3927_0_0j9
  · exact n3927_0_0j10
private theorem n3928_0_0j0 : SpanFeatureComponent (atomOwner ⟨3928,by decide⟩) 126 (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) (⟨874799,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3928_0_0v (by simp) n3928_0_0t0
private theorem n3928_0_0j1 : SpanFeatureComponent (atomOwner ⟨3928,by decide⟩) 126 (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) (⟨874799,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3928_0_0v (by simp) n3928_0_0t1
private theorem n3928_0_0j2 : SpanFeatureComponent (atomOwner ⟨3928,by decide⟩) 126 (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) (⟨874799,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3928_0_0v (by simp) n3928_0_0t2
private theorem n3928_0_0j3 : SpanFeatureComponent (atomOwner ⟨3928,by decide⟩) 126 (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) (⟨874799,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3928_0_0v (by simp) n3928_0_0t3
private theorem n3928_0_0j5 : SpanFeatureComponent (atomOwner ⟨3928,by decide⟩) 126 (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) (⟨874799,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3928_0_0v (by simp) n3928_0_0t5
private theorem n3928_0_0j6 : SpanFeatureComponent (atomOwner ⟨3928,by decide⟩) 126 (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) (⟨874799,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3928_0_0v (fun _ => activeSpan126) n3928_0_0t6
private theorem n3928_0_0j7 : SpanFeatureComponent (atomOwner ⟨3928,by decide⟩) 126 (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) (⟨874799,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3928_0_0v (by simp) n3928_0_0t7
private theorem n3928_0_0j8 : SpanFeatureComponent (atomOwner ⟨3928,by decide⟩) 126 (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) (⟨874799,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3928_0_0v (by simp) n3928_0_0t8
private theorem n3928_0_0j9 : SpanFeatureComponent (atomOwner ⟨3928,by decide⟩) 126 (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) (⟨874799,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3928_0_0v (by simp) n3928_0_0t9
private theorem n3928_0_0j4 : SpanFeatureComponent (atomOwner ⟨3928,by decide⟩) 126 (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) (⟨874799,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3928_valid endpointValue3929_valid endpointPass3928_4
private theorem n3928_0_0j10 : SpanFeatureComponent (atomOwner ⟨3928,by decide⟩) 126 (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) (⟨874799,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3928_valid endpointValue3929_valid endpointPass3928_10
theorem atomReplay3928 : Numerics.SpanFeatureBounds (atomOwner ⟨3928,by decide⟩) (atomSpan ⟨3928,by decide⟩) (atomLeft ⟨3928,by decide⟩) (atomRight ⟨3928,by decide⟩) := by
  have hs : atomSpan ⟨3928,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3928,by decide⟩ = (⟨28664974241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3928,by decide⟩ = (⟨874799,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3928_0_0j0
  · exact n3928_0_0j1
  · exact n3928_0_0j2
  · exact n3928_0_0j3
  · exact n3928_0_0j4
  · exact n3928_0_0j5
  · exact n3928_0_0j6
  · exact n3928_0_0j7
  · exact n3928_0_0j8
  · exact n3928_0_0j9
  · exact n3928_0_0j10
private theorem n3929_0_0j0 : SpanFeatureComponent (atomOwner ⟨3929,by decide⟩) 126 (⟨874799,1382400,by decide,by decide⟩ : ℚ) (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3929_0_0v (by simp) n3929_0_0t0
private theorem n3929_0_0j1 : SpanFeatureComponent (atomOwner ⟨3929,by decide⟩) 126 (⟨874799,1382400,by decide,by decide⟩ : ℚ) (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3929_0_0v (by simp) n3929_0_0t1
private theorem n3929_0_0j2 : SpanFeatureComponent (atomOwner ⟨3929,by decide⟩) 126 (⟨874799,1382400,by decide,by decide⟩ : ℚ) (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3929_0_0v (by simp) n3929_0_0t2
private theorem n3929_0_0j3 : SpanFeatureComponent (atomOwner ⟨3929,by decide⟩) 126 (⟨874799,1382400,by decide,by decide⟩ : ℚ) (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3929_0_0v (by simp) n3929_0_0t3
private theorem n3929_0_0j5 : SpanFeatureComponent (atomOwner ⟨3929,by decide⟩) 126 (⟨874799,1382400,by decide,by decide⟩ : ℚ) (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3929_0_0v (by simp) n3929_0_0t5
private theorem n3929_0_0j6 : SpanFeatureComponent (atomOwner ⟨3929,by decide⟩) 126 (⟨874799,1382400,by decide,by decide⟩ : ℚ) (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3929_0_0v (fun _ => activeSpan126) n3929_0_0t6
private theorem n3929_0_0j7 : SpanFeatureComponent (atomOwner ⟨3929,by decide⟩) 126 (⟨874799,1382400,by decide,by decide⟩ : ℚ) (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3929_0_0v (by simp) n3929_0_0t7
private theorem n3929_0_0j8 : SpanFeatureComponent (atomOwner ⟨3929,by decide⟩) 126 (⟨874799,1382400,by decide,by decide⟩ : ℚ) (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3929_0_0v (by simp) n3929_0_0t8
private theorem n3929_0_0j9 : SpanFeatureComponent (atomOwner ⟨3929,by decide⟩) 126 (⟨874799,1382400,by decide,by decide⟩ : ℚ) (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3929_0_0v (by simp) n3929_0_0t9
private theorem n3929_0_0j4 : SpanFeatureComponent (atomOwner ⟨3929,by decide⟩) 126 (⟨874799,1382400,by decide,by decide⟩ : ℚ) (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3929_valid endpointValue3930_valid endpointPass3929_4
private theorem n3929_0_0j10 : SpanFeatureComponent (atomOwner ⟨3929,by decide⟩) 126 (⟨874799,1382400,by decide,by decide⟩ : ℚ) (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3929_valid endpointValue3930_valid endpointPass3929_10
theorem atomReplay3929 : Numerics.SpanFeatureBounds (atomOwner ⟨3929,by decide⟩) (atomSpan ⟨3929,by decide⟩) (atomLeft ⟨3929,by decide⟩) (atomRight ⟨3929,by decide⟩) := by
  have hs : atomSpan ⟨3929,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3929,by decide⟩ = (⟨874799,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3929,by decide⟩ = (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3929_0_0j0
  · exact n3929_0_0j1
  · exact n3929_0_0j2
  · exact n3929_0_0j3
  · exact n3929_0_0j4
  · exact n3929_0_0j5
  · exact n3929_0_0j6
  · exact n3929_0_0j7
  · exact n3929_0_0j8
  · exact n3929_0_0j9
  · exact n3929_0_0j10
private theorem n3930_0_0j0 : SpanFeatureComponent (atomOwner ⟨3930,by decide⟩) 126 (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3930_0_0v (by simp) n3930_0_0t0
private theorem n3930_0_0j1 : SpanFeatureComponent (atomOwner ⟨3930,by decide⟩) 126 (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3930_0_0v (by simp) n3930_0_0t1
private theorem n3930_0_0j2 : SpanFeatureComponent (atomOwner ⟨3930,by decide⟩) 126 (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3930_0_0v (by simp) n3930_0_0t2
private theorem n3930_0_0j3 : SpanFeatureComponent (atomOwner ⟨3930,by decide⟩) 126 (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3930_0_0v (by simp) n3930_0_0t3
private theorem n3930_0_0j5 : SpanFeatureComponent (atomOwner ⟨3930,by decide⟩) 126 (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3930_0_0v (by simp) n3930_0_0t5
private theorem n3930_0_0j6 : SpanFeatureComponent (atomOwner ⟨3930,by decide⟩) 126 (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3930_0_0v (fun _ => activeSpan126) n3930_0_0t6
private theorem n3930_0_0j7 : SpanFeatureComponent (atomOwner ⟨3930,by decide⟩) 126 (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3930_0_0v (by simp) n3930_0_0t7
private theorem n3930_0_0j8 : SpanFeatureComponent (atomOwner ⟨3930,by decide⟩) 126 (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3930_0_0v (by simp) n3930_0_0t8
private theorem n3930_0_0j9 : SpanFeatureComponent (atomOwner ⟨3930,by decide⟩) 126 (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3930_0_0v (by simp) n3930_0_0t9
private theorem n3930_0_0j4 : SpanFeatureComponent (atomOwner ⟨3930,by decide⟩) 126 (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3930_valid endpointValue3931_valid endpointPass3930_4
private theorem n3930_0_0j10 : SpanFeatureComponent (atomOwner ⟨3930,by decide⟩) 126 (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3930_valid endpointValue3931_valid endpointPass3930_10
theorem atomReplay3930 : Numerics.SpanFeatureBounds (atomOwner ⟨3930,by decide⟩) (atomSpan ⟨3930,by decide⟩) (atomLeft ⟨3930,by decide⟩) (atomRight ⟨3930,by decide⟩) := by
  have hs : atomSpan ⟨3930,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3930,by decide⟩ = (⟨1061698253,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3930,by decide⟩ = (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3930_0_0j0
  · exact n3930_0_0j1
  · exact n3930_0_0j2
  · exact n3930_0_0j3
  · exact n3930_0_0j4
  · exact n3930_0_0j5
  · exact n3930_0_0j6
  · exact n3930_0_0j7
  · exact n3930_0_0j8
  · exact n3930_0_0j9
  · exact n3930_0_0j10
private theorem n3931_0_0j0 : SpanFeatureComponent (atomOwner ⟨3931,by decide⟩) 126 (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3931_0_0v (by simp) n3931_0_0t0
private theorem n3931_0_0j1 : SpanFeatureComponent (atomOwner ⟨3931,by decide⟩) 126 (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3931_0_0v (by simp) n3931_0_0t1
private theorem n3931_0_0j2 : SpanFeatureComponent (atomOwner ⟨3931,by decide⟩) 126 (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3931_0_0v (by simp) n3931_0_0t2
private theorem n3931_0_0j3 : SpanFeatureComponent (atomOwner ⟨3931,by decide⟩) 126 (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3931_0_0v (by simp) n3931_0_0t3
private theorem n3931_0_0j5 : SpanFeatureComponent (atomOwner ⟨3931,by decide⟩) 126 (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3931_0_0v (by simp) n3931_0_0t5
private theorem n3931_0_0j6 : SpanFeatureComponent (atomOwner ⟨3931,by decide⟩) 126 (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3931_0_0v (fun _ => activeSpan126) n3931_0_0t6
private theorem n3931_0_0j7 : SpanFeatureComponent (atomOwner ⟨3931,by decide⟩) 126 (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3931_0_0v (by simp) n3931_0_0t7
private theorem n3931_0_0j8 : SpanFeatureComponent (atomOwner ⟨3931,by decide⟩) 126 (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3931_0_0v (by simp) n3931_0_0t8
private theorem n3931_0_0j9 : SpanFeatureComponent (atomOwner ⟨3931,by decide⟩) 126 (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3931_0_0v (by simp) n3931_0_0t9
private theorem n3931_0_0j4 : SpanFeatureComponent (atomOwner ⟨3931,by decide⟩) 126 (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3931_valid endpointValue3932_valid endpointPass3931_4
private theorem n3931_0_0j10 : SpanFeatureComponent (atomOwner ⟨3931,by decide⟩) 126 (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3931_valid endpointValue3932_valid endpointPass3931_10
theorem atomReplay3931 : Numerics.SpanFeatureBounds (atomOwner ⟨3931,by decide⟩) (atomSpan ⟨3931,by decide⟩) (atomLeft ⟨3931,by decide⟩) (atomRight ⟨3931,by decide⟩) := by
  have hs : atomSpan ⟨3931,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3931,by decide⟩ = (⟨3583286479,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3931,by decide⟩ = (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3931_0_0j0
  · exact n3931_0_0j1
  · exact n3931_0_0j2
  · exact n3931_0_0j3
  · exact n3931_0_0j4
  · exact n3931_0_0j5
  · exact n3931_0_0j6
  · exact n3931_0_0j7
  · exact n3931_0_0j8
  · exact n3931_0_0j9
  · exact n3931_0_0j10
private theorem n3932_0_0j0 : SpanFeatureComponent (atomOwner ⟨3932,by decide⟩) 126 (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) (⟨16589797,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3932_0_0v (by simp) n3932_0_0t0
private theorem n3932_0_0j1 : SpanFeatureComponent (atomOwner ⟨3932,by decide⟩) 126 (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) (⟨16589797,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3932_0_0v (by simp) n3932_0_0t1
private theorem n3932_0_0j2 : SpanFeatureComponent (atomOwner ⟨3932,by decide⟩) 126 (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) (⟨16589797,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3932_0_0v (by simp) n3932_0_0t2
private theorem n3932_0_0j3 : SpanFeatureComponent (atomOwner ⟨3932,by decide⟩) 126 (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) (⟨16589797,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3932_0_0v (by simp) n3932_0_0t3
private theorem n3932_0_0j5 : SpanFeatureComponent (atomOwner ⟨3932,by decide⟩) 126 (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) (⟨16589797,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3932_0_0v (by simp) n3932_0_0t5
private theorem n3932_0_0j6 : SpanFeatureComponent (atomOwner ⟨3932,by decide⟩) 126 (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) (⟨16589797,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3932_0_0v (fun _ => activeSpan126) n3932_0_0t6
private theorem n3932_0_0j7 : SpanFeatureComponent (atomOwner ⟨3932,by decide⟩) 126 (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) (⟨16589797,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3932_0_0v (by simp) n3932_0_0t7
private theorem n3932_0_0j8 : SpanFeatureComponent (atomOwner ⟨3932,by decide⟩) 126 (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) (⟨16589797,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3932_0_0v (by simp) n3932_0_0t8
private theorem n3932_0_0j9 : SpanFeatureComponent (atomOwner ⟨3932,by decide⟩) 126 (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) (⟨16589797,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3932_0_0v (by simp) n3932_0_0t9
private theorem n3932_0_0j4 : SpanFeatureComponent (atomOwner ⟨3932,by decide⟩) 126 (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) (⟨16589797,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3932_valid endpointValue3933_valid endpointPass3932_4
private theorem n3932_0_0j10 : SpanFeatureComponent (atomOwner ⟨3932,by decide⟩) 126 (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) (⟨16589797,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3932_valid endpointValue3933_valid endpointPass3932_10
theorem atomReplay3932 : Numerics.SpanFeatureBounds (atomOwner ⟨3932,by decide⟩) (atomSpan ⟨3932,by decide⟩) (atomLeft ⟨3932,by decide⟩) (atomRight ⟨3932,by decide⟩) := by
  have hs : atomSpan ⟨3932,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3932,by decide⟩ = (⟨28666730629,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3932,by decide⟩ = (⟨16589797,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3932_0_0j0
  · exact n3932_0_0j1
  · exact n3932_0_0j2
  · exact n3932_0_0j3
  · exact n3932_0_0j4
  · exact n3932_0_0j5
  · exact n3932_0_0j6
  · exact n3932_0_0j7
  · exact n3932_0_0j8
  · exact n3932_0_0j9
  · exact n3932_0_0j10
private theorem n3933_0_0j0 : SpanFeatureComponent (atomOwner ⟨3933,by decide⟩) 126 (⟨16589797,26214400,by decide,by decide⟩ : ℚ) (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3933_0_0v (by simp) n3933_0_0t0
private theorem n3933_0_0j1 : SpanFeatureComponent (atomOwner ⟨3933,by decide⟩) 126 (⟨16589797,26214400,by decide,by decide⟩ : ℚ) (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3933_0_0v (by simp) n3933_0_0t1
private theorem n3933_0_0j2 : SpanFeatureComponent (atomOwner ⟨3933,by decide⟩) 126 (⟨16589797,26214400,by decide,by decide⟩ : ℚ) (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3933_0_0v (by simp) n3933_0_0t2
private theorem n3933_0_0j3 : SpanFeatureComponent (atomOwner ⟨3933,by decide⟩) 126 (⟨16589797,26214400,by decide,by decide⟩ : ℚ) (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3933_0_0v (by simp) n3933_0_0t3
private theorem n3933_0_0j5 : SpanFeatureComponent (atomOwner ⟨3933,by decide⟩) 126 (⟨16589797,26214400,by decide,by decide⟩ : ℚ) (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3933_0_0v (by simp) n3933_0_0t5
private theorem n3933_0_0j6 : SpanFeatureComponent (atomOwner ⟨3933,by decide⟩) 126 (⟨16589797,26214400,by decide,by decide⟩ : ℚ) (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3933_0_0v (fun _ => activeSpan126) n3933_0_0t6
private theorem n3933_0_0j7 : SpanFeatureComponent (atomOwner ⟨3933,by decide⟩) 126 (⟨16589797,26214400,by decide,by decide⟩ : ℚ) (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3933_0_0v (by simp) n3933_0_0t7
private theorem n3933_0_0j8 : SpanFeatureComponent (atomOwner ⟨3933,by decide⟩) 126 (⟨16589797,26214400,by decide,by decide⟩ : ℚ) (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3933_0_0v (by simp) n3933_0_0t8
private theorem n3933_0_0j9 : SpanFeatureComponent (atomOwner ⟨3933,by decide⟩) 126 (⟨16589797,26214400,by decide,by decide⟩ : ℚ) (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3933_0_0v (by simp) n3933_0_0t9
private theorem n3933_0_0j4 : SpanFeatureComponent (atomOwner ⟨3933,by decide⟩) 126 (⟨16589797,26214400,by decide,by decide⟩ : ℚ) (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3933_valid endpointValue3934_valid endpointPass3933_4
private theorem n3933_0_0j10 : SpanFeatureComponent (atomOwner ⟨3933,by decide⟩) 126 (⟨16589797,26214400,by decide,by decide⟩ : ℚ) (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3933_valid endpointValue3934_valid endpointPass3933_10
theorem atomReplay3933 : Numerics.SpanFeatureBounds (atomOwner ⟨3933,by decide⟩) (atomSpan ⟨3933,by decide⟩) (atomLeft ⟨3933,by decide⟩) (atomRight ⟨3933,by decide⟩) := by
  have hs : atomSpan ⟨3933,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3933,by decide⟩ = (⟨16589797,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3933,by decide⟩ = (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3933_0_0j0
  · exact n3933_0_0j1
  · exact n3933_0_0j2
  · exact n3933_0_0j3
  · exact n3933_0_0j4
  · exact n3933_0_0j5
  · exact n3933_0_0j6
  · exact n3933_0_0j7
  · exact n3933_0_0j8
  · exact n3933_0_0j9
  · exact n3933_0_0j10
private theorem n3934_0_0j0 : SpanFeatureComponent (atomOwner ⟨3934,by decide⟩) 126 (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3934_0_0v (by simp) n3934_0_0t0
private theorem n3934_0_0j1 : SpanFeatureComponent (atomOwner ⟨3934,by decide⟩) 126 (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3934_0_0v (by simp) n3934_0_0t1
private theorem n3934_0_0j2 : SpanFeatureComponent (atomOwner ⟨3934,by decide⟩) 126 (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3934_0_0v (by simp) n3934_0_0t2
private theorem n3934_0_0j3 : SpanFeatureComponent (atomOwner ⟨3934,by decide⟩) 126 (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3934_0_0v (by simp) n3934_0_0t3
private theorem n3934_0_0j5 : SpanFeatureComponent (atomOwner ⟨3934,by decide⟩) 126 (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3934_0_0v (by simp) n3934_0_0t5
private theorem n3934_0_0j6 : SpanFeatureComponent (atomOwner ⟨3934,by decide⟩) 126 (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3934_0_0v (fun _ => activeSpan126) n3934_0_0t6
private theorem n3934_0_0j7 : SpanFeatureComponent (atomOwner ⟨3934,by decide⟩) 126 (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3934_0_0v (by simp) n3934_0_0t7
private theorem n3934_0_0j8 : SpanFeatureComponent (atomOwner ⟨3934,by decide⟩) 126 (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3934_0_0v (by simp) n3934_0_0t8
private theorem n3934_0_0j9 : SpanFeatureComponent (atomOwner ⟨3934,by decide⟩) 126 (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3934_0_0v (by simp) n3934_0_0t9
private theorem n3934_0_0j4 : SpanFeatureComponent (atomOwner ⟨3934,by decide⟩) 126 (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3934_valid endpointValue3935_valid endpointPass3934_4
private theorem n3934_0_0j10 : SpanFeatureComponent (atomOwner ⟨3934,by decide⟩) 126 (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3934_valid endpointValue3935_valid endpointPass3934_10
theorem atomReplay3934 : Numerics.SpanFeatureBounds (atomOwner ⟨3934,by decide⟩) (atomSpan ⟨3934,by decide⟩) (atomLeft ⟨3934,by decide⟩) (atomRight ⟨3934,by decide⟩) := by
  have hs : atomSpan ⟨3934,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3934,by decide⟩ = (⟨28667607587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3934,by decide⟩ = (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3934_0_0j0
  · exact n3934_0_0j1
  · exact n3934_0_0j2
  · exact n3934_0_0j3
  · exact n3934_0_0j4
  · exact n3934_0_0j5
  · exact n3934_0_0j6
  · exact n3934_0_0j7
  · exact n3934_0_0j8
  · exact n3934_0_0j9
  · exact n3934_0_0j10
private theorem n3935_0_0j0 : SpanFeatureComponent (atomOwner ⟨3935,by decide⟩) 126 (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3935_0_0v (by simp) n3935_0_0t0
private theorem n3935_0_0j1 : SpanFeatureComponent (atomOwner ⟨3935,by decide⟩) 126 (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3935_0_0v (by simp) n3935_0_0t1
private theorem n3935_0_0j2 : SpanFeatureComponent (atomOwner ⟨3935,by decide⟩) 126 (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3935_0_0v (by simp) n3935_0_0t2
private theorem n3935_0_0j3 : SpanFeatureComponent (atomOwner ⟨3935,by decide⟩) 126 (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3935_0_0v (by simp) n3935_0_0t3
private theorem n3935_0_0j5 : SpanFeatureComponent (atomOwner ⟨3935,by decide⟩) 126 (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3935_0_0v (by simp) n3935_0_0t5
private theorem n3935_0_0j6 : SpanFeatureComponent (atomOwner ⟨3935,by decide⟩) 126 (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3935_0_0v (fun _ => activeSpan126) n3935_0_0t6
private theorem n3935_0_0j7 : SpanFeatureComponent (atomOwner ⟨3935,by decide⟩) 126 (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3935_0_0v (by simp) n3935_0_0t7
private theorem n3935_0_0j8 : SpanFeatureComponent (atomOwner ⟨3935,by decide⟩) 126 (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3935_0_0v (by simp) n3935_0_0t8
private theorem n3935_0_0j9 : SpanFeatureComponent (atomOwner ⟨3935,by decide⟩) 126 (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3935_0_0v (by simp) n3935_0_0t9
private theorem n3935_0_0j4 : SpanFeatureComponent (atomOwner ⟨3935,by decide⟩) 126 (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3935_valid endpointValue3936_valid endpointPass3935_4
private theorem n3935_0_0j10 : SpanFeatureComponent (atomOwner ⟨3935,by decide⟩) 126 (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3935_valid endpointValue3936_valid endpointPass3935_10
theorem atomReplay3935 : Numerics.SpanFeatureBounds (atomOwner ⟨3935,by decide⟩) (atomSpan ⟨3935,by decide⟩) (atomLeft ⟨3935,by decide⟩) (atomRight ⟨3935,by decide⟩) := by
  have hs : atomSpan ⟨3935,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3935,by decide⟩ = (⟨3583505717,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3935,by decide⟩ = (⟨1061795691,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3935_0_0j0
  · exact n3935_0_0j1
  · exact n3935_0_0j2
  · exact n3935_0_0j3
  · exact n3935_0_0j4
  · exact n3935_0_0j5
  · exact n3935_0_0j6
  · exact n3935_0_0j7
  · exact n3935_0_0j8
  · exact n3935_0_0j9
  · exact n3935_0_0j10

theorem replayPart122 : CoversIndices AtomReplayed 3904 3936 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3904 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3904
  · intro h
    exact atomReplay3905
  · intro h
    exact atomReplay3906
  · intro h
    exact atomReplay3907
  · intro h
    exact atomReplay3908
  · intro h
    exact atomReplay3909
  · intro h
    exact atomReplay3910
  · intro h
    exact atomReplay3911
  · intro h
    exact atomReplay3912
  · intro h
    exact atomReplay3913
  · intro h
    exact atomReplay3914
  · intro h
    exact atomReplay3915
  · intro h
    exact atomReplay3916
  · intro h
    exact atomReplay3917
  · intro h
    exact atomReplay3918
  · intro h
    exact atomReplay3919
  · intro h
    exact atomReplay3920
  · intro h
    exact atomReplay3921
  · intro h
    exact atomReplay3922
  · intro h
    exact atomReplay3923
  · intro h
    exact atomReplay3924
  · intro h
    exact atomReplay3925
  · intro h
    exact atomReplay3926
  · intro h
    exact atomReplay3927
  · intro h
    exact atomReplay3928
  · intro h
    exact atomReplay3929
  · intro h
    exact atomReplay3930
  · intro h
    exact atomReplay3931
  · intro h
    exact atomReplay3932
  · intro h
    exact atomReplay3933
  · intro h
    exact atomReplay3934
  · intro h
    exact atomReplay3935
end Frankl.CertificateFeature
