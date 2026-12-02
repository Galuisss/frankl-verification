import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part309
import Frankl.CertificateFeatureReplay.Part307
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9888_0_0j0 : SpanFeatureComponent (atomOwner ⟨9888,by decide⟩) 136 (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) (⟨482238559,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9888_0_0v (by simp) n9888_0_0t0
private theorem n9888_0_0j1 : SpanFeatureComponent (atomOwner ⟨9888,by decide⟩) 136 (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) (⟨482238559,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9888_0_0v (by simp) n9888_0_0t1
private theorem n9888_0_0j2 : SpanFeatureComponent (atomOwner ⟨9888,by decide⟩) 136 (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) (⟨482238559,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9888_0_0v (by simp) n9888_0_0t2
private theorem n9888_0_0j3 : SpanFeatureComponent (atomOwner ⟨9888,by decide⟩) 136 (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) (⟨482238559,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9888_0_0v (by simp) n9888_0_0t3
private theorem n9888_0_0j5 : SpanFeatureComponent (atomOwner ⟨9888,by decide⟩) 136 (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) (⟨482238559,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9888_0_0v (by simp) n9888_0_0t5
private theorem n9888_0_0j6 : SpanFeatureComponent (atomOwner ⟨9888,by decide⟩) 136 (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) (⟨482238559,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9888_0_0v (fun _ => activeSpan136) n9888_0_0t6
private theorem n9888_0_0j7 : SpanFeatureComponent (atomOwner ⟨9888,by decide⟩) 136 (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) (⟨482238559,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9888_0_0v (by simp) n9888_0_0t7
private theorem n9888_0_0j8 : SpanFeatureComponent (atomOwner ⟨9888,by decide⟩) 136 (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) (⟨482238559,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9888_0_0v (by simp) n9888_0_0t8
private theorem n9888_0_0j9 : SpanFeatureComponent (atomOwner ⟨9888,by decide⟩) 136 (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) (⟨482238559,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9888_0_0v (by simp) n9888_0_0t9
private theorem n9888_0_0j4 : SpanFeatureComponent (atomOwner ⟨9888,by decide⟩) 136 (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) (⟨482238559,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9888_valid endpointValue9889_valid endpointPass9888_4
private theorem n9888_0_0j10 : SpanFeatureComponent (atomOwner ⟨9888,by decide⟩) 136 (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) (⟨482238559,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9888_valid endpointValue9889_valid endpointPass9888_10
theorem atomReplay9888 : Numerics.SpanFeatureBounds (atomOwner ⟨9888,by decide⟩) (atomSpan ⟨9888,by decide⟩) (atomLeft ⟨9888,by decide⟩) (atomRight ⟨9888,by decide⟩) := by
  have hs : atomSpan ⟨9888,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9888,by decide⟩ = (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9888,by decide⟩ = (⟨482238559,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9888_0_0j0
  · exact n9888_0_0j1
  · exact n9888_0_0j2
  · exact n9888_0_0j3
  · exact n9888_0_0j4
  · exact n9888_0_0j5
  · exact n9888_0_0j6
  · exact n9888_0_0j7
  · exact n9888_0_0j8
  · exact n9888_0_0j9
  · exact n9888_0_0j10
private theorem n9889_0_0j0 : SpanFeatureComponent (atomOwner ⟨9889,by decide⟩) 136 (⟨482238559,707788800,by decide,by decide⟩ : ℚ) (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9889_0_0v (by simp) n9889_0_0t0
private theorem n9889_0_0j1 : SpanFeatureComponent (atomOwner ⟨9889,by decide⟩) 136 (⟨482238559,707788800,by decide,by decide⟩ : ℚ) (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9889_0_0v (by simp) n9889_0_0t1
private theorem n9889_0_0j2 : SpanFeatureComponent (atomOwner ⟨9889,by decide⟩) 136 (⟨482238559,707788800,by decide,by decide⟩ : ℚ) (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9889_0_0v (by simp) n9889_0_0t2
private theorem n9889_0_0j3 : SpanFeatureComponent (atomOwner ⟨9889,by decide⟩) 136 (⟨482238559,707788800,by decide,by decide⟩ : ℚ) (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9889_0_0v (by simp) n9889_0_0t3
private theorem n9889_0_0j5 : SpanFeatureComponent (atomOwner ⟨9889,by decide⟩) 136 (⟨482238559,707788800,by decide,by decide⟩ : ℚ) (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9889_0_0v (by simp) n9889_0_0t5
private theorem n9889_0_0j6 : SpanFeatureComponent (atomOwner ⟨9889,by decide⟩) 136 (⟨482238559,707788800,by decide,by decide⟩ : ℚ) (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9889_0_0v (fun _ => activeSpan136) n9889_0_0t6
private theorem n9889_0_0j7 : SpanFeatureComponent (atomOwner ⟨9889,by decide⟩) 136 (⟨482238559,707788800,by decide,by decide⟩ : ℚ) (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9889_0_0v (by simp) n9889_0_0t7
private theorem n9889_0_0j8 : SpanFeatureComponent (atomOwner ⟨9889,by decide⟩) 136 (⟨482238559,707788800,by decide,by decide⟩ : ℚ) (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9889_0_0v (by simp) n9889_0_0t8
private theorem n9889_0_0j9 : SpanFeatureComponent (atomOwner ⟨9889,by decide⟩) 136 (⟨482238559,707788800,by decide,by decide⟩ : ℚ) (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9889_0_0v (by simp) n9889_0_0t9
private theorem n9889_0_0j4 : SpanFeatureComponent (atomOwner ⟨9889,by decide⟩) 136 (⟨482238559,707788800,by decide,by decide⟩ : ℚ) (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9889_valid endpointValue9890_valid endpointPass9889_4
private theorem n9889_0_0j10 : SpanFeatureComponent (atomOwner ⟨9889,by decide⟩) 136 (⟨482238559,707788800,by decide,by decide⟩ : ℚ) (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9889_valid endpointValue9890_valid endpointPass9889_10
theorem atomReplay9889 : Numerics.SpanFeatureBounds (atomOwner ⟨9889,by decide⟩) (atomSpan ⟨9889,by decide⟩) (atomLeft ⟨9889,by decide⟩) (atomRight ⟨9889,by decide⟩) := by
  have hs : atomSpan ⟨9889,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9889,by decide⟩ = (⟨482238559,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9889,by decide⟩ = (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9889_0_0j0
  · exact n9889_0_0j1
  · exact n9889_0_0j2
  · exact n9889_0_0j3
  · exact n9889_0_0j4
  · exact n9889_0_0j5
  · exact n9889_0_0j6
  · exact n9889_0_0j7
  · exact n9889_0_0j8
  · exact n9889_0_0j9
  · exact n9889_0_0j10
private theorem n9890_0_0j0 : SpanFeatureComponent (atomOwner ⟨9890,by decide⟩) 136 (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9890_0_0v (by simp) n9890_0_0t0
private theorem n9890_0_0j1 : SpanFeatureComponent (atomOwner ⟨9890,by decide⟩) 136 (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9890_0_0v (by simp) n9890_0_0t1
private theorem n9890_0_0j2 : SpanFeatureComponent (atomOwner ⟨9890,by decide⟩) 136 (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9890_0_0v (by simp) n9890_0_0t2
private theorem n9890_0_0j3 : SpanFeatureComponent (atomOwner ⟨9890,by decide⟩) 136 (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9890_0_0v (by simp) n9890_0_0t3
private theorem n9890_0_0j5 : SpanFeatureComponent (atomOwner ⟨9890,by decide⟩) 136 (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9890_0_0v (by simp) n9890_0_0t5
private theorem n9890_0_0j6 : SpanFeatureComponent (atomOwner ⟨9890,by decide⟩) 136 (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9890_0_0v (fun _ => activeSpan136) n9890_0_0t6
private theorem n9890_0_0j7 : SpanFeatureComponent (atomOwner ⟨9890,by decide⟩) 136 (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9890_0_0v (by simp) n9890_0_0t7
private theorem n9890_0_0j8 : SpanFeatureComponent (atomOwner ⟨9890,by decide⟩) 136 (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9890_0_0v (by simp) n9890_0_0t8
private theorem n9890_0_0j9 : SpanFeatureComponent (atomOwner ⟨9890,by decide⟩) 136 (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9890_0_0v (by simp) n9890_0_0t9
private theorem n9890_0_0j4 : SpanFeatureComponent (atomOwner ⟨9890,by decide⟩) 136 (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9890_valid endpointValue9891_valid endpointPass9890_4
private theorem n9890_0_0j10 : SpanFeatureComponent (atomOwner ⟨9890,by decide⟩) 136 (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9890_valid endpointValue9891_valid endpointPass9890_10
theorem atomReplay9890 : Numerics.SpanFeatureBounds (atomOwner ⟨9890,by decide⟩) (atomSpan ⟨9890,by decide⟩) (atomLeft ⟨9890,by decide⟩) (atomRight ⟨9890,by decide⟩) := by
  have hs : atomSpan ⟨9890,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9890,by decide⟩ = (⟨1143098681,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9890,by decide⟩ = (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9890_0_0j0
  · exact n9890_0_0j1
  · exact n9890_0_0j2
  · exact n9890_0_0j3
  · exact n9890_0_0j4
  · exact n9890_0_0j5
  · exact n9890_0_0j6
  · exact n9890_0_0j7
  · exact n9890_0_0j8
  · exact n9890_0_0j9
  · exact n9890_0_0j10
private theorem n9891_0_0j0 : SpanFeatureComponent (atomOwner ⟨9891,by decide⟩) 136 (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9891_0_0v (by simp) n9891_0_0t0
private theorem n9891_0_0j1 : SpanFeatureComponent (atomOwner ⟨9891,by decide⟩) 136 (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9891_0_0v (by simp) n9891_0_0t1
private theorem n9891_0_0j2 : SpanFeatureComponent (atomOwner ⟨9891,by decide⟩) 136 (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9891_0_0v (by simp) n9891_0_0t2
private theorem n9891_0_0j3 : SpanFeatureComponent (atomOwner ⟨9891,by decide⟩) 136 (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9891_0_0v (by simp) n9891_0_0t3
private theorem n9891_0_0j5 : SpanFeatureComponent (atomOwner ⟨9891,by decide⟩) 136 (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9891_0_0v (by simp) n9891_0_0t5
private theorem n9891_0_0j6 : SpanFeatureComponent (atomOwner ⟨9891,by decide⟩) 136 (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9891_0_0v (fun _ => activeSpan136) n9891_0_0t6
private theorem n9891_0_0j7 : SpanFeatureComponent (atomOwner ⟨9891,by decide⟩) 136 (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9891_0_0v (by simp) n9891_0_0t7
private theorem n9891_0_0j8 : SpanFeatureComponent (atomOwner ⟨9891,by decide⟩) 136 (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9891_0_0v (by simp) n9891_0_0t8
private theorem n9891_0_0j9 : SpanFeatureComponent (atomOwner ⟨9891,by decide⟩) 136 (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9891_0_0v (by simp) n9891_0_0t9
private theorem n9891_0_0j4 : SpanFeatureComponent (atomOwner ⟨9891,by decide⟩) 136 (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9891_valid endpointValue9892_valid endpointPass9891_4
private theorem n9891_0_0j10 : SpanFeatureComponent (atomOwner ⟨9891,by decide⟩) 136 (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9891_valid endpointValue9892_valid endpointPass9891_10
theorem atomReplay9891 : Numerics.SpanFeatureBounds (atomOwner ⟨9891,by decide⟩) (atomSpan ⟨9891,by decide⟩) (atomLeft ⟨9891,by decide⟩) (atomRight ⟨9891,by decide⟩) := by
  have hs : atomSpan ⟨9891,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9891,by decide⟩ = (⟨3858007717,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9891,by decide⟩ = (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9891_0_0j0
  · exact n9891_0_0j1
  · exact n9891_0_0j2
  · exact n9891_0_0j3
  · exact n9891_0_0j4
  · exact n9891_0_0j5
  · exact n9891_0_0j6
  · exact n9891_0_0j7
  · exact n9891_0_0j8
  · exact n9891_0_0j9
  · exact n9891_0_0j10
private theorem n9892_0_0j0 : SpanFeatureComponent (atomOwner ⟨9892,by decide⟩) 136 (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) (⟨2232701,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9892_0_0v (by simp) n9892_0_0t0
private theorem n9892_0_0j1 : SpanFeatureComponent (atomOwner ⟨9892,by decide⟩) 136 (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) (⟨2232701,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9892_0_0v (by simp) n9892_0_0t1
private theorem n9892_0_0j2 : SpanFeatureComponent (atomOwner ⟨9892,by decide⟩) 136 (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) (⟨2232701,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9892_0_0v (by simp) n9892_0_0t2
private theorem n9892_0_0j3 : SpanFeatureComponent (atomOwner ⟨9892,by decide⟩) 136 (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) (⟨2232701,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9892_0_0v (by simp) n9892_0_0t3
private theorem n9892_0_0j5 : SpanFeatureComponent (atomOwner ⟨9892,by decide⟩) 136 (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) (⟨2232701,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9892_0_0v (by simp) n9892_0_0t5
private theorem n9892_0_0j6 : SpanFeatureComponent (atomOwner ⟨9892,by decide⟩) 136 (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) (⟨2232701,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9892_0_0v (fun _ => activeSpan136) n9892_0_0t6
private theorem n9892_0_0j7 : SpanFeatureComponent (atomOwner ⟨9892,by decide⟩) 136 (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) (⟨2232701,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9892_0_0v (by simp) n9892_0_0t7
private theorem n9892_0_0j8 : SpanFeatureComponent (atomOwner ⟨9892,by decide⟩) 136 (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) (⟨2232701,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9892_0_0v (by simp) n9892_0_0t8
private theorem n9892_0_0j9 : SpanFeatureComponent (atomOwner ⟨9892,by decide⟩) 136 (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) (⟨2232701,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9892_0_0v (by simp) n9892_0_0t9
private theorem n9892_0_0j4 : SpanFeatureComponent (atomOwner ⟨9892,by decide⟩) 136 (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) (⟨2232701,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9892_valid endpointValue9893_valid endpointPass9892_4
private theorem n9892_0_0j10 : SpanFeatureComponent (atomOwner ⟨9892,by decide⟩) 136 (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) (⟨2232701,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9892_valid endpointValue9893_valid endpointPass9892_10
theorem atomReplay9892 : Numerics.SpanFeatureBounds (atomOwner ⟨9892,by decide⟩) (atomSpan ⟨9892,by decide⟩) (atomLeft ⟨9892,by decide⟩) (atomRight ⟨9892,by decide⟩) := by
  have hs : atomSpan ⟨9892,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9892,by decide⟩ = (⟨30864459817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9892,by decide⟩ = (⟨2232701,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9892_0_0j0
  · exact n9892_0_0j1
  · exact n9892_0_0j2
  · exact n9892_0_0j3
  · exact n9892_0_0j4
  · exact n9892_0_0j5
  · exact n9892_0_0j6
  · exact n9892_0_0j7
  · exact n9892_0_0j8
  · exact n9892_0_0j9
  · exact n9892_0_0j10
private theorem n9893_0_0j0 : SpanFeatureComponent (atomOwner ⟨9893,by decide⟩) 136 (⟨2232701,3276800,by decide,by decide⟩ : ℚ) (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9893_0_0v (by simp) n9893_0_0t0
private theorem n9893_0_0j1 : SpanFeatureComponent (atomOwner ⟨9893,by decide⟩) 136 (⟨2232701,3276800,by decide,by decide⟩ : ℚ) (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9893_0_0v (by simp) n9893_0_0t1
private theorem n9893_0_0j2 : SpanFeatureComponent (atomOwner ⟨9893,by decide⟩) 136 (⟨2232701,3276800,by decide,by decide⟩ : ℚ) (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9893_0_0v (by simp) n9893_0_0t2
private theorem n9893_0_0j3 : SpanFeatureComponent (atomOwner ⟨9893,by decide⟩) 136 (⟨2232701,3276800,by decide,by decide⟩ : ℚ) (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9893_0_0v (by simp) n9893_0_0t3
private theorem n9893_0_0j5 : SpanFeatureComponent (atomOwner ⟨9893,by decide⟩) 136 (⟨2232701,3276800,by decide,by decide⟩ : ℚ) (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9893_0_0v (by simp) n9893_0_0t5
private theorem n9893_0_0j6 : SpanFeatureComponent (atomOwner ⟨9893,by decide⟩) 136 (⟨2232701,3276800,by decide,by decide⟩ : ℚ) (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9893_0_0v (fun _ => activeSpan136) n9893_0_0t6
private theorem n9893_0_0j7 : SpanFeatureComponent (atomOwner ⟨9893,by decide⟩) 136 (⟨2232701,3276800,by decide,by decide⟩ : ℚ) (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9893_0_0v (by simp) n9893_0_0t7
private theorem n9893_0_0j8 : SpanFeatureComponent (atomOwner ⟨9893,by decide⟩) 136 (⟨2232701,3276800,by decide,by decide⟩ : ℚ) (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9893_0_0v (by simp) n9893_0_0t8
private theorem n9893_0_0j9 : SpanFeatureComponent (atomOwner ⟨9893,by decide⟩) 136 (⟨2232701,3276800,by decide,by decide⟩ : ℚ) (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9893_0_0v (by simp) n9893_0_0t9
private theorem n9893_0_0j4 : SpanFeatureComponent (atomOwner ⟨9893,by decide⟩) 136 (⟨2232701,3276800,by decide,by decide⟩ : ℚ) (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9893_valid endpointValue9894_valid endpointPass9893_4
private theorem n9893_0_0j10 : SpanFeatureComponent (atomOwner ⟨9893,by decide⟩) 136 (⟨2232701,3276800,by decide,by decide⟩ : ℚ) (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9893_valid endpointValue9894_valid endpointPass9893_10
theorem atomReplay9893 : Numerics.SpanFeatureBounds (atomOwner ⟨9893,by decide⟩) (atomSpan ⟨9893,by decide⟩) (atomLeft ⟨9893,by decide⟩) (atomRight ⟨9893,by decide⟩) := by
  have hs : atomSpan ⟨9893,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9893,by decide⟩ = (⟨2232701,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9893,by decide⟩ = (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9893_0_0j0
  · exact n9893_0_0j1
  · exact n9893_0_0j2
  · exact n9893_0_0j3
  · exact n9893_0_0j4
  · exact n9893_0_0j5
  · exact n9893_0_0j6
  · exact n9893_0_0j7
  · exact n9893_0_0j8
  · exact n9893_0_0j9
  · exact n9893_0_0j10
private theorem n9894_0_0j0 : SpanFeatureComponent (atomOwner ⟨9894,by decide⟩) 136 (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9894_0_0v (by simp) n9894_0_0t0
private theorem n9894_0_0j1 : SpanFeatureComponent (atomOwner ⟨9894,by decide⟩) 136 (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9894_0_0v (by simp) n9894_0_0t1
private theorem n9894_0_0j2 : SpanFeatureComponent (atomOwner ⟨9894,by decide⟩) 136 (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9894_0_0v (by simp) n9894_0_0t2
private theorem n9894_0_0j3 : SpanFeatureComponent (atomOwner ⟨9894,by decide⟩) 136 (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9894_0_0v (by simp) n9894_0_0t3
private theorem n9894_0_0j5 : SpanFeatureComponent (atomOwner ⟨9894,by decide⟩) 136 (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9894_0_0v (by simp) n9894_0_0t5
private theorem n9894_0_0j6 : SpanFeatureComponent (atomOwner ⟨9894,by decide⟩) 136 (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9894_0_0v (fun _ => activeSpan136) n9894_0_0t6
private theorem n9894_0_0j7 : SpanFeatureComponent (atomOwner ⟨9894,by decide⟩) 136 (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9894_0_0v (by simp) n9894_0_0t7
private theorem n9894_0_0j8 : SpanFeatureComponent (atomOwner ⟨9894,by decide⟩) 136 (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9894_0_0v (by simp) n9894_0_0t8
private theorem n9894_0_0j9 : SpanFeatureComponent (atomOwner ⟨9894,by decide⟩) 136 (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9894_0_0v (by simp) n9894_0_0t9
private theorem n9894_0_0j4 : SpanFeatureComponent (atomOwner ⟨9894,by decide⟩) 136 (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9894_valid endpointValue9895_valid endpointPass9894_4
private theorem n9894_0_0j10 : SpanFeatureComponent (atomOwner ⟨9894,by decide⟩) 136 (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9894_valid endpointValue9895_valid endpointPass9894_10
theorem atomReplay9894 : Numerics.SpanFeatureBounds (atomOwner ⟨9894,by decide⟩) (atomSpan ⟨9894,by decide⟩) (atomLeft ⟨9894,by decide⟩) (atomRight ⟨9894,by decide⟩) := by
  have hs : atomSpan ⟨9894,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9894,by decide⟩ = (⟨30865258151,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9894,by decide⟩ = (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9894_0_0j0
  · exact n9894_0_0j1
  · exact n9894_0_0j2
  · exact n9894_0_0j3
  · exact n9894_0_0j4
  · exact n9894_0_0j5
  · exact n9894_0_0j6
  · exact n9894_0_0j7
  · exact n9894_0_0j8
  · exact n9894_0_0j9
  · exact n9894_0_0j10
private theorem n9895_0_0j0 : SpanFeatureComponent (atomOwner ⟨9895,by decide⟩) 136 (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9895_0_0v (by simp) n9895_0_0t0
private theorem n9895_0_0j1 : SpanFeatureComponent (atomOwner ⟨9895,by decide⟩) 136 (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9895_0_0v (by simp) n9895_0_0t1
private theorem n9895_0_0j2 : SpanFeatureComponent (atomOwner ⟨9895,by decide⟩) 136 (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9895_0_0v (by simp) n9895_0_0t2
private theorem n9895_0_0j3 : SpanFeatureComponent (atomOwner ⟨9895,by decide⟩) 136 (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9895_0_0v (by simp) n9895_0_0t3
private theorem n9895_0_0j5 : SpanFeatureComponent (atomOwner ⟨9895,by decide⟩) 136 (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9895_0_0v (by simp) n9895_0_0t5
private theorem n9895_0_0j6 : SpanFeatureComponent (atomOwner ⟨9895,by decide⟩) 136 (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9895_0_0v (fun _ => activeSpan136) n9895_0_0t6
private theorem n9895_0_0j7 : SpanFeatureComponent (atomOwner ⟨9895,by decide⟩) 136 (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9895_0_0v (by simp) n9895_0_0t7
private theorem n9895_0_0j8 : SpanFeatureComponent (atomOwner ⟨9895,by decide⟩) 136 (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9895_0_0v (by simp) n9895_0_0t8
private theorem n9895_0_0j9 : SpanFeatureComponent (atomOwner ⟨9895,by decide⟩) 136 (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9895_0_0v (by simp) n9895_0_0t9
private theorem n9895_0_0j4 : SpanFeatureComponent (atomOwner ⟨9895,by decide⟩) 136 (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9895_valid endpointValue9896_valid endpointPass9895_4
private theorem n9895_0_0j10 : SpanFeatureComponent (atomOwner ⟨9895,by decide⟩) 136 (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9895_valid endpointValue9896_valid endpointPass9895_10
theorem atomReplay9895 : Numerics.SpanFeatureBounds (atomOwner ⟨9895,by decide⟩) (atomSpan ⟨9895,by decide⟩) (atomLeft ⟨9895,by decide⟩) (atomRight ⟨9895,by decide⟩) := by
  have hs : atomSpan ⟨9895,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9895,by decide⟩ = (⟨3858207299,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9895,by decide⟩ = (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9895_0_0j0
  · exact n9895_0_0j1
  · exact n9895_0_0j2
  · exact n9895_0_0j3
  · exact n9895_0_0j4
  · exact n9895_0_0j5
  · exact n9895_0_0j6
  · exact n9895_0_0j7
  · exact n9895_0_0j8
  · exact n9895_0_0j9
  · exact n9895_0_0j10
private theorem n9896_0_0j0 : SpanFeatureComponent (atomOwner ⟨9896,by decide⟩) 136 (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) (⟨482288453,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9896_0_0v (by simp) n9896_0_0t0
private theorem n9896_0_0j1 : SpanFeatureComponent (atomOwner ⟨9896,by decide⟩) 136 (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) (⟨482288453,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9896_0_0v (by simp) n9896_0_0t1
private theorem n9896_0_0j2 : SpanFeatureComponent (atomOwner ⟨9896,by decide⟩) 136 (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) (⟨482288453,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9896_0_0v (by simp) n9896_0_0t2
private theorem n9896_0_0j3 : SpanFeatureComponent (atomOwner ⟨9896,by decide⟩) 136 (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) (⟨482288453,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9896_0_0v (by simp) n9896_0_0t3
private theorem n9896_0_0j5 : SpanFeatureComponent (atomOwner ⟨9896,by decide⟩) 136 (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) (⟨482288453,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9896_0_0v (by simp) n9896_0_0t5
private theorem n9896_0_0j6 : SpanFeatureComponent (atomOwner ⟨9896,by decide⟩) 136 (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) (⟨482288453,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9896_0_0v (fun _ => activeSpan136) n9896_0_0t6
private theorem n9896_0_0j7 : SpanFeatureComponent (atomOwner ⟨9896,by decide⟩) 136 (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) (⟨482288453,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9896_0_0v (by simp) n9896_0_0t7
private theorem n9896_0_0j8 : SpanFeatureComponent (atomOwner ⟨9896,by decide⟩) 136 (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) (⟨482288453,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9896_0_0v (by simp) n9896_0_0t8
private theorem n9896_0_0j9 : SpanFeatureComponent (atomOwner ⟨9896,by decide⟩) 136 (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) (⟨482288453,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9896_0_0v (by simp) n9896_0_0t9
private theorem n9896_0_0j4 : SpanFeatureComponent (atomOwner ⟨9896,by decide⟩) 136 (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) (⟨482288453,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9896_valid endpointValue9897_valid endpointPass9896_4
private theorem n9896_0_0j10 : SpanFeatureComponent (atomOwner ⟨9896,by decide⟩) 136 (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) (⟨482288453,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9896_valid endpointValue9897_valid endpointPass9896_10
theorem atomReplay9896 : Numerics.SpanFeatureBounds (atomOwner ⟨9896,by decide⟩) (atomSpan ⟨9896,by decide⟩) (atomLeft ⟨9896,by decide⟩) (atomRight ⟨9896,by decide⟩) := by
  have hs : atomSpan ⟨9896,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9896,by decide⟩ = (⟨1143187383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9896,by decide⟩ = (⟨482288453,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9896_0_0j0
  · exact n9896_0_0j1
  · exact n9896_0_0j2
  · exact n9896_0_0j3
  · exact n9896_0_0j4
  · exact n9896_0_0j5
  · exact n9896_0_0j6
  · exact n9896_0_0j7
  · exact n9896_0_0j8
  · exact n9896_0_0j9
  · exact n9896_0_0j10
private theorem n9897_0_0j0 : SpanFeatureComponent (atomOwner ⟨9897,by decide⟩) 136 (⟨482288453,707788800,by decide,by decide⟩ : ℚ) (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9897_0_0v (by simp) n9897_0_0t0
private theorem n9897_0_0j1 : SpanFeatureComponent (atomOwner ⟨9897,by decide⟩) 136 (⟨482288453,707788800,by decide,by decide⟩ : ℚ) (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9897_0_0v (by simp) n9897_0_0t1
private theorem n9897_0_0j2 : SpanFeatureComponent (atomOwner ⟨9897,by decide⟩) 136 (⟨482288453,707788800,by decide,by decide⟩ : ℚ) (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9897_0_0v (by simp) n9897_0_0t2
private theorem n9897_0_0j3 : SpanFeatureComponent (atomOwner ⟨9897,by decide⟩) 136 (⟨482288453,707788800,by decide,by decide⟩ : ℚ) (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9897_0_0v (by simp) n9897_0_0t3
private theorem n9897_0_0j5 : SpanFeatureComponent (atomOwner ⟨9897,by decide⟩) 136 (⟨482288453,707788800,by decide,by decide⟩ : ℚ) (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9897_0_0v (by simp) n9897_0_0t5
private theorem n9897_0_0j6 : SpanFeatureComponent (atomOwner ⟨9897,by decide⟩) 136 (⟨482288453,707788800,by decide,by decide⟩ : ℚ) (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9897_0_0v (fun _ => activeSpan136) n9897_0_0t6
private theorem n9897_0_0j7 : SpanFeatureComponent (atomOwner ⟨9897,by decide⟩) 136 (⟨482288453,707788800,by decide,by decide⟩ : ℚ) (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9897_0_0v (by simp) n9897_0_0t7
private theorem n9897_0_0j8 : SpanFeatureComponent (atomOwner ⟨9897,by decide⟩) 136 (⟨482288453,707788800,by decide,by decide⟩ : ℚ) (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9897_0_0v (by simp) n9897_0_0t8
private theorem n9897_0_0j9 : SpanFeatureComponent (atomOwner ⟨9897,by decide⟩) 136 (⟨482288453,707788800,by decide,by decide⟩ : ℚ) (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9897_0_0v (by simp) n9897_0_0t9
private theorem n9897_0_0j4 : SpanFeatureComponent (atomOwner ⟨9897,by decide⟩) 136 (⟨482288453,707788800,by decide,by decide⟩ : ℚ) (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9897_valid endpointValue9898_valid endpointPass9897_4
private theorem n9897_0_0j10 : SpanFeatureComponent (atomOwner ⟨9897,by decide⟩) 136 (⟨482288453,707788800,by decide,by decide⟩ : ℚ) (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9897_valid endpointValue9898_valid endpointPass9897_10
theorem atomReplay9897 : Numerics.SpanFeatureBounds (atomOwner ⟨9897,by decide⟩) (atomSpan ⟨9897,by decide⟩) (atomLeft ⟨9897,by decide⟩) (atomRight ⟨9897,by decide⟩) := by
  have hs : atomSpan ⟨9897,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9897,by decide⟩ = (⟨482288453,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9897,by decide⟩ = (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9897_0_0j0
  · exact n9897_0_0j1
  · exact n9897_0_0j2
  · exact n9897_0_0j3
  · exact n9897_0_0j4
  · exact n9897_0_0j5
  · exact n9897_0_0j6
  · exact n9897_0_0j7
  · exact n9897_0_0j8
  · exact n9897_0_0j9
  · exact n9897_0_0j10
private theorem n9898_0_0j0 : SpanFeatureComponent (atomOwner ⟨9898,by decide⟩) 136 (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) (⟨142904011,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9898_0_0v (by simp) n9898_0_0t0
private theorem n9898_0_0j1 : SpanFeatureComponent (atomOwner ⟨9898,by decide⟩) 136 (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) (⟨142904011,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9898_0_0v (by simp) n9898_0_0t1
private theorem n9898_0_0j2 : SpanFeatureComponent (atomOwner ⟨9898,by decide⟩) 136 (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) (⟨142904011,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9898_0_0v (by simp) n9898_0_0t2
private theorem n9898_0_0j3 : SpanFeatureComponent (atomOwner ⟨9898,by decide⟩) 136 (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) (⟨142904011,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9898_0_0v (by simp) n9898_0_0t3
private theorem n9898_0_0j5 : SpanFeatureComponent (atomOwner ⟨9898,by decide⟩) 136 (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) (⟨142904011,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9898_0_0v (by simp) n9898_0_0t5
private theorem n9898_0_0j6 : SpanFeatureComponent (atomOwner ⟨9898,by decide⟩) 136 (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) (⟨142904011,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9898_0_0v (fun _ => activeSpan136) n9898_0_0t6
private theorem n9898_0_0j7 : SpanFeatureComponent (atomOwner ⟨9898,by decide⟩) 136 (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) (⟨142904011,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9898_0_0v (by simp) n9898_0_0t7
private theorem n9898_0_0j8 : SpanFeatureComponent (atomOwner ⟨9898,by decide⟩) 136 (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) (⟨142904011,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9898_0_0v (by simp) n9898_0_0t8
private theorem n9898_0_0j9 : SpanFeatureComponent (atomOwner ⟨9898,by decide⟩) 136 (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) (⟨142904011,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9898_0_0v (by simp) n9898_0_0t9
private theorem n9898_0_0j4 : SpanFeatureComponent (atomOwner ⟨9898,by decide⟩) 136 (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) (⟨142904011,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9898_valid endpointValue9899_valid endpointPass9898_4
private theorem n9898_0_0j10 : SpanFeatureComponent (atomOwner ⟨9898,by decide⟩) 136 (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) (⟨142904011,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9898_valid endpointValue9899_valid endpointPass9898_10
theorem atomReplay9898 : Numerics.SpanFeatureBounds (atomOwner ⟨9898,by decide⟩) (atomSpan ⟨9898,by decide⟩) (atomLeft ⟨9898,by decide⟩) (atomRight ⟨9898,by decide⟩) := by
  have hs : atomSpan ⟨9898,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9898,by decide⟩ = (⟨30866863339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9898,by decide⟩ = (⟨142904011,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9898_0_0j0
  · exact n9898_0_0j1
  · exact n9898_0_0j2
  · exact n9898_0_0j3
  · exact n9898_0_0j4
  · exact n9898_0_0j5
  · exact n9898_0_0j6
  · exact n9898_0_0j7
  · exact n9898_0_0j8
  · exact n9898_0_0j9
  · exact n9898_0_0j10
private theorem n9899_0_0j0 : SpanFeatureComponent (atomOwner ⟨9899,by decide⟩) 136 (⟨142904011,209715200,by decide,by decide⟩ : ℚ) (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9899_0_0v (by simp) n9899_0_0t0
private theorem n9899_0_0j1 : SpanFeatureComponent (atomOwner ⟨9899,by decide⟩) 136 (⟨142904011,209715200,by decide,by decide⟩ : ℚ) (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9899_0_0v (by simp) n9899_0_0t1
private theorem n9899_0_0j2 : SpanFeatureComponent (atomOwner ⟨9899,by decide⟩) 136 (⟨142904011,209715200,by decide,by decide⟩ : ℚ) (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9899_0_0v (by simp) n9899_0_0t2
private theorem n9899_0_0j3 : SpanFeatureComponent (atomOwner ⟨9899,by decide⟩) 136 (⟨142904011,209715200,by decide,by decide⟩ : ℚ) (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9899_0_0v (by simp) n9899_0_0t3
private theorem n9899_0_0j5 : SpanFeatureComponent (atomOwner ⟨9899,by decide⟩) 136 (⟨142904011,209715200,by decide,by decide⟩ : ℚ) (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9899_0_0v (by simp) n9899_0_0t5
private theorem n9899_0_0j6 : SpanFeatureComponent (atomOwner ⟨9899,by decide⟩) 136 (⟨142904011,209715200,by decide,by decide⟩ : ℚ) (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9899_0_0v (fun _ => activeSpan136) n9899_0_0t6
private theorem n9899_0_0j7 : SpanFeatureComponent (atomOwner ⟨9899,by decide⟩) 136 (⟨142904011,209715200,by decide,by decide⟩ : ℚ) (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9899_0_0v (by simp) n9899_0_0t7
private theorem n9899_0_0j8 : SpanFeatureComponent (atomOwner ⟨9899,by decide⟩) 136 (⟨142904011,209715200,by decide,by decide⟩ : ℚ) (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9899_0_0v (by simp) n9899_0_0t8
private theorem n9899_0_0j9 : SpanFeatureComponent (atomOwner ⟨9899,by decide⟩) 136 (⟨142904011,209715200,by decide,by decide⟩ : ℚ) (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9899_0_0v (by simp) n9899_0_0t9
private theorem n9899_0_0j4 : SpanFeatureComponent (atomOwner ⟨9899,by decide⟩) 136 (⟨142904011,209715200,by decide,by decide⟩ : ℚ) (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9899_valid endpointValue9900_valid endpointPass9899_4
private theorem n9899_0_0j10 : SpanFeatureComponent (atomOwner ⟨9899,by decide⟩) 136 (⟨142904011,209715200,by decide,by decide⟩ : ℚ) (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9899_valid endpointValue9900_valid endpointPass9899_10
theorem atomReplay9899 : Numerics.SpanFeatureBounds (atomOwner ⟨9899,by decide⟩) (atomSpan ⟨9899,by decide⟩) (atomLeft ⟨9899,by decide⟩) (atomRight ⟨9899,by decide⟩) := by
  have hs : atomSpan ⟨9899,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9899,by decide⟩ = (⟨142904011,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9899,by decide⟩ = (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9899_0_0j0
  · exact n9899_0_0j1
  · exact n9899_0_0j2
  · exact n9899_0_0j3
  · exact n9899_0_0j4
  · exact n9899_0_0j5
  · exact n9899_0_0j6
  · exact n9899_0_0j7
  · exact n9899_0_0j8
  · exact n9899_0_0j9
  · exact n9899_0_0j10
private theorem n9900_0_0j0 : SpanFeatureComponent (atomOwner ⟨9900,by decide⟩) 136 (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) (⟨7536151,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9900_0_0v (by simp) n9900_0_0t0
private theorem n9900_0_0j1 : SpanFeatureComponent (atomOwner ⟨9900,by decide⟩) 136 (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) (⟨7536151,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9900_0_0v (by simp) n9900_0_0t1
private theorem n9900_0_0j2 : SpanFeatureComponent (atomOwner ⟨9900,by decide⟩) 136 (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) (⟨7536151,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9900_0_0v (by simp) n9900_0_0t2
private theorem n9900_0_0j3 : SpanFeatureComponent (atomOwner ⟨9900,by decide⟩) 136 (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) (⟨7536151,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9900_0_0v (by simp) n9900_0_0t3
private theorem n9900_0_0j5 : SpanFeatureComponent (atomOwner ⟨9900,by decide⟩) 136 (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) (⟨7536151,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9900_0_0v (by simp) n9900_0_0t5
private theorem n9900_0_0j6 : SpanFeatureComponent (atomOwner ⟨9900,by decide⟩) 136 (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) (⟨7536151,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9900_0_0v (fun _ => activeSpan136) n9900_0_0t6
private theorem n9900_0_0j7 : SpanFeatureComponent (atomOwner ⟨9900,by decide⟩) 136 (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) (⟨7536151,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9900_0_0v (by simp) n9900_0_0t7
private theorem n9900_0_0j8 : SpanFeatureComponent (atomOwner ⟨9900,by decide⟩) 136 (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) (⟨7536151,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9900_0_0v (by simp) n9900_0_0t8
private theorem n9900_0_0j9 : SpanFeatureComponent (atomOwner ⟨9900,by decide⟩) 136 (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) (⟨7536151,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9900_0_0v (by simp) n9900_0_0t9
private theorem n9900_0_0j4 : SpanFeatureComponent (atomOwner ⟨9900,by decide⟩) 136 (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) (⟨7536151,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9900_valid endpointValue9901_valid endpointPass9900_4
private theorem n9900_0_0j10 : SpanFeatureComponent (atomOwner ⟨9900,by decide⟩) 136 (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) (⟨7536151,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9900_valid endpointValue9901_valid endpointPass9900_10
theorem atomReplay9900 : Numerics.SpanFeatureBounds (atomOwner ⟨9900,by decide⟩) (atomSpan ⟨9900,by decide⟩) (atomLeft ⟨9900,by decide⟩) (atomRight ⟨9900,by decide⟩) := by
  have hs : atomSpan ⟨9900,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9900,by decide⟩ = (⟨30867670097,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9900,by decide⟩ = (⟨7536151,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9900_0_0j0
  · exact n9900_0_0j1
  · exact n9900_0_0j2
  · exact n9900_0_0j3
  · exact n9900_0_0j4
  · exact n9900_0_0j5
  · exact n9900_0_0j6
  · exact n9900_0_0j7
  · exact n9900_0_0j8
  · exact n9900_0_0j9
  · exact n9900_0_0j10
private theorem n9901_0_0j0 : SpanFeatureComponent (atomOwner ⟨9901,by decide⟩) 136 (⟨7536151,11059200,by decide,by decide⟩ : ℚ) (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9901_0_0v (by simp) n9901_0_0t0
private theorem n9901_0_0j1 : SpanFeatureComponent (atomOwner ⟨9901,by decide⟩) 136 (⟨7536151,11059200,by decide,by decide⟩ : ℚ) (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9901_0_0v (by simp) n9901_0_0t1
private theorem n9901_0_0j2 : SpanFeatureComponent (atomOwner ⟨9901,by decide⟩) 136 (⟨7536151,11059200,by decide,by decide⟩ : ℚ) (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9901_0_0v (by simp) n9901_0_0t2
private theorem n9901_0_0j3 : SpanFeatureComponent (atomOwner ⟨9901,by decide⟩) 136 (⟨7536151,11059200,by decide,by decide⟩ : ℚ) (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9901_0_0v (by simp) n9901_0_0t3
private theorem n9901_0_0j5 : SpanFeatureComponent (atomOwner ⟨9901,by decide⟩) 136 (⟨7536151,11059200,by decide,by decide⟩ : ℚ) (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9901_0_0v (by simp) n9901_0_0t5
private theorem n9901_0_0j6 : SpanFeatureComponent (atomOwner ⟨9901,by decide⟩) 136 (⟨7536151,11059200,by decide,by decide⟩ : ℚ) (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9901_0_0v (fun _ => activeSpan136) n9901_0_0t6
private theorem n9901_0_0j7 : SpanFeatureComponent (atomOwner ⟨9901,by decide⟩) 136 (⟨7536151,11059200,by decide,by decide⟩ : ℚ) (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9901_0_0v (by simp) n9901_0_0t7
private theorem n9901_0_0j8 : SpanFeatureComponent (atomOwner ⟨9901,by decide⟩) 136 (⟨7536151,11059200,by decide,by decide⟩ : ℚ) (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9901_0_0v (by simp) n9901_0_0t8
private theorem n9901_0_0j9 : SpanFeatureComponent (atomOwner ⟨9901,by decide⟩) 136 (⟨7536151,11059200,by decide,by decide⟩ : ℚ) (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9901_0_0v (by simp) n9901_0_0t9
private theorem n9901_0_0j4 : SpanFeatureComponent (atomOwner ⟨9901,by decide⟩) 136 (⟨7536151,11059200,by decide,by decide⟩ : ℚ) (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9901_valid endpointValue9902_valid endpointPass9901_4
private theorem n9901_0_0j10 : SpanFeatureComponent (atomOwner ⟨9901,by decide⟩) 136 (⟨7536151,11059200,by decide,by decide⟩ : ℚ) (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9901_valid endpointValue9902_valid endpointPass9901_10
theorem atomReplay9901 : Numerics.SpanFeatureBounds (atomOwner ⟨9901,by decide⟩) (atomSpan ⟨9901,by decide⟩) (atomLeft ⟨9901,by decide⟩) (atomRight ⟨9901,by decide⟩) := by
  have hs : atomSpan ⟨9901,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9901,by decide⟩ = (⟨7536151,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9901,by decide⟩ = (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9901_0_0j0
  · exact n9901_0_0j1
  · exact n9901_0_0j2
  · exact n9901_0_0j3
  · exact n9901_0_0j4
  · exact n9901_0_0j5
  · exact n9901_0_0j6
  · exact n9901_0_0j7
  · exact n9901_0_0j8
  · exact n9901_0_0j9
  · exact n9901_0_0j10
private theorem n9902_0_0j0 : SpanFeatureComponent (atomOwner ⟨9902,by decide⟩) 136 (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9902_0_0v (by simp) n9902_0_0t0
private theorem n9902_0_0j1 : SpanFeatureComponent (atomOwner ⟨9902,by decide⟩) 136 (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9902_0_0v (by simp) n9902_0_0t1
private theorem n9902_0_0j2 : SpanFeatureComponent (atomOwner ⟨9902,by decide⟩) 136 (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9902_0_0v (by simp) n9902_0_0t2
private theorem n9902_0_0j3 : SpanFeatureComponent (atomOwner ⟨9902,by decide⟩) 136 (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9902_0_0v (by simp) n9902_0_0t3
private theorem n9902_0_0j5 : SpanFeatureComponent (atomOwner ⟨9902,by decide⟩) 136 (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9902_0_0v (by simp) n9902_0_0t5
private theorem n9902_0_0j6 : SpanFeatureComponent (atomOwner ⟨9902,by decide⟩) 136 (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9902_0_0v (fun _ => activeSpan136) n9902_0_0t6
private theorem n9902_0_0j7 : SpanFeatureComponent (atomOwner ⟨9902,by decide⟩) 136 (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9902_0_0v (by simp) n9902_0_0t7
private theorem n9902_0_0j8 : SpanFeatureComponent (atomOwner ⟨9902,by decide⟩) 136 (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9902_0_0v (by simp) n9902_0_0t8
private theorem n9902_0_0j9 : SpanFeatureComponent (atomOwner ⟨9902,by decide⟩) 136 (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9902_0_0v (by simp) n9902_0_0t9
private theorem n9902_0_0j4 : SpanFeatureComponent (atomOwner ⟨9902,by decide⟩) 136 (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9902_valid endpointValue9903_valid endpointPass9902_4
private theorem n9902_0_0j10 : SpanFeatureComponent (atomOwner ⟨9902,by decide⟩) 136 (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9902_valid endpointValue9903_valid endpointPass9902_10
theorem atomReplay9902 : Numerics.SpanFeatureBounds (atomOwner ⟨9902,by decide⟩) (atomSpan ⟨9902,by decide⟩) (atomLeft ⟨9902,by decide⟩) (atomRight ⟨9902,by decide⟩) := by
  have hs : atomSpan ⟨9902,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9902,by decide⟩ = (⟨1143277021,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9902,by decide⟩ = (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9902_0_0j0
  · exact n9902_0_0j1
  · exact n9902_0_0j2
  · exact n9902_0_0j3
  · exact n9902_0_0j4
  · exact n9902_0_0j5
  · exact n9902_0_0j6
  · exact n9902_0_0j7
  · exact n9902_0_0j8
  · exact n9902_0_0j9
  · exact n9902_0_0j10
private theorem n9903_0_0j0 : SpanFeatureComponent (atomOwner ⟨9903,by decide⟩) 136 (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9903_0_0v (by simp) n9903_0_0t0
private theorem n9903_0_0j1 : SpanFeatureComponent (atomOwner ⟨9903,by decide⟩) 136 (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9903_0_0v (by simp) n9903_0_0t1
private theorem n9903_0_0j2 : SpanFeatureComponent (atomOwner ⟨9903,by decide⟩) 136 (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9903_0_0v (by simp) n9903_0_0t2
private theorem n9903_0_0j3 : SpanFeatureComponent (atomOwner ⟨9903,by decide⟩) 136 (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9903_0_0v (by simp) n9903_0_0t3
private theorem n9903_0_0j5 : SpanFeatureComponent (atomOwner ⟨9903,by decide⟩) 136 (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9903_0_0v (by simp) n9903_0_0t5
private theorem n9903_0_0j6 : SpanFeatureComponent (atomOwner ⟨9903,by decide⟩) 136 (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9903_0_0v (fun _ => activeSpan136) n9903_0_0t6
private theorem n9903_0_0j7 : SpanFeatureComponent (atomOwner ⟨9903,by decide⟩) 136 (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9903_0_0v (by simp) n9903_0_0t7
private theorem n9903_0_0j8 : SpanFeatureComponent (atomOwner ⟨9903,by decide⟩) 136 (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9903_0_0v (by simp) n9903_0_0t8
private theorem n9903_0_0j9 : SpanFeatureComponent (atomOwner ⟨9903,by decide⟩) 136 (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9903_0_0v (by simp) n9903_0_0t9
private theorem n9903_0_0j4 : SpanFeatureComponent (atomOwner ⟨9903,by decide⟩) 136 (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9903_valid endpointValue9904_valid endpointPass9903_4
private theorem n9903_0_0j10 : SpanFeatureComponent (atomOwner ⟨9903,by decide⟩) 136 (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9903_valid endpointValue9904_valid endpointPass9903_10
theorem atomReplay9903 : Numerics.SpanFeatureBounds (atomOwner ⟨9903,by decide⟩) (atomSpan ⟨9903,by decide⟩) (atomLeft ⟨9903,by decide⟩) (atomRight ⟨9903,by decide⟩) := by
  have hs : atomSpan ⟨9903,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9903,by decide⟩ = (⟨3858610663,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9903,by decide⟩ = (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9903_0_0j0
  · exact n9903_0_0j1
  · exact n9903_0_0j2
  · exact n9903_0_0j3
  · exact n9903_0_0j4
  · exact n9903_0_0j5
  · exact n9903_0_0j6
  · exact n9903_0_0j7
  · exact n9903_0_0j8
  · exact n9903_0_0j9
  · exact n9903_0_0j10
private theorem n9904_0_0j0 : SpanFeatureComponent (atomOwner ⟨9904,by decide⟩) 136 (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) (⟨17864409,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9904_0_0v (by simp) n9904_0_0t0
private theorem n9904_0_0j1 : SpanFeatureComponent (atomOwner ⟨9904,by decide⟩) 136 (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) (⟨17864409,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9904_0_0v (by simp) n9904_0_0t1
private theorem n9904_0_0j2 : SpanFeatureComponent (atomOwner ⟨9904,by decide⟩) 136 (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) (⟨17864409,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9904_0_0v (by simp) n9904_0_0t2
private theorem n9904_0_0j3 : SpanFeatureComponent (atomOwner ⟨9904,by decide⟩) 136 (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) (⟨17864409,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9904_0_0v (by simp) n9904_0_0t3
private theorem n9904_0_0j5 : SpanFeatureComponent (atomOwner ⟨9904,by decide⟩) 136 (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) (⟨17864409,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9904_0_0v (by simp) n9904_0_0t5
private theorem n9904_0_0j6 : SpanFeatureComponent (atomOwner ⟨9904,by decide⟩) 136 (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) (⟨17864409,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9904_0_0v (fun _ => activeSpan136) n9904_0_0t6
private theorem n9904_0_0j7 : SpanFeatureComponent (atomOwner ⟨9904,by decide⟩) 136 (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) (⟨17864409,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9904_0_0v (by simp) n9904_0_0t7
private theorem n9904_0_0j8 : SpanFeatureComponent (atomOwner ⟨9904,by decide⟩) 136 (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) (⟨17864409,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9904_0_0v (by simp) n9904_0_0t8
private theorem n9904_0_0j9 : SpanFeatureComponent (atomOwner ⟨9904,by decide⟩) 136 (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) (⟨17864409,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9904_0_0v (by simp) n9904_0_0t9
private theorem n9904_0_0j4 : SpanFeatureComponent (atomOwner ⟨9904,by decide⟩) 136 (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) (⟨17864409,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9904_valid endpointValue9905_valid endpointPass9904_4
private theorem n9904_0_0j10 : SpanFeatureComponent (atomOwner ⟨9904,by decide⟩) 136 (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) (⟨17864409,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9904_valid endpointValue9905_valid endpointPass9904_10
theorem atomReplay9904 : Numerics.SpanFeatureBounds (atomOwner ⟨9904,by decide⟩) (atomSpan ⟨9904,by decide⟩) (atomLeft ⟨9904,by decide⟩) (atomRight ⟨9904,by decide⟩) := by
  have hs : atomSpan ⟨9904,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9904,by decide⟩ = (⟨30869291701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9904,by decide⟩ = (⟨17864409,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9904_0_0j0
  · exact n9904_0_0j1
  · exact n9904_0_0j2
  · exact n9904_0_0j3
  · exact n9904_0_0j4
  · exact n9904_0_0j5
  · exact n9904_0_0j6
  · exact n9904_0_0j7
  · exact n9904_0_0j8
  · exact n9904_0_0j9
  · exact n9904_0_0j10
private theorem n9905_0_0j0 : SpanFeatureComponent (atomOwner ⟨9905,by decide⟩) 136 (⟨17864409,26214400,by decide,by decide⟩ : ℚ) (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9905_0_0v (by simp) n9905_0_0t0
private theorem n9905_0_0j1 : SpanFeatureComponent (atomOwner ⟨9905,by decide⟩) 136 (⟨17864409,26214400,by decide,by decide⟩ : ℚ) (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9905_0_0v (by simp) n9905_0_0t1
private theorem n9905_0_0j2 : SpanFeatureComponent (atomOwner ⟨9905,by decide⟩) 136 (⟨17864409,26214400,by decide,by decide⟩ : ℚ) (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9905_0_0v (by simp) n9905_0_0t2
private theorem n9905_0_0j3 : SpanFeatureComponent (atomOwner ⟨9905,by decide⟩) 136 (⟨17864409,26214400,by decide,by decide⟩ : ℚ) (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9905_0_0v (by simp) n9905_0_0t3
private theorem n9905_0_0j5 : SpanFeatureComponent (atomOwner ⟨9905,by decide⟩) 136 (⟨17864409,26214400,by decide,by decide⟩ : ℚ) (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9905_0_0v (by simp) n9905_0_0t5
private theorem n9905_0_0j6 : SpanFeatureComponent (atomOwner ⟨9905,by decide⟩) 136 (⟨17864409,26214400,by decide,by decide⟩ : ℚ) (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9905_0_0v (fun _ => activeSpan136) n9905_0_0t6
private theorem n9905_0_0j7 : SpanFeatureComponent (atomOwner ⟨9905,by decide⟩) 136 (⟨17864409,26214400,by decide,by decide⟩ : ℚ) (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9905_0_0v (by simp) n9905_0_0t7
private theorem n9905_0_0j8 : SpanFeatureComponent (atomOwner ⟨9905,by decide⟩) 136 (⟨17864409,26214400,by decide,by decide⟩ : ℚ) (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9905_0_0v (by simp) n9905_0_0t8
private theorem n9905_0_0j9 : SpanFeatureComponent (atomOwner ⟨9905,by decide⟩) 136 (⟨17864409,26214400,by decide,by decide⟩ : ℚ) (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9905_0_0v (by simp) n9905_0_0t9
private theorem n9905_0_0j4 : SpanFeatureComponent (atomOwner ⟨9905,by decide⟩) 136 (⟨17864409,26214400,by decide,by decide⟩ : ℚ) (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9905_valid endpointValue9906_valid endpointPass9905_4
private theorem n9905_0_0j10 : SpanFeatureComponent (atomOwner ⟨9905,by decide⟩) 136 (⟨17864409,26214400,by decide,by decide⟩ : ℚ) (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9905_valid endpointValue9906_valid endpointPass9905_10
theorem atomReplay9905 : Numerics.SpanFeatureBounds (atomOwner ⟨9905,by decide⟩) (atomSpan ⟨9905,by decide⟩) (atomLeft ⟨9905,by decide⟩) (atomRight ⟨9905,by decide⟩) := by
  have hs : atomSpan ⟨9905,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9905,by decide⟩ = (⟨17864409,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9905,by decide⟩ = (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9905_0_0j0
  · exact n9905_0_0j1
  · exact n9905_0_0j2
  · exact n9905_0_0j3
  · exact n9905_0_0j4
  · exact n9905_0_0j5
  · exact n9905_0_0j6
  · exact n9905_0_0j7
  · exact n9905_0_0j8
  · exact n9905_0_0j9
  · exact n9905_0_0j10
private theorem n9906_0_0j0 : SpanFeatureComponent (atomOwner ⟨9906,by decide⟩) 136 (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9906_0_0v (by simp) n9906_0_0t0
private theorem n9906_0_0j1 : SpanFeatureComponent (atomOwner ⟨9906,by decide⟩) 136 (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9906_0_0v (by simp) n9906_0_0t1
private theorem n9906_0_0j2 : SpanFeatureComponent (atomOwner ⟨9906,by decide⟩) 136 (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9906_0_0v (by simp) n9906_0_0t2
private theorem n9906_0_0j3 : SpanFeatureComponent (atomOwner ⟨9906,by decide⟩) 136 (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9906_0_0v (by simp) n9906_0_0t3
private theorem n9906_0_0j5 : SpanFeatureComponent (atomOwner ⟨9906,by decide⟩) 136 (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9906_0_0v (by simp) n9906_0_0t5
private theorem n9906_0_0j6 : SpanFeatureComponent (atomOwner ⟨9906,by decide⟩) 136 (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9906_0_0v (fun _ => activeSpan136) n9906_0_0t6
private theorem n9906_0_0j7 : SpanFeatureComponent (atomOwner ⟨9906,by decide⟩) 136 (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9906_0_0v (by simp) n9906_0_0t7
private theorem n9906_0_0j8 : SpanFeatureComponent (atomOwner ⟨9906,by decide⟩) 136 (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9906_0_0v (by simp) n9906_0_0t8
private theorem n9906_0_0j9 : SpanFeatureComponent (atomOwner ⟨9906,by decide⟩) 136 (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9906_0_0v (by simp) n9906_0_0t9
private theorem n9906_0_0j4 : SpanFeatureComponent (atomOwner ⟨9906,by decide⟩) 136 (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9906_valid endpointValue9907_valid endpointPass9906_4
private theorem n9906_0_0j10 : SpanFeatureComponent (atomOwner ⟨9906,by decide⟩) 136 (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9906_valid endpointValue9907_valid endpointPass9906_10
theorem atomReplay9906 : Numerics.SpanFeatureBounds (atomOwner ⟨9906,by decide⟩) (atomSpan ⟨9906,by decide⟩) (atomLeft ⟨9906,by decide⟩) (atomRight ⟨9906,by decide⟩) := by
  have hs : atomSpan ⟨9906,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9906,by decide⟩ = (⟨30870106451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9906,by decide⟩ = (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9906_0_0j0
  · exact n9906_0_0j1
  · exact n9906_0_0j2
  · exact n9906_0_0j3
  · exact n9906_0_0j4
  · exact n9906_0_0j5
  · exact n9906_0_0j6
  · exact n9906_0_0j7
  · exact n9906_0_0j8
  · exact n9906_0_0j9
  · exact n9906_0_0j10
private theorem n9907_0_0j0 : SpanFeatureComponent (atomOwner ⟨9907,by decide⟩) 136 (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9907_0_0v (by simp) n9907_0_0t0
private theorem n9907_0_0j1 : SpanFeatureComponent (atomOwner ⟨9907,by decide⟩) 136 (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9907_0_0v (by simp) n9907_0_0t1
private theorem n9907_0_0j2 : SpanFeatureComponent (atomOwner ⟨9907,by decide⟩) 136 (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9907_0_0v (by simp) n9907_0_0t2
private theorem n9907_0_0j3 : SpanFeatureComponent (atomOwner ⟨9907,by decide⟩) 136 (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9907_0_0v (by simp) n9907_0_0t3
private theorem n9907_0_0j5 : SpanFeatureComponent (atomOwner ⟨9907,by decide⟩) 136 (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9907_0_0v (by simp) n9907_0_0t5
private theorem n9907_0_0j6 : SpanFeatureComponent (atomOwner ⟨9907,by decide⟩) 136 (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9907_0_0v (fun _ => activeSpan136) n9907_0_0t6
private theorem n9907_0_0j7 : SpanFeatureComponent (atomOwner ⟨9907,by decide⟩) 136 (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9907_0_0v (by simp) n9907_0_0t7
private theorem n9907_0_0j8 : SpanFeatureComponent (atomOwner ⟨9907,by decide⟩) 136 (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9907_0_0v (by simp) n9907_0_0t8
private theorem n9907_0_0j9 : SpanFeatureComponent (atomOwner ⟨9907,by decide⟩) 136 (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9907_0_0v (by simp) n9907_0_0t9
private theorem n9907_0_0j4 : SpanFeatureComponent (atomOwner ⟨9907,by decide⟩) 136 (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9907_valid endpointValue9908_valid endpointPass9907_4
private theorem n9907_0_0j10 : SpanFeatureComponent (atomOwner ⟨9907,by decide⟩) 136 (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9907_valid endpointValue9908_valid endpointPass9907_10
theorem atomReplay9907 : Numerics.SpanFeatureBounds (atomOwner ⟨9907,by decide⟩) (atomSpan ⟨9907,by decide⟩) (atomLeft ⟨9907,by decide⟩) (atomRight ⟨9907,by decide⟩) := by
  have hs : atomSpan ⟨9907,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9907,by decide⟩ = (⟨3858814349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9907,by decide⟩ = (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9907_0_0j0
  · exact n9907_0_0j1
  · exact n9907_0_0j2
  · exact n9907_0_0j3
  · exact n9907_0_0j4
  · exact n9907_0_0j5
  · exact n9907_0_0j6
  · exact n9907_0_0j7
  · exact n9907_0_0j8
  · exact n9907_0_0j9
  · exact n9907_0_0j10
private theorem n9908_0_0j0 : SpanFeatureComponent (atomOwner ⟨9908,by decide⟩) 136 (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) (⟨60295573,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9908_0_0v (by simp) n9908_0_0t0
private theorem n9908_0_0j1 : SpanFeatureComponent (atomOwner ⟨9908,by decide⟩) 136 (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) (⟨60295573,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9908_0_0v (by simp) n9908_0_0t1
private theorem n9908_0_0j2 : SpanFeatureComponent (atomOwner ⟨9908,by decide⟩) 136 (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) (⟨60295573,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9908_0_0v (by simp) n9908_0_0t2
private theorem n9908_0_0j3 : SpanFeatureComponent (atomOwner ⟨9908,by decide⟩) 136 (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) (⟨60295573,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9908_0_0v (by simp) n9908_0_0t3
private theorem n9908_0_0j5 : SpanFeatureComponent (atomOwner ⟨9908,by decide⟩) 136 (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) (⟨60295573,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9908_0_0v (by simp) n9908_0_0t5
private theorem n9908_0_0j6 : SpanFeatureComponent (atomOwner ⟨9908,by decide⟩) 136 (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) (⟨60295573,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9908_0_0v (fun _ => activeSpan136) n9908_0_0t6
private theorem n9908_0_0j7 : SpanFeatureComponent (atomOwner ⟨9908,by decide⟩) 136 (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) (⟨60295573,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9908_0_0v (by simp) n9908_0_0t7
private theorem n9908_0_0j8 : SpanFeatureComponent (atomOwner ⟨9908,by decide⟩) 136 (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) (⟨60295573,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9908_0_0v (by simp) n9908_0_0t8
private theorem n9908_0_0j9 : SpanFeatureComponent (atomOwner ⟨9908,by decide⟩) 136 (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) (⟨60295573,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9908_0_0v (by simp) n9908_0_0t9
private theorem n9908_0_0j4 : SpanFeatureComponent (atomOwner ⟨9908,by decide⟩) 136 (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) (⟨60295573,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9908_valid endpointValue9909_valid endpointPass9908_4
private theorem n9908_0_0j10 : SpanFeatureComponent (atomOwner ⟨9908,by decide⟩) 136 (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) (⟨60295573,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9908_valid endpointValue9909_valid endpointPass9908_10
theorem atomReplay9908 : Numerics.SpanFeatureBounds (atomOwner ⟨9908,by decide⟩) (atomSpan ⟨9908,by decide⟩) (atomLeft ⟨9908,by decide⟩) (atomRight ⟨9908,by decide⟩) := by
  have hs : atomSpan ⟨9908,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9908,by decide⟩ = (⟨1143367547,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9908,by decide⟩ = (⟨60295573,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9908_0_0j0
  · exact n9908_0_0j1
  · exact n9908_0_0j2
  · exact n9908_0_0j3
  · exact n9908_0_0j4
  · exact n9908_0_0j5
  · exact n9908_0_0j6
  · exact n9908_0_0j7
  · exact n9908_0_0j8
  · exact n9908_0_0j9
  · exact n9908_0_0j10
private theorem n9909_0_0j0 : SpanFeatureComponent (atomOwner ⟨9909,by decide⟩) 136 (⟨60295573,88473600,by decide,by decide⟩ : ℚ) (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9909_0_0v (by simp) n9909_0_0t0
private theorem n9909_0_0j1 : SpanFeatureComponent (atomOwner ⟨9909,by decide⟩) 136 (⟨60295573,88473600,by decide,by decide⟩ : ℚ) (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9909_0_0v (by simp) n9909_0_0t1
private theorem n9909_0_0j2 : SpanFeatureComponent (atomOwner ⟨9909,by decide⟩) 136 (⟨60295573,88473600,by decide,by decide⟩ : ℚ) (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9909_0_0v (by simp) n9909_0_0t2
private theorem n9909_0_0j3 : SpanFeatureComponent (atomOwner ⟨9909,by decide⟩) 136 (⟨60295573,88473600,by decide,by decide⟩ : ℚ) (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9909_0_0v (by simp) n9909_0_0t3
private theorem n9909_0_0j5 : SpanFeatureComponent (atomOwner ⟨9909,by decide⟩) 136 (⟨60295573,88473600,by decide,by decide⟩ : ℚ) (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9909_0_0v (by simp) n9909_0_0t5
private theorem n9909_0_0j6 : SpanFeatureComponent (atomOwner ⟨9909,by decide⟩) 136 (⟨60295573,88473600,by decide,by decide⟩ : ℚ) (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9909_0_0v (fun _ => activeSpan136) n9909_0_0t6
private theorem n9909_0_0j7 : SpanFeatureComponent (atomOwner ⟨9909,by decide⟩) 136 (⟨60295573,88473600,by decide,by decide⟩ : ℚ) (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9909_0_0v (by simp) n9909_0_0t7
private theorem n9909_0_0j8 : SpanFeatureComponent (atomOwner ⟨9909,by decide⟩) 136 (⟨60295573,88473600,by decide,by decide⟩ : ℚ) (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9909_0_0v (by simp) n9909_0_0t8
private theorem n9909_0_0j9 : SpanFeatureComponent (atomOwner ⟨9909,by decide⟩) 136 (⟨60295573,88473600,by decide,by decide⟩ : ℚ) (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9909_0_0v (by simp) n9909_0_0t9
private theorem n9909_0_0j4 : SpanFeatureComponent (atomOwner ⟨9909,by decide⟩) 136 (⟨60295573,88473600,by decide,by decide⟩ : ℚ) (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9909_valid endpointValue9910_valid endpointPass9909_4
private theorem n9909_0_0j10 : SpanFeatureComponent (atomOwner ⟨9909,by decide⟩) 136 (⟨60295573,88473600,by decide,by decide⟩ : ℚ) (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9909_valid endpointValue9910_valid endpointPass9909_10
theorem atomReplay9909 : Numerics.SpanFeatureBounds (atomOwner ⟨9909,by decide⟩) (atomSpan ⟨9909,by decide⟩) (atomLeft ⟨9909,by decide⟩) (atomRight ⟨9909,by decide⟩) := by
  have hs : atomSpan ⟨9909,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9909,by decide⟩ = (⟨60295573,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9909,by decide⟩ = (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9909_0_0j0
  · exact n9909_0_0j1
  · exact n9909_0_0j2
  · exact n9909_0_0j3
  · exact n9909_0_0j4
  · exact n9909_0_0j5
  · exact n9909_0_0j6
  · exact n9909_0_0j7
  · exact n9909_0_0j8
  · exact n9909_0_0j9
  · exact n9909_0_0j10
private theorem n9910_0_0j0 : SpanFeatureComponent (atomOwner ⟨9910,by decide⟩) 136 (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) (⟨142926641,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9910_0_0v (by simp) n9910_0_0t0
private theorem n9910_0_0j1 : SpanFeatureComponent (atomOwner ⟨9910,by decide⟩) 136 (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) (⟨142926641,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9910_0_0v (by simp) n9910_0_0t1
private theorem n9910_0_0j2 : SpanFeatureComponent (atomOwner ⟨9910,by decide⟩) 136 (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) (⟨142926641,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9910_0_0v (by simp) n9910_0_0t2
private theorem n9910_0_0j3 : SpanFeatureComponent (atomOwner ⟨9910,by decide⟩) 136 (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) (⟨142926641,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9910_0_0v (by simp) n9910_0_0t3
private theorem n9910_0_0j5 : SpanFeatureComponent (atomOwner ⟨9910,by decide⟩) 136 (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) (⟨142926641,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9910_0_0v (by simp) n9910_0_0t5
private theorem n9910_0_0j6 : SpanFeatureComponent (atomOwner ⟨9910,by decide⟩) 136 (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) (⟨142926641,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9910_0_0v (fun _ => activeSpan136) n9910_0_0t6
private theorem n9910_0_0j7 : SpanFeatureComponent (atomOwner ⟨9910,by decide⟩) 136 (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) (⟨142926641,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9910_0_0v (by simp) n9910_0_0t7
private theorem n9910_0_0j8 : SpanFeatureComponent (atomOwner ⟨9910,by decide⟩) 136 (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) (⟨142926641,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9910_0_0v (by simp) n9910_0_0t8
private theorem n9910_0_0j9 : SpanFeatureComponent (atomOwner ⟨9910,by decide⟩) 136 (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) (⟨142926641,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9910_0_0v (by simp) n9910_0_0t9
private theorem n9910_0_0j4 : SpanFeatureComponent (atomOwner ⟨9910,by decide⟩) 136 (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) (⟨142926641,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9910_valid endpointValue9911_valid endpointPass9910_4
private theorem n9910_0_0j10 : SpanFeatureComponent (atomOwner ⟨9910,by decide⟩) 136 (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) (⟨142926641,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9910_valid endpointValue9911_valid endpointPass9910_10
theorem atomReplay9910 : Numerics.SpanFeatureBounds (atomOwner ⟨9910,by decide⟩) (atomSpan ⟨9910,by decide⟩) (atomLeft ⟨9910,by decide⟩) (atomRight ⟨9910,by decide⟩) := by
  have hs : atomSpan ⟨9910,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9910,by decide⟩ = (⟨30871743607,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9910,by decide⟩ = (⟨142926641,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9910_0_0j0
  · exact n9910_0_0j1
  · exact n9910_0_0j2
  · exact n9910_0_0j3
  · exact n9910_0_0j4
  · exact n9910_0_0j5
  · exact n9910_0_0j6
  · exact n9910_0_0j7
  · exact n9910_0_0j8
  · exact n9910_0_0j9
  · exact n9910_0_0j10
private theorem n9911_0_0j0 : SpanFeatureComponent (atomOwner ⟨9911,by decide⟩) 136 (⟨142926641,209715200,by decide,by decide⟩ : ℚ) (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9911_0_0v (by simp) n9911_0_0t0
private theorem n9911_0_0j1 : SpanFeatureComponent (atomOwner ⟨9911,by decide⟩) 136 (⟨142926641,209715200,by decide,by decide⟩ : ℚ) (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9911_0_0v (by simp) n9911_0_0t1
private theorem n9911_0_0j2 : SpanFeatureComponent (atomOwner ⟨9911,by decide⟩) 136 (⟨142926641,209715200,by decide,by decide⟩ : ℚ) (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9911_0_0v (by simp) n9911_0_0t2
private theorem n9911_0_0j3 : SpanFeatureComponent (atomOwner ⟨9911,by decide⟩) 136 (⟨142926641,209715200,by decide,by decide⟩ : ℚ) (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9911_0_0v (by simp) n9911_0_0t3
private theorem n9911_0_0j5 : SpanFeatureComponent (atomOwner ⟨9911,by decide⟩) 136 (⟨142926641,209715200,by decide,by decide⟩ : ℚ) (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9911_0_0v (by simp) n9911_0_0t5
private theorem n9911_0_0j6 : SpanFeatureComponent (atomOwner ⟨9911,by decide⟩) 136 (⟨142926641,209715200,by decide,by decide⟩ : ℚ) (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9911_0_0v (fun _ => activeSpan136) n9911_0_0t6
private theorem n9911_0_0j7 : SpanFeatureComponent (atomOwner ⟨9911,by decide⟩) 136 (⟨142926641,209715200,by decide,by decide⟩ : ℚ) (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9911_0_0v (by simp) n9911_0_0t7
private theorem n9911_0_0j8 : SpanFeatureComponent (atomOwner ⟨9911,by decide⟩) 136 (⟨142926641,209715200,by decide,by decide⟩ : ℚ) (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9911_0_0v (by simp) n9911_0_0t8
private theorem n9911_0_0j9 : SpanFeatureComponent (atomOwner ⟨9911,by decide⟩) 136 (⟨142926641,209715200,by decide,by decide⟩ : ℚ) (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9911_0_0v (by simp) n9911_0_0t9
private theorem n9911_0_0j4 : SpanFeatureComponent (atomOwner ⟨9911,by decide⟩) 136 (⟨142926641,209715200,by decide,by decide⟩ : ℚ) (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9911_valid endpointValue9912_valid endpointPass9911_4
private theorem n9911_0_0j10 : SpanFeatureComponent (atomOwner ⟨9911,by decide⟩) 136 (⟨142926641,209715200,by decide,by decide⟩ : ℚ) (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9911_valid endpointValue9912_valid endpointPass9911_10
theorem atomReplay9911 : Numerics.SpanFeatureBounds (atomOwner ⟨9911,by decide⟩) (atomSpan ⟨9911,by decide⟩) (atomLeft ⟨9911,by decide⟩) (atomRight ⟨9911,by decide⟩) := by
  have hs : atomSpan ⟨9911,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9911,by decide⟩ = (⟨142926641,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9911,by decide⟩ = (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9911_0_0j0
  · exact n9911_0_0j1
  · exact n9911_0_0j2
  · exact n9911_0_0j3
  · exact n9911_0_0j4
  · exact n9911_0_0j5
  · exact n9911_0_0j6
  · exact n9911_0_0j7
  · exact n9911_0_0j8
  · exact n9911_0_0j9
  · exact n9911_0_0j10
private theorem n9912_0_0j0 : SpanFeatureComponent (atomOwner ⟨9912,by decide⟩) 136 (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) (⟨482390281,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9912_0_0v (by simp) n9912_0_0t0
private theorem n9912_0_0j1 : SpanFeatureComponent (atomOwner ⟨9912,by decide⟩) 136 (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) (⟨482390281,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9912_0_0v (by simp) n9912_0_0t1
private theorem n9912_0_0j2 : SpanFeatureComponent (atomOwner ⟨9912,by decide⟩) 136 (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) (⟨482390281,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9912_0_0v (by simp) n9912_0_0t2
private theorem n9912_0_0j3 : SpanFeatureComponent (atomOwner ⟨9912,by decide⟩) 136 (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) (⟨482390281,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9912_0_0v (by simp) n9912_0_0t3
private theorem n9912_0_0j5 : SpanFeatureComponent (atomOwner ⟨9912,by decide⟩) 136 (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) (⟨482390281,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9912_0_0v (by simp) n9912_0_0t5
private theorem n9912_0_0j6 : SpanFeatureComponent (atomOwner ⟨9912,by decide⟩) 136 (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) (⟨482390281,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9912_0_0v (fun _ => activeSpan136) n9912_0_0t6
private theorem n9912_0_0j7 : SpanFeatureComponent (atomOwner ⟨9912,by decide⟩) 136 (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) (⟨482390281,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9912_0_0v (by simp) n9912_0_0t7
private theorem n9912_0_0j8 : SpanFeatureComponent (atomOwner ⟨9912,by decide⟩) 136 (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) (⟨482390281,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9912_0_0v (by simp) n9912_0_0t8
private theorem n9912_0_0j9 : SpanFeatureComponent (atomOwner ⟨9912,by decide⟩) 136 (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) (⟨482390281,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9912_0_0v (by simp) n9912_0_0t9
private theorem n9912_0_0j4 : SpanFeatureComponent (atomOwner ⟨9912,by decide⟩) 136 (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) (⟨482390281,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9912_valid endpointValue9913_valid endpointPass9912_4
private theorem n9912_0_0j10 : SpanFeatureComponent (atomOwner ⟨9912,by decide⟩) 136 (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) (⟨482390281,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9912_valid endpointValue9913_valid endpointPass9912_10
theorem atomReplay9912 : Numerics.SpanFeatureBounds (atomOwner ⟨9912,by decide⟩) (atomSpan ⟨9912,by decide⟩) (atomLeft ⟨9912,by decide⟩) (atomRight ⟨9912,by decide⟩) := by
  have hs : atomSpan ⟨9912,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9912,by decide⟩ = (⟨30872565917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9912,by decide⟩ = (⟨482390281,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9912_0_0j0
  · exact n9912_0_0j1
  · exact n9912_0_0j2
  · exact n9912_0_0j3
  · exact n9912_0_0j4
  · exact n9912_0_0j5
  · exact n9912_0_0j6
  · exact n9912_0_0j7
  · exact n9912_0_0j8
  · exact n9912_0_0j9
  · exact n9912_0_0j10
private theorem n9913_0_0j0 : SpanFeatureComponent (atomOwner ⟨9913,by decide⟩) 136 (⟨482390281,707788800,by decide,by decide⟩ : ℚ) (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9913_0_0v (by simp) n9913_0_0t0
private theorem n9913_0_0j1 : SpanFeatureComponent (atomOwner ⟨9913,by decide⟩) 136 (⟨482390281,707788800,by decide,by decide⟩ : ℚ) (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9913_0_0v (by simp) n9913_0_0t1
private theorem n9913_0_0j2 : SpanFeatureComponent (atomOwner ⟨9913,by decide⟩) 136 (⟨482390281,707788800,by decide,by decide⟩ : ℚ) (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9913_0_0v (by simp) n9913_0_0t2
private theorem n9913_0_0j3 : SpanFeatureComponent (atomOwner ⟨9913,by decide⟩) 136 (⟨482390281,707788800,by decide,by decide⟩ : ℚ) (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9913_0_0v (by simp) n9913_0_0t3
private theorem n9913_0_0j5 : SpanFeatureComponent (atomOwner ⟨9913,by decide⟩) 136 (⟨482390281,707788800,by decide,by decide⟩ : ℚ) (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9913_0_0v (by simp) n9913_0_0t5
private theorem n9913_0_0j6 : SpanFeatureComponent (atomOwner ⟨9913,by decide⟩) 136 (⟨482390281,707788800,by decide,by decide⟩ : ℚ) (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9913_0_0v (fun _ => activeSpan136) n9913_0_0t6
private theorem n9913_0_0j7 : SpanFeatureComponent (atomOwner ⟨9913,by decide⟩) 136 (⟨482390281,707788800,by decide,by decide⟩ : ℚ) (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9913_0_0v (by simp) n9913_0_0t7
private theorem n9913_0_0j8 : SpanFeatureComponent (atomOwner ⟨9913,by decide⟩) 136 (⟨482390281,707788800,by decide,by decide⟩ : ℚ) (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9913_0_0v (by simp) n9913_0_0t8
private theorem n9913_0_0j9 : SpanFeatureComponent (atomOwner ⟨9913,by decide⟩) 136 (⟨482390281,707788800,by decide,by decide⟩ : ℚ) (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9913_0_0v (by simp) n9913_0_0t9
private theorem n9913_0_0j4 : SpanFeatureComponent (atomOwner ⟨9913,by decide⟩) 136 (⟨482390281,707788800,by decide,by decide⟩ : ℚ) (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9913_valid endpointValue9914_valid endpointPass9913_4
private theorem n9913_0_0j10 : SpanFeatureComponent (atomOwner ⟨9913,by decide⟩) 136 (⟨482390281,707788800,by decide,by decide⟩ : ℚ) (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9913_valid endpointValue9914_valid endpointPass9913_10
theorem atomReplay9913 : Numerics.SpanFeatureBounds (atomOwner ⟨9913,by decide⟩) (atomSpan ⟨9913,by decide⟩) (atomLeft ⟨9913,by decide⟩) (atomRight ⟨9913,by decide⟩) := by
  have hs : atomSpan ⟨9913,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9913,by decide⟩ = (⟨482390281,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9913,by decide⟩ = (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9913_0_0j0
  · exact n9913_0_0j1
  · exact n9913_0_0j2
  · exact n9913_0_0j3
  · exact n9913_0_0j4
  · exact n9913_0_0j5
  · exact n9913_0_0j6
  · exact n9913_0_0j7
  · exact n9913_0_0j8
  · exact n9913_0_0j9
  · exact n9913_0_0j10
private theorem n9914_0_0j0 : SpanFeatureComponent (atomOwner ⟨9914,by decide⟩) 136 (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9914_0_0v (by simp) n9914_0_0t0
private theorem n9914_0_0j1 : SpanFeatureComponent (atomOwner ⟨9914,by decide⟩) 136 (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9914_0_0v (by simp) n9914_0_0t1
private theorem n9914_0_0j2 : SpanFeatureComponent (atomOwner ⟨9914,by decide⟩) 136 (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9914_0_0v (by simp) n9914_0_0t2
private theorem n9914_0_0j3 : SpanFeatureComponent (atomOwner ⟨9914,by decide⟩) 136 (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9914_0_0v (by simp) n9914_0_0t3
private theorem n9914_0_0j5 : SpanFeatureComponent (atomOwner ⟨9914,by decide⟩) 136 (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9914_0_0v (by simp) n9914_0_0t5
private theorem n9914_0_0j6 : SpanFeatureComponent (atomOwner ⟨9914,by decide⟩) 136 (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9914_0_0v (fun _ => activeSpan136) n9914_0_0t6
private theorem n9914_0_0j7 : SpanFeatureComponent (atomOwner ⟨9914,by decide⟩) 136 (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9914_0_0v (by simp) n9914_0_0t7
private theorem n9914_0_0j8 : SpanFeatureComponent (atomOwner ⟨9914,by decide⟩) 136 (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9914_0_0v (by simp) n9914_0_0t8
private theorem n9914_0_0j9 : SpanFeatureComponent (atomOwner ⟨9914,by decide⟩) 136 (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9914_0_0v (by simp) n9914_0_0t9
private theorem n9914_0_0j4 : SpanFeatureComponent (atomOwner ⟨9914,by decide⟩) 136 (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9914_valid endpointValue9915_valid endpointPass9914_4
private theorem n9914_0_0j10 : SpanFeatureComponent (atomOwner ⟨9914,by decide⟩) 136 (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9914_valid endpointValue9915_valid endpointPass9914_10
theorem atomReplay9914 : Numerics.SpanFeatureBounds (atomOwner ⟨9914,by decide⟩) (atomSpan ⟨9914,by decide⟩) (atomLeft ⟨9914,by decide⟩) (atomRight ⟨9914,by decide⟩) := by
  have hs : atomSpan ⟨9914,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9914,by decide⟩ = (⟨1143458913,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9914,by decide⟩ = (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9914_0_0j0
  · exact n9914_0_0j1
  · exact n9914_0_0j2
  · exact n9914_0_0j3
  · exact n9914_0_0j4
  · exact n9914_0_0j5
  · exact n9914_0_0j6
  · exact n9914_0_0j7
  · exact n9914_0_0j8
  · exact n9914_0_0j9
  · exact n9914_0_0j10
private theorem n9915_0_0j0 : SpanFeatureComponent (atomOwner ⟨9915,by decide⟩) 136 (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9915_0_0v (by simp) n9915_0_0t0
private theorem n9915_0_0j1 : SpanFeatureComponent (atomOwner ⟨9915,by decide⟩) 136 (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9915_0_0v (by simp) n9915_0_0t1
private theorem n9915_0_0j2 : SpanFeatureComponent (atomOwner ⟨9915,by decide⟩) 136 (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9915_0_0v (by simp) n9915_0_0t2
private theorem n9915_0_0j3 : SpanFeatureComponent (atomOwner ⟨9915,by decide⟩) 136 (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9915_0_0v (by simp) n9915_0_0t3
private theorem n9915_0_0j5 : SpanFeatureComponent (atomOwner ⟨9915,by decide⟩) 136 (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9915_0_0v (by simp) n9915_0_0t5
private theorem n9915_0_0j6 : SpanFeatureComponent (atomOwner ⟨9915,by decide⟩) 136 (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9915_0_0v (fun _ => activeSpan136) n9915_0_0t6
private theorem n9915_0_0j7 : SpanFeatureComponent (atomOwner ⟨9915,by decide⟩) 136 (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9915_0_0v (by simp) n9915_0_0t7
private theorem n9915_0_0j8 : SpanFeatureComponent (atomOwner ⟨9915,by decide⟩) 136 (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9915_0_0v (by simp) n9915_0_0t8
private theorem n9915_0_0j9 : SpanFeatureComponent (atomOwner ⟨9915,by decide⟩) 136 (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9915_0_0v (by simp) n9915_0_0t9
private theorem n9915_0_0j4 : SpanFeatureComponent (atomOwner ⟨9915,by decide⟩) 136 (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9915_valid endpointValue9916_valid endpointPass9915_4
private theorem n9915_0_0j10 : SpanFeatureComponent (atomOwner ⟨9915,by decide⟩) 136 (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9915_valid endpointValue9916_valid endpointPass9915_10
theorem atomReplay9915 : Numerics.SpanFeatureBounds (atomOwner ⟨9915,by decide⟩) (atomSpan ⟨9915,by decide⟩) (atomLeft ⟨9915,by decide⟩) (atomRight ⟨9915,by decide⟩) := by
  have hs : atomSpan ⟨9915,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9915,by decide⟩ = (⟨3859225489,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9915,by decide⟩ = (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9915_0_0j0
  · exact n9915_0_0j1
  · exact n9915_0_0j2
  · exact n9915_0_0j3
  · exact n9915_0_0j4
  · exact n9915_0_0j5
  · exact n9915_0_0j6
  · exact n9915_0_0j7
  · exact n9915_0_0j8
  · exact n9915_0_0j9
  · exact n9915_0_0j10
private theorem n9916_0_0j0 : SpanFeatureComponent (atomOwner ⟨9916,by decide⟩) 136 (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) (⟨34897,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9916_0_0v (by simp) n9916_0_0t0
private theorem n9916_0_0j1 : SpanFeatureComponent (atomOwner ⟨9916,by decide⟩) 136 (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) (⟨34897,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9916_0_0v (by simp) n9916_0_0t1
private theorem n9916_0_0j2 : SpanFeatureComponent (atomOwner ⟨9916,by decide⟩) 136 (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) (⟨34897,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9916_0_0v (by simp) n9916_0_0t2
private theorem n9916_0_0j3 : SpanFeatureComponent (atomOwner ⟨9916,by decide⟩) 136 (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) (⟨34897,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9916_0_0v (by simp) n9916_0_0t3
private theorem n9916_0_0j5 : SpanFeatureComponent (atomOwner ⟨9916,by decide⟩) 136 (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) (⟨34897,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9916_0_0v (by simp) n9916_0_0t5
private theorem n9916_0_0j6 : SpanFeatureComponent (atomOwner ⟨9916,by decide⟩) 136 (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) (⟨34897,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9916_0_0v (fun _ => activeSpan136) n9916_0_0t6
private theorem n9916_0_0j7 : SpanFeatureComponent (atomOwner ⟨9916,by decide⟩) 136 (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) (⟨34897,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9916_0_0v (by simp) n9916_0_0t7
private theorem n9916_0_0j8 : SpanFeatureComponent (atomOwner ⟨9916,by decide⟩) 136 (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) (⟨34897,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9916_0_0v (by simp) n9916_0_0t8
private theorem n9916_0_0j9 : SpanFeatureComponent (atomOwner ⟨9916,by decide⟩) 136 (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) (⟨34897,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9916_0_0v (by simp) n9916_0_0t9
private theorem n9916_0_0j4 : SpanFeatureComponent (atomOwner ⟨9916,by decide⟩) 136 (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) (⟨34897,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9916_valid endpointValue9917_valid endpointPass9916_4
private theorem n9916_0_0j10 : SpanFeatureComponent (atomOwner ⟨9916,by decide⟩) 136 (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) (⟨34897,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9916_valid endpointValue9917_valid endpointPass9916_10
theorem atomReplay9916 : Numerics.SpanFeatureBounds (atomOwner ⟨9916,by decide⟩) (atomSpan ⟨9916,by decide⟩) (atomLeft ⟨9916,by decide⟩) (atomRight ⟨9916,by decide⟩) := by
  have hs : atomSpan ⟨9916,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9916,by decide⟩ = (⟨30874217761,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9916,by decide⟩ = (⟨34897,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9916_0_0j0
  · exact n9916_0_0j1
  · exact n9916_0_0j2
  · exact n9916_0_0j3
  · exact n9916_0_0j4
  · exact n9916_0_0j5
  · exact n9916_0_0j6
  · exact n9916_0_0j7
  · exact n9916_0_0j8
  · exact n9916_0_0j9
  · exact n9916_0_0j10
private theorem n9917_0_0j0 : SpanFeatureComponent (atomOwner ⟨9917,by decide⟩) 136 (⟨34897,51200,by decide,by decide⟩ : ℚ) (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9917_0_0v (by simp) n9917_0_0t0
private theorem n9917_0_0j1 : SpanFeatureComponent (atomOwner ⟨9917,by decide⟩) 136 (⟨34897,51200,by decide,by decide⟩ : ℚ) (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9917_0_0v (by simp) n9917_0_0t1
private theorem n9917_0_0j2 : SpanFeatureComponent (atomOwner ⟨9917,by decide⟩) 136 (⟨34897,51200,by decide,by decide⟩ : ℚ) (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9917_0_0v (by simp) n9917_0_0t2
private theorem n9917_0_0j3 : SpanFeatureComponent (atomOwner ⟨9917,by decide⟩) 136 (⟨34897,51200,by decide,by decide⟩ : ℚ) (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9917_0_0v (by simp) n9917_0_0t3
private theorem n9917_0_0j5 : SpanFeatureComponent (atomOwner ⟨9917,by decide⟩) 136 (⟨34897,51200,by decide,by decide⟩ : ℚ) (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9917_0_0v (by simp) n9917_0_0t5
private theorem n9917_0_0j6 : SpanFeatureComponent (atomOwner ⟨9917,by decide⟩) 136 (⟨34897,51200,by decide,by decide⟩ : ℚ) (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9917_0_0v (fun _ => activeSpan136) n9917_0_0t6
private theorem n9917_0_0j7 : SpanFeatureComponent (atomOwner ⟨9917,by decide⟩) 136 (⟨34897,51200,by decide,by decide⟩ : ℚ) (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9917_0_0v (by simp) n9917_0_0t7
private theorem n9917_0_0j8 : SpanFeatureComponent (atomOwner ⟨9917,by decide⟩) 136 (⟨34897,51200,by decide,by decide⟩ : ℚ) (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9917_0_0v (by simp) n9917_0_0t8
private theorem n9917_0_0j9 : SpanFeatureComponent (atomOwner ⟨9917,by decide⟩) 136 (⟨34897,51200,by decide,by decide⟩ : ℚ) (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9917_0_0v (by simp) n9917_0_0t9
private theorem n9917_0_0j4 : SpanFeatureComponent (atomOwner ⟨9917,by decide⟩) 136 (⟨34897,51200,by decide,by decide⟩ : ℚ) (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9917_valid endpointValue9918_valid endpointPass9917_4
private theorem n9917_0_0j10 : SpanFeatureComponent (atomOwner ⟨9917,by decide⟩) 136 (⟨34897,51200,by decide,by decide⟩ : ℚ) (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9917_valid endpointValue9918_valid endpointPass9917_10
theorem atomReplay9917 : Numerics.SpanFeatureBounds (atomOwner ⟨9917,by decide⟩) (atomSpan ⟨9917,by decide⟩) (atomLeft ⟨9917,by decide⟩) (atomRight ⟨9917,by decide⟩) := by
  have hs : atomSpan ⟨9917,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9917,by decide⟩ = (⟨34897,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9917,by decide⟩ = (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9917_0_0j0
  · exact n9917_0_0j1
  · exact n9917_0_0j2
  · exact n9917_0_0j3
  · exact n9917_0_0j4
  · exact n9917_0_0j5
  · exact n9917_0_0j6
  · exact n9917_0_0j7
  · exact n9917_0_0j8
  · exact n9917_0_0j9
  · exact n9917_0_0j10
private theorem n9918_0_0j0 : SpanFeatureComponent (atomOwner ⟨9918,by decide⟩) 136 (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9918_0_0v (by simp) n9918_0_0t0
private theorem n9918_0_0j1 : SpanFeatureComponent (atomOwner ⟨9918,by decide⟩) 136 (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9918_0_0v (by simp) n9918_0_0t1
private theorem n9918_0_0j2 : SpanFeatureComponent (atomOwner ⟨9918,by decide⟩) 136 (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9918_0_0v (by simp) n9918_0_0t2
private theorem n9918_0_0j3 : SpanFeatureComponent (atomOwner ⟨9918,by decide⟩) 136 (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9918_0_0v (by simp) n9918_0_0t3
private theorem n9918_0_0j5 : SpanFeatureComponent (atomOwner ⟨9918,by decide⟩) 136 (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9918_0_0v (by simp) n9918_0_0t5
private theorem n9918_0_0j6 : SpanFeatureComponent (atomOwner ⟨9918,by decide⟩) 136 (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9918_0_0v (fun _ => activeSpan136) n9918_0_0t6
private theorem n9918_0_0j7 : SpanFeatureComponent (atomOwner ⟨9918,by decide⟩) 136 (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9918_0_0v (by simp) n9918_0_0t7
private theorem n9918_0_0j8 : SpanFeatureComponent (atomOwner ⟨9918,by decide⟩) 136 (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9918_0_0v (by simp) n9918_0_0t8
private theorem n9918_0_0j9 : SpanFeatureComponent (atomOwner ⟨9918,by decide⟩) 136 (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9918_0_0v (by simp) n9918_0_0t9
private theorem n9918_0_0j4 : SpanFeatureComponent (atomOwner ⟨9918,by decide⟩) 136 (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9918_valid endpointValue9919_valid endpointPass9918_4
private theorem n9918_0_0j10 : SpanFeatureComponent (atomOwner ⟨9918,by decide⟩) 136 (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9918_valid endpointValue9919_valid endpointPass9918_10
theorem atomReplay9918 : Numerics.SpanFeatureBounds (atomOwner ⟨9918,by decide⟩) (atomSpan ⟨9918,by decide⟩) (atomLeft ⟨9918,by decide⟩) (atomRight ⟨9918,by decide⟩) := by
  have hs : atomSpan ⟨9918,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9918,by decide⟩ = (⟨30875047199,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9918,by decide⟩ = (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9918_0_0j0
  · exact n9918_0_0j1
  · exact n9918_0_0j2
  · exact n9918_0_0j3
  · exact n9918_0_0j4
  · exact n9918_0_0j5
  · exact n9918_0_0j6
  · exact n9918_0_0j7
  · exact n9918_0_0j8
  · exact n9918_0_0j9
  · exact n9918_0_0j10
private theorem n9919_0_0j0 : SpanFeatureComponent (atomOwner ⟨9919,by decide⟩) 136 (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9919_0_0v (by simp) n9919_0_0t0
private theorem n9919_0_0j1 : SpanFeatureComponent (atomOwner ⟨9919,by decide⟩) 136 (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9919_0_0v (by simp) n9919_0_0t1
private theorem n9919_0_0j2 : SpanFeatureComponent (atomOwner ⟨9919,by decide⟩) 136 (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9919_0_0v (by simp) n9919_0_0t2
private theorem n9919_0_0j3 : SpanFeatureComponent (atomOwner ⟨9919,by decide⟩) 136 (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9919_0_0v (by simp) n9919_0_0t3
private theorem n9919_0_0j5 : SpanFeatureComponent (atomOwner ⟨9919,by decide⟩) 136 (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9919_0_0v (by simp) n9919_0_0t5
private theorem n9919_0_0j6 : SpanFeatureComponent (atomOwner ⟨9919,by decide⟩) 136 (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9919_0_0v (fun _ => activeSpan136) n9919_0_0t6
private theorem n9919_0_0j7 : SpanFeatureComponent (atomOwner ⟨9919,by decide⟩) 136 (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9919_0_0v (by simp) n9919_0_0t7
private theorem n9919_0_0j8 : SpanFeatureComponent (atomOwner ⟨9919,by decide⟩) 136 (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9919_0_0v (by simp) n9919_0_0t8
private theorem n9919_0_0j9 : SpanFeatureComponent (atomOwner ⟨9919,by decide⟩) 136 (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9919_0_0v (by simp) n9919_0_0t9
private theorem n9919_0_0j4 : SpanFeatureComponent (atomOwner ⟨9919,by decide⟩) 136 (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9919_valid endpointValue9920_valid endpointPass9919_4
private theorem n9919_0_0j10 : SpanFeatureComponent (atomOwner ⟨9919,by decide⟩) 136 (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9919_valid endpointValue9920_valid endpointPass9919_10
theorem atomReplay9919 : Numerics.SpanFeatureBounds (atomOwner ⟨9919,by decide⟩) (atomSpan ⟨9919,by decide⟩) (atomLeft ⟨9919,by decide⟩) (atomRight ⟨9919,by decide⟩) := by
  have hs : atomSpan ⟨9919,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9919,by decide⟩ = (⟨3859432847,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9919,by decide⟩ = (⟨1143551071,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9919_0_0j0
  · exact n9919_0_0j1
  · exact n9919_0_0j2
  · exact n9919_0_0j3
  · exact n9919_0_0j4
  · exact n9919_0_0j5
  · exact n9919_0_0j6
  · exact n9919_0_0j7
  · exact n9919_0_0j8
  · exact n9919_0_0j9
  · exact n9919_0_0j10

theorem replayPart309 : CoversIndices AtomReplayed 9888 9920 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9888 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9888
  · intro h
    exact atomReplay9889
  · intro h
    exact atomReplay9890
  · intro h
    exact atomReplay9891
  · intro h
    exact atomReplay9892
  · intro h
    exact atomReplay9893
  · intro h
    exact atomReplay9894
  · intro h
    exact atomReplay9895
  · intro h
    exact atomReplay9896
  · intro h
    exact atomReplay9897
  · intro h
    exact atomReplay9898
  · intro h
    exact atomReplay9899
  · intro h
    exact atomReplay9900
  · intro h
    exact atomReplay9901
  · intro h
    exact atomReplay9902
  · intro h
    exact atomReplay9903
  · intro h
    exact atomReplay9904
  · intro h
    exact atomReplay9905
  · intro h
    exact atomReplay9906
  · intro h
    exact atomReplay9907
  · intro h
    exact atomReplay9908
  · intro h
    exact atomReplay9909
  · intro h
    exact atomReplay9910
  · intro h
    exact atomReplay9911
  · intro h
    exact atomReplay9912
  · intro h
    exact atomReplay9913
  · intro h
    exact atomReplay9914
  · intro h
    exact atomReplay9915
  · intro h
    exact atomReplay9916
  · intro h
    exact atomReplay9917
  · intro h
    exact atomReplay9918
  · intro h
    exact atomReplay9919
end Frankl.CertificateFeature
