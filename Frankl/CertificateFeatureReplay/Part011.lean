import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part011
import Frankl.CertificateFeatureReplay.Part009
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n352_0_0j0 : SpanFeatureComponent (atomOwner ⟨352,by decide⟩) 0 (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) (⟨462973,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n352_0_0v (by simp) n352_0_0t0
private theorem n352_0_0j1 : SpanFeatureComponent (atomOwner ⟨352,by decide⟩) 0 (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) (⟨462973,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n352_0_0v (by simp) n352_0_0t1
private theorem n352_0_0j2 : SpanFeatureComponent (atomOwner ⟨352,by decide⟩) 0 (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) (⟨462973,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n352_0_0v (by simp) n352_0_0t2
private theorem n352_0_0j3 : SpanFeatureComponent (atomOwner ⟨352,by decide⟩) 0 (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) (⟨462973,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n352_0_0v (by simp) n352_0_0t3
private theorem n352_0_0j5 : SpanFeatureComponent (atomOwner ⟨352,by decide⟩) 0 (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) (⟨462973,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n352_0_0v (by simp) n352_0_0t5
private theorem n352_0_0j6 : SpanFeatureComponent (atomOwner ⟨352,by decide⟩) 0 (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) (⟨462973,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n352_0_0v (fun _ => activeSpan0) n352_0_0t6
private theorem n352_0_0j7 : SpanFeatureComponent (atomOwner ⟨352,by decide⟩) 0 (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) (⟨462973,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n352_0_0v (by simp) n352_0_0t7
private theorem n352_0_0j8 : SpanFeatureComponent (atomOwner ⟨352,by decide⟩) 0 (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) (⟨462973,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n352_0_0v (by simp) n352_0_0t8
private theorem n352_0_0j9 : SpanFeatureComponent (atomOwner ⟨352,by decide⟩) 0 (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) (⟨462973,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n352_0_0v (by simp) n352_0_0t9
private theorem n352_0_0j4 : SpanFeatureComponent (atomOwner ⟨352,by decide⟩) 0 (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) (⟨462973,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue352_valid endpointValue353_valid endpointPass352_4
private theorem n352_0_0j10 : SpanFeatureComponent (atomOwner ⟨352,by decide⟩) 0 (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) (⟨462973,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue352_valid endpointValue353_valid endpointPass352_10
theorem atomReplay352 : Numerics.SpanFeatureBounds (atomOwner ⟨352,by decide⟩) (atomSpan ⟨352,by decide⟩) (atomLeft ⟨352,by decide⟩) (atomRight ⟨352,by decide⟩) := by
  have hs : atomSpan ⟨352,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨352,by decide⟩ = (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨352,by decide⟩ = (⟨462973,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n352_0_0j0
  · exact n352_0_0j1
  · exact n352_0_0j2
  · exact n352_0_0j3
  · exact n352_0_0j4
  · exact n352_0_0j5
  · exact n352_0_0j6
  · exact n352_0_0j7
  · exact n352_0_0j8
  · exact n352_0_0j9
  · exact n352_0_0j10
private theorem n353_0_0j0 : SpanFeatureComponent (atomOwner ⟨353,by decide⟩) 0 (⟨462973,209715200,by decide,by decide⟩ : ℚ) (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n353_0_0v (by simp) n353_0_0t0
private theorem n353_0_0j1 : SpanFeatureComponent (atomOwner ⟨353,by decide⟩) 0 (⟨462973,209715200,by decide,by decide⟩ : ℚ) (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n353_0_0v (by simp) n353_0_0t1
private theorem n353_0_0j2 : SpanFeatureComponent (atomOwner ⟨353,by decide⟩) 0 (⟨462973,209715200,by decide,by decide⟩ : ℚ) (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n353_0_0v (by simp) n353_0_0t2
private theorem n353_0_0j3 : SpanFeatureComponent (atomOwner ⟨353,by decide⟩) 0 (⟨462973,209715200,by decide,by decide⟩ : ℚ) (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n353_0_0v (by simp) n353_0_0t3
private theorem n353_0_0j5 : SpanFeatureComponent (atomOwner ⟨353,by decide⟩) 0 (⟨462973,209715200,by decide,by decide⟩ : ℚ) (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n353_0_0v (by simp) n353_0_0t5
private theorem n353_0_0j6 : SpanFeatureComponent (atomOwner ⟨353,by decide⟩) 0 (⟨462973,209715200,by decide,by decide⟩ : ℚ) (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n353_0_0v (fun _ => activeSpan0) n353_0_0t6
private theorem n353_0_0j7 : SpanFeatureComponent (atomOwner ⟨353,by decide⟩) 0 (⟨462973,209715200,by decide,by decide⟩ : ℚ) (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n353_0_0v (by simp) n353_0_0t7
private theorem n353_0_0j8 : SpanFeatureComponent (atomOwner ⟨353,by decide⟩) 0 (⟨462973,209715200,by decide,by decide⟩ : ℚ) (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n353_0_0v (by simp) n353_0_0t8
private theorem n353_0_0j9 : SpanFeatureComponent (atomOwner ⟨353,by decide⟩) 0 (⟨462973,209715200,by decide,by decide⟩ : ℚ) (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n353_0_0v (by simp) n353_0_0t9
private theorem n353_0_0j4 : SpanFeatureComponent (atomOwner ⟨353,by decide⟩) 0 (⟨462973,209715200,by decide,by decide⟩ : ℚ) (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue353_valid endpointValue354_valid endpointPass353_4
private theorem n353_0_0j10 : SpanFeatureComponent (atomOwner ⟨353,by decide⟩) 0 (⟨462973,209715200,by decide,by decide⟩ : ℚ) (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue353_valid endpointValue354_valid endpointPass353_10
theorem atomReplay353 : Numerics.SpanFeatureBounds (atomOwner ⟨353,by decide⟩) (atomSpan ⟨353,by decide⟩) (atomLeft ⟨353,by decide⟩) (atomRight ⟨353,by decide⟩) := by
  have hs : atomSpan ⟨353,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨353,by decide⟩ = (⟨462973,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨353,by decide⟩ = (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n353_0_0j0
  · exact n353_0_0j1
  · exact n353_0_0j2
  · exact n353_0_0j3
  · exact n353_0_0j4
  · exact n353_0_0j5
  · exact n353_0_0j6
  · exact n353_0_0j7
  · exact n353_0_0j8
  · exact n353_0_0j9
  · exact n353_0_0j10
private theorem n354_0_0j0 : SpanFeatureComponent (atomOwner ⟨354,by decide⟩) 0 (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) (⟨1576279,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n354_0_0v (by simp) n354_0_0t0
private theorem n354_0_0j1 : SpanFeatureComponent (atomOwner ⟨354,by decide⟩) 0 (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) (⟨1576279,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n354_0_0v (by simp) n354_0_0t1
private theorem n354_0_0j2 : SpanFeatureComponent (atomOwner ⟨354,by decide⟩) 0 (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) (⟨1576279,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n354_0_0v (by simp) n354_0_0t2
private theorem n354_0_0j3 : SpanFeatureComponent (atomOwner ⟨354,by decide⟩) 0 (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) (⟨1576279,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n354_0_0v (by simp) n354_0_0t3
private theorem n354_0_0j5 : SpanFeatureComponent (atomOwner ⟨354,by decide⟩) 0 (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) (⟨1576279,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n354_0_0v (by simp) n354_0_0t5
private theorem n354_0_0j6 : SpanFeatureComponent (atomOwner ⟨354,by decide⟩) 0 (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) (⟨1576279,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n354_0_0v (fun _ => activeSpan0) n354_0_0t6
private theorem n354_0_0j7 : SpanFeatureComponent (atomOwner ⟨354,by decide⟩) 0 (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) (⟨1576279,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n354_0_0v (by simp) n354_0_0t7
private theorem n354_0_0j8 : SpanFeatureComponent (atomOwner ⟨354,by decide⟩) 0 (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) (⟨1576279,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n354_0_0v (by simp) n354_0_0t8
private theorem n354_0_0j9 : SpanFeatureComponent (atomOwner ⟨354,by decide⟩) 0 (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) (⟨1576279,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n354_0_0v (by simp) n354_0_0t9
private theorem n354_0_0j4 : SpanFeatureComponent (atomOwner ⟨354,by decide⟩) 0 (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) (⟨1576279,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue354_valid endpointValue355_valid endpointPass354_4
private theorem n354_0_0j10 : SpanFeatureComponent (atomOwner ⟨354,by decide⟩) 0 (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) (⟨1576279,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue354_valid endpointValue355_valid endpointPass354_10
theorem atomReplay354 : Numerics.SpanFeatureBounds (atomOwner ⟨354,by decide⟩) (atomSpan ⟨354,by decide⟩) (atomLeft ⟨354,by decide⟩) (atomRight ⟨354,by decide⟩) := by
  have hs : atomSpan ⟨354,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨354,by decide⟩ = (⟨4017677,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨354,by decide⟩ = (⟨1576279,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n354_0_0j0
  · exact n354_0_0j1
  · exact n354_0_0j2
  · exact n354_0_0j3
  · exact n354_0_0j4
  · exact n354_0_0j5
  · exact n354_0_0j6
  · exact n354_0_0j7
  · exact n354_0_0j8
  · exact n354_0_0j9
  · exact n354_0_0j10
private theorem n355_0_0j0 : SpanFeatureComponent (atomOwner ⟨355,by decide⟩) 0 (⟨1576279,707788800,by decide,by decide⟩ : ℚ) (⟨750533,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n355_0_0v (by simp) n355_0_0t0
private theorem n355_0_0j1 : SpanFeatureComponent (atomOwner ⟨355,by decide⟩) 0 (⟨1576279,707788800,by decide,by decide⟩ : ℚ) (⟨750533,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n355_0_0v (by simp) n355_0_0t1
private theorem n355_0_0j2 : SpanFeatureComponent (atomOwner ⟨355,by decide⟩) 0 (⟨1576279,707788800,by decide,by decide⟩ : ℚ) (⟨750533,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n355_0_0v (by simp) n355_0_0t2
private theorem n355_0_0j3 : SpanFeatureComponent (atomOwner ⟨355,by decide⟩) 0 (⟨1576279,707788800,by decide,by decide⟩ : ℚ) (⟨750533,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n355_0_0v (by simp) n355_0_0t3
private theorem n355_0_0j5 : SpanFeatureComponent (atomOwner ⟨355,by decide⟩) 0 (⟨1576279,707788800,by decide,by decide⟩ : ℚ) (⟨750533,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n355_0_0v (by simp) n355_0_0t5
private theorem n355_0_0j6 : SpanFeatureComponent (atomOwner ⟨355,by decide⟩) 0 (⟨1576279,707788800,by decide,by decide⟩ : ℚ) (⟨750533,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n355_0_0v (fun _ => activeSpan0) n355_0_0t6
private theorem n355_0_0j7 : SpanFeatureComponent (atomOwner ⟨355,by decide⟩) 0 (⟨1576279,707788800,by decide,by decide⟩ : ℚ) (⟨750533,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n355_0_0v (by simp) n355_0_0t7
private theorem n355_0_0j8 : SpanFeatureComponent (atomOwner ⟨355,by decide⟩) 0 (⟨1576279,707788800,by decide,by decide⟩ : ℚ) (⟨750533,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n355_0_0v (by simp) n355_0_0t8
private theorem n355_0_0j9 : SpanFeatureComponent (atomOwner ⟨355,by decide⟩) 0 (⟨1576279,707788800,by decide,by decide⟩ : ℚ) (⟨750533,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n355_0_0v (by simp) n355_0_0t9
private theorem n355_0_0j4 : SpanFeatureComponent (atomOwner ⟨355,by decide⟩) 0 (⟨1576279,707788800,by decide,by decide⟩ : ℚ) (⟨750533,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue355_valid endpointValue356_valid endpointPass355_4
private theorem n355_0_0j10 : SpanFeatureComponent (atomOwner ⟨355,by decide⟩) 0 (⟨1576279,707788800,by decide,by decide⟩ : ℚ) (⟨750533,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue355_valid endpointValue356_valid endpointPass355_10
theorem atomReplay355 : Numerics.SpanFeatureBounds (atomOwner ⟨355,by decide⟩) (atomSpan ⟨355,by decide⟩) (atomLeft ⟨355,by decide⟩) (atomRight ⟨355,by decide⟩) := by
  have hs : atomSpan ⟨355,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨355,by decide⟩ = (⟨1576279,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨355,by decide⟩ = (⟨750533,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n355_0_0j0
  · exact n355_0_0j1
  · exact n355_0_0j2
  · exact n355_0_0j3
  · exact n355_0_0j4
  · exact n355_0_0j5
  · exact n355_0_0j6
  · exact n355_0_0j7
  · exact n355_0_0j8
  · exact n355_0_0j9
  · exact n355_0_0j10
private theorem n356_0_0j0 : SpanFeatureComponent (atomOwner ⟨356,by decide⟩) 0 (⟨750533,335544320,by decide,by decide⟩ : ℚ) (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n356_0_0v (by simp) n356_0_0t0
private theorem n356_0_0j1 : SpanFeatureComponent (atomOwner ⟨356,by decide⟩) 0 (⟨750533,335544320,by decide,by decide⟩ : ℚ) (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n356_0_0v (by simp) n356_0_0t1
private theorem n356_0_0j2 : SpanFeatureComponent (atomOwner ⟨356,by decide⟩) 0 (⟨750533,335544320,by decide,by decide⟩ : ℚ) (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n356_0_0v (by simp) n356_0_0t2
private theorem n356_0_0j3 : SpanFeatureComponent (atomOwner ⟨356,by decide⟩) 0 (⟨750533,335544320,by decide,by decide⟩ : ℚ) (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n356_0_0v (by simp) n356_0_0t3
private theorem n356_0_0j5 : SpanFeatureComponent (atomOwner ⟨356,by decide⟩) 0 (⟨750533,335544320,by decide,by decide⟩ : ℚ) (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n356_0_0v (by simp) n356_0_0t5
private theorem n356_0_0j6 : SpanFeatureComponent (atomOwner ⟨356,by decide⟩) 0 (⟨750533,335544320,by decide,by decide⟩ : ℚ) (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n356_0_0v (fun _ => activeSpan0) n356_0_0t6
private theorem n356_0_0j7 : SpanFeatureComponent (atomOwner ⟨356,by decide⟩) 0 (⟨750533,335544320,by decide,by decide⟩ : ℚ) (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n356_0_0v (by simp) n356_0_0t7
private theorem n356_0_0j8 : SpanFeatureComponent (atomOwner ⟨356,by decide⟩) 0 (⟨750533,335544320,by decide,by decide⟩ : ℚ) (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n356_0_0v (by simp) n356_0_0t8
private theorem n356_0_0j9 : SpanFeatureComponent (atomOwner ⟨356,by decide⟩) 0 (⟨750533,335544320,by decide,by decide⟩ : ℚ) (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n356_0_0v (by simp) n356_0_0t9
private theorem n356_0_0j4 : SpanFeatureComponent (atomOwner ⟨356,by decide⟩) 0 (⟨750533,335544320,by decide,by decide⟩ : ℚ) (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue356_valid endpointValue357_valid endpointPass356_4
private theorem n356_0_0j10 : SpanFeatureComponent (atomOwner ⟨356,by decide⟩) 0 (⟨750533,335544320,by decide,by decide⟩ : ℚ) (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue356_valid endpointValue357_valid endpointPass356_10
theorem atomReplay356 : Numerics.SpanFeatureBounds (atomOwner ⟨356,by decide⟩) (atomSpan ⟨356,by decide⟩) (atomLeft ⟨356,by decide⟩) (atomRight ⟨356,by decide⟩) := by
  have hs : atomSpan ⟨356,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨356,by decide⟩ = (⟨750533,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨356,by decide⟩ = (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n356_0_0j0
  · exact n356_0_0j1
  · exact n356_0_0j2
  · exact n356_0_0j3
  · exact n356_0_0j4
  · exact n356_0_0j5
  · exact n356_0_0j6
  · exact n356_0_0j7
  · exact n356_0_0j8
  · exact n356_0_0j9
  · exact n356_0_0j10
private theorem n357_0_0j0 : SpanFeatureComponent (atomOwner ⟨357,by decide⟩) 0 (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n357_0_0v (by simp) n357_0_0t0
private theorem n357_0_0j1 : SpanFeatureComponent (atomOwner ⟨357,by decide⟩) 0 (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n357_0_0v (by simp) n357_0_0t1
private theorem n357_0_0j2 : SpanFeatureComponent (atomOwner ⟨357,by decide⟩) 0 (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n357_0_0v (by simp) n357_0_0t2
private theorem n357_0_0j3 : SpanFeatureComponent (atomOwner ⟨357,by decide⟩) 0 (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n357_0_0v (by simp) n357_0_0t3
private theorem n357_0_0j5 : SpanFeatureComponent (atomOwner ⟨357,by decide⟩) 0 (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n357_0_0v (by simp) n357_0_0t5
private theorem n357_0_0j6 : SpanFeatureComponent (atomOwner ⟨357,by decide⟩) 0 (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n357_0_0v (fun _ => activeSpan0) n357_0_0t6
private theorem n357_0_0j7 : SpanFeatureComponent (atomOwner ⟨357,by decide⟩) 0 (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n357_0_0v (by simp) n357_0_0t7
private theorem n357_0_0j8 : SpanFeatureComponent (atomOwner ⟨357,by decide⟩) 0 (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n357_0_0v (by simp) n357_0_0t8
private theorem n357_0_0j9 : SpanFeatureComponent (atomOwner ⟨357,by decide⟩) 0 (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n357_0_0v (by simp) n357_0_0t9
private theorem n357_0_0j4 : SpanFeatureComponent (atomOwner ⟨357,by decide⟩) 0 (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue357_valid endpointValue358_valid endpointPass357_4
private theorem n357_0_0j10 : SpanFeatureComponent (atomOwner ⟨357,by decide⟩) 0 (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue357_valid endpointValue358_valid endpointPass357_10
theorem atomReplay357 : Numerics.SpanFeatureBounds (atomOwner ⟨357,by decide⟩) (atomSpan ⟨357,by decide⟩) (atomLeft ⟨357,by decide⟩) (atomRight ⟨357,by decide⟩) := by
  have hs : atomSpan ⟨357,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨357,by decide⟩ = (⟨12720277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨357,by decide⟩ = (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n357_0_0j0
  · exact n357_0_0j1
  · exact n357_0_0j2
  · exact n357_0_0j3
  · exact n357_0_0j4
  · exact n357_0_0j5
  · exact n357_0_0j6
  · exact n357_0_0j7
  · exact n357_0_0j8
  · exact n357_0_0j9
  · exact n357_0_0j10
private theorem n358_0_0j0 : SpanFeatureComponent (atomOwner ⟨358,by decide⟩) 0 (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) (⟨297,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n358_0_0v (by simp) n358_0_0t0
private theorem n358_0_0j1 : SpanFeatureComponent (atomOwner ⟨358,by decide⟩) 0 (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) (⟨297,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n358_0_0v (by simp) n358_0_0t1
private theorem n358_0_0j2 : SpanFeatureComponent (atomOwner ⟨358,by decide⟩) 0 (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) (⟨297,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n358_0_0v (by simp) n358_0_0t2
private theorem n358_0_0j3 : SpanFeatureComponent (atomOwner ⟨358,by decide⟩) 0 (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) (⟨297,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n358_0_0v (by simp) n358_0_0t3
private theorem n358_0_0j5 : SpanFeatureComponent (atomOwner ⟨358,by decide⟩) 0 (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) (⟨297,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n358_0_0v (by simp) n358_0_0t5
private theorem n358_0_0j6 : SpanFeatureComponent (atomOwner ⟨358,by decide⟩) 0 (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) (⟨297,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n358_0_0v (fun _ => activeSpan0) n358_0_0t6
private theorem n358_0_0j7 : SpanFeatureComponent (atomOwner ⟨358,by decide⟩) 0 (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) (⟨297,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n358_0_0v (by simp) n358_0_0t7
private theorem n358_0_0j8 : SpanFeatureComponent (atomOwner ⟨358,by decide⟩) 0 (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) (⟨297,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n358_0_0v (by simp) n358_0_0t8
private theorem n358_0_0j9 : SpanFeatureComponent (atomOwner ⟨358,by decide⟩) 0 (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) (⟨297,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n358_0_0v (by simp) n358_0_0t9
private theorem n358_0_0j4 : SpanFeatureComponent (atomOwner ⟨358,by decide⟩) 0 (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) (⟨297,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue358_valid endpointValue359_valid endpointPass358_4
private theorem n358_0_0j10 : SpanFeatureComponent (atomOwner ⟨358,by decide⟩) 0 (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) (⟨297,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue358_valid endpointValue359_valid endpointPass358_10
theorem atomReplay358 : Numerics.SpanFeatureBounds (atomOwner ⟨358,by decide⟩) (atomSpan ⟨358,by decide⟩) (atomLeft ⟨358,by decide⟩) (atomRight ⟨358,by decide⟩) := by
  have hs : atomSpan ⟨358,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨358,by decide⟩ = (⟨102202633,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨358,by decide⟩ = (⟨297,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n358_0_0j0
  · exact n358_0_0j1
  · exact n358_0_0j2
  · exact n358_0_0j3
  · exact n358_0_0j4
  · exact n358_0_0j5
  · exact n358_0_0j6
  · exact n358_0_0j7
  · exact n358_0_0j8
  · exact n358_0_0j9
  · exact n358_0_0j10
private theorem n359_0_0j0 : SpanFeatureComponent (atomOwner ⟨359,by decide⟩) 0 (⟨297,131072,by decide,by decide⟩ : ℚ) (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n359_0_0v (by simp) n359_0_0t0
private theorem n359_0_0j1 : SpanFeatureComponent (atomOwner ⟨359,by decide⟩) 0 (⟨297,131072,by decide,by decide⟩ : ℚ) (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n359_0_0v (by simp) n359_0_0t1
private theorem n359_0_0j2 : SpanFeatureComponent (atomOwner ⟨359,by decide⟩) 0 (⟨297,131072,by decide,by decide⟩ : ℚ) (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n359_0_0v (by simp) n359_0_0t2
private theorem n359_0_0j3 : SpanFeatureComponent (atomOwner ⟨359,by decide⟩) 0 (⟨297,131072,by decide,by decide⟩ : ℚ) (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n359_0_0v (by simp) n359_0_0t3
private theorem n359_0_0j5 : SpanFeatureComponent (atomOwner ⟨359,by decide⟩) 0 (⟨297,131072,by decide,by decide⟩ : ℚ) (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n359_0_0v (by simp) n359_0_0t5
private theorem n359_0_0j6 : SpanFeatureComponent (atomOwner ⟨359,by decide⟩) 0 (⟨297,131072,by decide,by decide⟩ : ℚ) (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n359_0_0v (fun _ => activeSpan0) n359_0_0t6
private theorem n359_0_0j7 : SpanFeatureComponent (atomOwner ⟨359,by decide⟩) 0 (⟨297,131072,by decide,by decide⟩ : ℚ) (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n359_0_0v (by simp) n359_0_0t7
private theorem n359_0_0j8 : SpanFeatureComponent (atomOwner ⟨359,by decide⟩) 0 (⟨297,131072,by decide,by decide⟩ : ℚ) (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n359_0_0v (by simp) n359_0_0t8
private theorem n359_0_0j9 : SpanFeatureComponent (atomOwner ⟨359,by decide⟩) 0 (⟨297,131072,by decide,by decide⟩ : ℚ) (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n359_0_0v (by simp) n359_0_0t9
private theorem n359_0_0j4 : SpanFeatureComponent (atomOwner ⟨359,by decide⟩) 0 (⟨297,131072,by decide,by decide⟩ : ℚ) (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue359_valid endpointValue360_valid endpointPass359_4
private theorem n359_0_0j10 : SpanFeatureComponent (atomOwner ⟨359,by decide⟩) 0 (⟨297,131072,by decide,by decide⟩ : ℚ) (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue359_valid endpointValue360_valid endpointPass359_10
theorem atomReplay359 : Numerics.SpanFeatureBounds (atomOwner ⟨359,by decide⟩) (atomSpan ⟨359,by decide⟩) (atomLeft ⟨359,by decide⟩) (atomRight ⟨359,by decide⟩) := by
  have hs : atomSpan ⟨359,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨359,by decide⟩ = (⟨297,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨359,by decide⟩ = (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n359_0_0j0
  · exact n359_0_0j1
  · exact n359_0_0j2
  · exact n359_0_0j3
  · exact n359_0_0j4
  · exact n359_0_0j5
  · exact n359_0_0j6
  · exact n359_0_0j7
  · exact n359_0_0j8
  · exact n359_0_0j9
  · exact n359_0_0j10
private theorem n360_0_0j0 : SpanFeatureComponent (atomOwner ⟨360,by decide⟩) 0 (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n360_0_0v (by simp) n360_0_0t0
private theorem n360_0_0j1 : SpanFeatureComponent (atomOwner ⟨360,by decide⟩) 0 (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n360_0_0v (by simp) n360_0_0t1
private theorem n360_0_0j2 : SpanFeatureComponent (atomOwner ⟨360,by decide⟩) 0 (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n360_0_0v (by simp) n360_0_0t2
private theorem n360_0_0j3 : SpanFeatureComponent (atomOwner ⟨360,by decide⟩) 0 (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n360_0_0v (by simp) n360_0_0t3
private theorem n360_0_0j5 : SpanFeatureComponent (atomOwner ⟨360,by decide⟩) 0 (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n360_0_0v (by simp) n360_0_0t5
private theorem n360_0_0j6 : SpanFeatureComponent (atomOwner ⟨360,by decide⟩) 0 (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n360_0_0v (fun _ => activeSpan0) n360_0_0t6
private theorem n360_0_0j7 : SpanFeatureComponent (atomOwner ⟨360,by decide⟩) 0 (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n360_0_0v (by simp) n360_0_0t7
private theorem n360_0_0j8 : SpanFeatureComponent (atomOwner ⟨360,by decide⟩) 0 (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n360_0_0v (by simp) n360_0_0t8
private theorem n360_0_0j9 : SpanFeatureComponent (atomOwner ⟨360,by decide⟩) 0 (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n360_0_0v (by simp) n360_0_0t9
private theorem n360_0_0j4 : SpanFeatureComponent (atomOwner ⟨360,by decide⟩) 0 (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue360_valid endpointValue361_valid endpointPass360_4
private theorem n360_0_0j10 : SpanFeatureComponent (atomOwner ⟨360,by decide⟩) 0 (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue360_valid endpointValue361_valid endpointPass360_10
theorem atomReplay360 : Numerics.SpanFeatureBounds (atomOwner ⟨360,by decide⟩) (atomSpan ⟨360,by decide⟩) (atomLeft ⟨360,by decide⟩) (atomRight ⟨360,by decide⟩) := by
  have hs : atomSpan ⟨360,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨360,by decide⟩ = (⟨103083911,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨360,by decide⟩ = (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n360_0_0j0
  · exact n360_0_0j1
  · exact n360_0_0j2
  · exact n360_0_0j3
  · exact n360_0_0j4
  · exact n360_0_0j5
  · exact n360_0_0j6
  · exact n360_0_0j7
  · exact n360_0_0j8
  · exact n360_0_0j9
  · exact n360_0_0j10
private theorem n361_0_0j0 : SpanFeatureComponent (atomOwner ⟨361,by decide⟩) 0 (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n361_0_0v (by simp) n361_0_0t0
private theorem n361_0_0j1 : SpanFeatureComponent (atomOwner ⟨361,by decide⟩) 0 (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n361_0_0v (by simp) n361_0_0t1
private theorem n361_0_0j2 : SpanFeatureComponent (atomOwner ⟨361,by decide⟩) 0 (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n361_0_0v (by simp) n361_0_0t2
private theorem n361_0_0j3 : SpanFeatureComponent (atomOwner ⟨361,by decide⟩) 0 (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n361_0_0v (by simp) n361_0_0t3
private theorem n361_0_0j5 : SpanFeatureComponent (atomOwner ⟨361,by decide⟩) 0 (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n361_0_0v (by simp) n361_0_0t5
private theorem n361_0_0j6 : SpanFeatureComponent (atomOwner ⟨361,by decide⟩) 0 (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n361_0_0v (fun _ => activeSpan0) n361_0_0t6
private theorem n361_0_0j7 : SpanFeatureComponent (atomOwner ⟨361,by decide⟩) 0 (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n361_0_0v (by simp) n361_0_0t7
private theorem n361_0_0j8 : SpanFeatureComponent (atomOwner ⟨361,by decide⟩) 0 (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n361_0_0v (by simp) n361_0_0t8
private theorem n361_0_0j9 : SpanFeatureComponent (atomOwner ⟨361,by decide⟩) 0 (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n361_0_0v (by simp) n361_0_0t9
private theorem n361_0_0j4 : SpanFeatureComponent (atomOwner ⟨361,by decide⟩) 0 (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue361_valid endpointValue362_valid endpointPass361_4
private theorem n361_0_0j10 : SpanFeatureComponent (atomOwner ⟨361,by decide⟩) 0 (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue361_valid endpointValue362_valid endpointPass361_10
theorem atomReplay361 : Numerics.SpanFeatureBounds (atomOwner ⟨361,by decide⟩) (atomSpan ⟨361,by decide⟩) (atomLeft ⟨361,by decide⟩) (atomRight ⟨361,by decide⟩) := by
  have hs : atomSpan ⟨361,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨361,by decide⟩ = (⟨2588119,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨361,by decide⟩ = (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n361_0_0j0
  · exact n361_0_0j1
  · exact n361_0_0j2
  · exact n361_0_0j3
  · exact n361_0_0j4
  · exact n361_0_0j5
  · exact n361_0_0j6
  · exact n361_0_0j7
  · exact n361_0_0j8
  · exact n361_0_0j9
  · exact n361_0_0j10
private theorem n362_0_0j0 : SpanFeatureComponent (atomOwner ⟨362,by decide⟩) 0 (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) (⟨1631357,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n362_0_0v (by simp) n362_0_0t0
private theorem n362_0_0j1 : SpanFeatureComponent (atomOwner ⟨362,by decide⟩) 0 (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) (⟨1631357,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n362_0_0v (by simp) n362_0_0t1
private theorem n362_0_0j2 : SpanFeatureComponent (atomOwner ⟨362,by decide⟩) 0 (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) (⟨1631357,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n362_0_0v (by simp) n362_0_0t2
private theorem n362_0_0j3 : SpanFeatureComponent (atomOwner ⟨362,by decide⟩) 0 (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) (⟨1631357,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n362_0_0v (by simp) n362_0_0t3
private theorem n362_0_0j5 : SpanFeatureComponent (atomOwner ⟨362,by decide⟩) 0 (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) (⟨1631357,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n362_0_0v (by simp) n362_0_0t5
private theorem n362_0_0j6 : SpanFeatureComponent (atomOwner ⟨362,by decide⟩) 0 (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) (⟨1631357,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n362_0_0v (fun _ => activeSpan0) n362_0_0t6
private theorem n362_0_0j7 : SpanFeatureComponent (atomOwner ⟨362,by decide⟩) 0 (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) (⟨1631357,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n362_0_0v (by simp) n362_0_0t7
private theorem n362_0_0j8 : SpanFeatureComponent (atomOwner ⟨362,by decide⟩) 0 (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) (⟨1631357,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n362_0_0v (by simp) n362_0_0t8
private theorem n362_0_0j9 : SpanFeatureComponent (atomOwner ⟨362,by decide⟩) 0 (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) (⟨1631357,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n362_0_0v (by simp) n362_0_0t9
private theorem n362_0_0j4 : SpanFeatureComponent (atomOwner ⟨362,by decide⟩) 0 (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) (⟨1631357,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue362_valid endpointValue363_valid endpointPass362_4
private theorem n362_0_0j10 : SpanFeatureComponent (atomOwner ⟨362,by decide⟩) 0 (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) (⟨1631357,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue362_valid endpointValue363_valid endpointPass362_10
theorem atomReplay362 : Numerics.SpanFeatureBounds (atomOwner ⟨362,by decide⟩) (atomSpan ⟨362,by decide⟩) (atomLeft ⟨362,by decide⟩) (atomRight ⟨362,by decide⟩) := by
  have hs : atomSpan ⟨362,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨362,by decide⟩ = (⟨3850583,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨362,by decide⟩ = (⟨1631357,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n362_0_0j0
  · exact n362_0_0j1
  · exact n362_0_0j2
  · exact n362_0_0j3
  · exact n362_0_0j4
  · exact n362_0_0j5
  · exact n362_0_0j6
  · exact n362_0_0j7
  · exact n362_0_0j8
  · exact n362_0_0j9
  · exact n362_0_0j10
private theorem n363_0_0j0 : SpanFeatureComponent (atomOwner ⟨363,by decide⟩) 0 (⟨1631357,707788800,by decide,by decide⟩ : ℚ) (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n363_0_0v (by simp) n363_0_0t0
private theorem n363_0_0j1 : SpanFeatureComponent (atomOwner ⟨363,by decide⟩) 0 (⟨1631357,707788800,by decide,by decide⟩ : ℚ) (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n363_0_0v (by simp) n363_0_0t1
private theorem n363_0_0j2 : SpanFeatureComponent (atomOwner ⟨363,by decide⟩) 0 (⟨1631357,707788800,by decide,by decide⟩ : ℚ) (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n363_0_0v (by simp) n363_0_0t2
private theorem n363_0_0j3 : SpanFeatureComponent (atomOwner ⟨363,by decide⟩) 0 (⟨1631357,707788800,by decide,by decide⟩ : ℚ) (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n363_0_0v (by simp) n363_0_0t3
private theorem n363_0_0j5 : SpanFeatureComponent (atomOwner ⟨363,by decide⟩) 0 (⟨1631357,707788800,by decide,by decide⟩ : ℚ) (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n363_0_0v (by simp) n363_0_0t5
private theorem n363_0_0j6 : SpanFeatureComponent (atomOwner ⟨363,by decide⟩) 0 (⟨1631357,707788800,by decide,by decide⟩ : ℚ) (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n363_0_0v (fun _ => activeSpan0) n363_0_0t6
private theorem n363_0_0j7 : SpanFeatureComponent (atomOwner ⟨363,by decide⟩) 0 (⟨1631357,707788800,by decide,by decide⟩ : ℚ) (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n363_0_0v (by simp) n363_0_0t7
private theorem n363_0_0j8 : SpanFeatureComponent (atomOwner ⟨363,by decide⟩) 0 (⟨1631357,707788800,by decide,by decide⟩ : ℚ) (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n363_0_0v (by simp) n363_0_0t8
private theorem n363_0_0j9 : SpanFeatureComponent (atomOwner ⟨363,by decide⟩) 0 (⟨1631357,707788800,by decide,by decide⟩ : ℚ) (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n363_0_0v (by simp) n363_0_0t9
private theorem n363_0_0j4 : SpanFeatureComponent (atomOwner ⟨363,by decide⟩) 0 (⟨1631357,707788800,by decide,by decide⟩ : ℚ) (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue363_valid endpointValue364_valid endpointPass363_4
private theorem n363_0_0j10 : SpanFeatureComponent (atomOwner ⟨363,by decide⟩) 0 (⟨1631357,707788800,by decide,by decide⟩ : ℚ) (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue363_valid endpointValue364_valid endpointPass363_10
theorem atomReplay363 : Numerics.SpanFeatureBounds (atomOwner ⟨363,by decide⟩) (atomSpan ⟨363,by decide⟩) (atomLeft ⟨363,by decide⟩) (atomRight ⟨363,by decide⟩) := by
  have hs : atomSpan ⟨363,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨363,by decide⟩ = (⟨1631357,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨363,by decide⟩ = (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n363_0_0j0
  · exact n363_0_0j1
  · exact n363_0_0j2
  · exact n363_0_0j3
  · exact n363_0_0j4
  · exact n363_0_0j5
  · exact n363_0_0j6
  · exact n363_0_0j7
  · exact n363_0_0j8
  · exact n363_0_0j9
  · exact n363_0_0j10
private theorem n364_0_0j0 : SpanFeatureComponent (atomOwner ⟨364,by decide⟩) 0 (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) (⟨487451,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n364_0_0v (by simp) n364_0_0t0
private theorem n364_0_0j1 : SpanFeatureComponent (atomOwner ⟨364,by decide⟩) 0 (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) (⟨487451,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n364_0_0v (by simp) n364_0_0t1
private theorem n364_0_0j2 : SpanFeatureComponent (atomOwner ⟨364,by decide⟩) 0 (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) (⟨487451,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n364_0_0v (by simp) n364_0_0t2
private theorem n364_0_0j3 : SpanFeatureComponent (atomOwner ⟨364,by decide⟩) 0 (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) (⟨487451,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n364_0_0v (by simp) n364_0_0t3
private theorem n364_0_0j5 : SpanFeatureComponent (atomOwner ⟨364,by decide⟩) 0 (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) (⟨487451,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n364_0_0v (by simp) n364_0_0t5
private theorem n364_0_0j6 : SpanFeatureComponent (atomOwner ⟨364,by decide⟩) 0 (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) (⟨487451,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n364_0_0v (fun _ => activeSpan0) n364_0_0t6
private theorem n364_0_0j7 : SpanFeatureComponent (atomOwner ⟨364,by decide⟩) 0 (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) (⟨487451,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n364_0_0v (by simp) n364_0_0t7
private theorem n364_0_0j8 : SpanFeatureComponent (atomOwner ⟨364,by decide⟩) 0 (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) (⟨487451,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n364_0_0v (by simp) n364_0_0t8
private theorem n364_0_0j9 : SpanFeatureComponent (atomOwner ⟨364,by decide⟩) 0 (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) (⟨487451,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n364_0_0v (by simp) n364_0_0t9
private theorem n364_0_0j4 : SpanFeatureComponent (atomOwner ⟨364,by decide⟩) 0 (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) (⟨487451,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue364_valid endpointValue365_valid endpointPass364_4
private theorem n364_0_0j10 : SpanFeatureComponent (atomOwner ⟨364,by decide⟩) 0 (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) (⟨487451,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue364_valid endpointValue365_valid endpointPass364_10
theorem atomReplay364 : Numerics.SpanFeatureBounds (atomOwner ⟨364,by decide⟩) (atomSpan ⟨364,by decide⟩) (atomLeft ⟨364,by decide⟩) (atomRight ⟨364,by decide⟩) := by
  have hs : atomSpan ⟨364,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨364,by decide⟩ = (⟨4193923,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨364,by decide⟩ = (⟨487451,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n364_0_0j0
  · exact n364_0_0j1
  · exact n364_0_0j2
  · exact n364_0_0j3
  · exact n364_0_0j4
  · exact n364_0_0j5
  · exact n364_0_0j6
  · exact n364_0_0j7
  · exact n364_0_0j8
  · exact n364_0_0j9
  · exact n364_0_0j10
private theorem n365_0_0j0 : SpanFeatureComponent (atomOwner ⟨365,by decide⟩) 0 (⟨487451,209715200,by decide,by decide⟩ : ℚ) (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n365_0_0v (by simp) n365_0_0t0
private theorem n365_0_0j1 : SpanFeatureComponent (atomOwner ⟨365,by decide⟩) 0 (⟨487451,209715200,by decide,by decide⟩ : ℚ) (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n365_0_0v (by simp) n365_0_0t1
private theorem n365_0_0j2 : SpanFeatureComponent (atomOwner ⟨365,by decide⟩) 0 (⟨487451,209715200,by decide,by decide⟩ : ℚ) (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n365_0_0v (by simp) n365_0_0t2
private theorem n365_0_0j3 : SpanFeatureComponent (atomOwner ⟨365,by decide⟩) 0 (⟨487451,209715200,by decide,by decide⟩ : ℚ) (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n365_0_0v (by simp) n365_0_0t3
private theorem n365_0_0j5 : SpanFeatureComponent (atomOwner ⟨365,by decide⟩) 0 (⟨487451,209715200,by decide,by decide⟩ : ℚ) (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n365_0_0v (by simp) n365_0_0t5
private theorem n365_0_0j6 : SpanFeatureComponent (atomOwner ⟨365,by decide⟩) 0 (⟨487451,209715200,by decide,by decide⟩ : ℚ) (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n365_0_0v (fun _ => activeSpan0) n365_0_0t6
private theorem n365_0_0j7 : SpanFeatureComponent (atomOwner ⟨365,by decide⟩) 0 (⟨487451,209715200,by decide,by decide⟩ : ℚ) (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n365_0_0v (by simp) n365_0_0t7
private theorem n365_0_0j8 : SpanFeatureComponent (atomOwner ⟨365,by decide⟩) 0 (⟨487451,209715200,by decide,by decide⟩ : ℚ) (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n365_0_0v (by simp) n365_0_0t8
private theorem n365_0_0j9 : SpanFeatureComponent (atomOwner ⟨365,by decide⟩) 0 (⟨487451,209715200,by decide,by decide⟩ : ℚ) (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n365_0_0v (by simp) n365_0_0t9
private theorem n365_0_0j4 : SpanFeatureComponent (atomOwner ⟨365,by decide⟩) 0 (⟨487451,209715200,by decide,by decide⟩ : ℚ) (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue365_valid endpointValue366_valid endpointPass365_4
private theorem n365_0_0j10 : SpanFeatureComponent (atomOwner ⟨365,by decide⟩) 0 (⟨487451,209715200,by decide,by decide⟩ : ℚ) (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue365_valid endpointValue366_valid endpointPass365_10
theorem atomReplay365 : Numerics.SpanFeatureBounds (atomOwner ⟨365,by decide⟩) (atomSpan ⟨365,by decide⟩) (atomLeft ⟨365,by decide⟩) (atomRight ⟨365,by decide⟩) := by
  have hs : atomSpan ⟨365,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨365,by decide⟩ = (⟨487451,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨365,by decide⟩ = (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n365_0_0j0
  · exact n365_0_0j1
  · exact n365_0_0j2
  · exact n365_0_0j3
  · exact n365_0_0j4
  · exact n365_0_0j5
  · exact n365_0_0j6
  · exact n365_0_0j7
  · exact n365_0_0j8
  · exact n365_0_0j9
  · exact n365_0_0j10
private theorem n366_0_0j0 : SpanFeatureComponent (atomOwner ⟨366,by decide⟩) 0 (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) (⟨25921,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n366_0_0v (by simp) n366_0_0t0
private theorem n366_0_0j1 : SpanFeatureComponent (atomOwner ⟨366,by decide⟩) 0 (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) (⟨25921,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n366_0_0v (by simp) n366_0_0t1
private theorem n366_0_0j2 : SpanFeatureComponent (atomOwner ⟨366,by decide⟩) 0 (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) (⟨25921,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n366_0_0v (by simp) n366_0_0t2
private theorem n366_0_0j3 : SpanFeatureComponent (atomOwner ⟨366,by decide⟩) 0 (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) (⟨25921,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n366_0_0v (by simp) n366_0_0t3
private theorem n366_0_0j5 : SpanFeatureComponent (atomOwner ⟨366,by decide⟩) 0 (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) (⟨25921,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n366_0_0v (by simp) n366_0_0t5
private theorem n366_0_0j6 : SpanFeatureComponent (atomOwner ⟨366,by decide⟩) 0 (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) (⟨25921,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n366_0_0v (fun _ => activeSpan0) n366_0_0t6
private theorem n366_0_0j7 : SpanFeatureComponent (atomOwner ⟨366,by decide⟩) 0 (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) (⟨25921,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n366_0_0v (by simp) n366_0_0t7
private theorem n366_0_0j8 : SpanFeatureComponent (atomOwner ⟨366,by decide⟩) 0 (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) (⟨25921,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n366_0_0v (by simp) n366_0_0t8
private theorem n366_0_0j9 : SpanFeatureComponent (atomOwner ⟨366,by decide⟩) 0 (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) (⟨25921,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n366_0_0v (by simp) n366_0_0t9
private theorem n366_0_0j4 : SpanFeatureComponent (atomOwner ⟨366,by decide⟩) 0 (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) (⟨25921,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue366_valid endpointValue367_valid endpointPass366_4
private theorem n366_0_0j10 : SpanFeatureComponent (atomOwner ⟨366,by decide⟩) 0 (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) (⟨25921,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue366_valid endpointValue367_valid endpointPass366_10
theorem atomReplay366 : Numerics.SpanFeatureBounds (atomOwner ⟨366,by decide⟩) (atomSpan ⟨366,by decide⟩) (atomLeft ⟨366,by decide⟩) (atomRight ⟨366,by decide⟩) := by
  have hs : atomSpan ⟨366,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨366,by decide⟩ = (⟨21146173,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨366,by decide⟩ = (⟨25921,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n366_0_0j0
  · exact n366_0_0j1
  · exact n366_0_0j2
  · exact n366_0_0j3
  · exact n366_0_0j4
  · exact n366_0_0j5
  · exact n366_0_0j6
  · exact n366_0_0j7
  · exact n366_0_0j8
  · exact n366_0_0j9
  · exact n366_0_0j10
private theorem n367_0_0j0 : SpanFeatureComponent (atomOwner ⟨367,by decide⟩) 0 (⟨25921,11059200,by decide,by decide⟩ : ℚ) (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n367_0_0v (by simp) n367_0_0t0
private theorem n367_0_0j1 : SpanFeatureComponent (atomOwner ⟨367,by decide⟩) 0 (⟨25921,11059200,by decide,by decide⟩ : ℚ) (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n367_0_0v (by simp) n367_0_0t1
private theorem n367_0_0j2 : SpanFeatureComponent (atomOwner ⟨367,by decide⟩) 0 (⟨25921,11059200,by decide,by decide⟩ : ℚ) (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n367_0_0v (by simp) n367_0_0t2
private theorem n367_0_0j3 : SpanFeatureComponent (atomOwner ⟨367,by decide⟩) 0 (⟨25921,11059200,by decide,by decide⟩ : ℚ) (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n367_0_0v (by simp) n367_0_0t3
private theorem n367_0_0j5 : SpanFeatureComponent (atomOwner ⟨367,by decide⟩) 0 (⟨25921,11059200,by decide,by decide⟩ : ℚ) (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n367_0_0v (by simp) n367_0_0t5
private theorem n367_0_0j6 : SpanFeatureComponent (atomOwner ⟨367,by decide⟩) 0 (⟨25921,11059200,by decide,by decide⟩ : ℚ) (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n367_0_0v (fun _ => activeSpan0) n367_0_0t6
private theorem n367_0_0j7 : SpanFeatureComponent (atomOwner ⟨367,by decide⟩) 0 (⟨25921,11059200,by decide,by decide⟩ : ℚ) (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n367_0_0v (by simp) n367_0_0t7
private theorem n367_0_0j8 : SpanFeatureComponent (atomOwner ⟨367,by decide⟩) 0 (⟨25921,11059200,by decide,by decide⟩ : ℚ) (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n367_0_0v (by simp) n367_0_0t8
private theorem n367_0_0j9 : SpanFeatureComponent (atomOwner ⟨367,by decide⟩) 0 (⟨25921,11059200,by decide,by decide⟩ : ℚ) (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n367_0_0v (by simp) n367_0_0t9
private theorem n367_0_0j4 : SpanFeatureComponent (atomOwner ⟨367,by decide⟩) 0 (⟨25921,11059200,by decide,by decide⟩ : ℚ) (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue367_valid endpointValue368_valid endpointPass367_4
private theorem n367_0_0j10 : SpanFeatureComponent (atomOwner ⟨367,by decide⟩) 0 (⟨25921,11059200,by decide,by decide⟩ : ℚ) (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue367_valid endpointValue368_valid endpointPass367_10
theorem atomReplay367 : Numerics.SpanFeatureBounds (atomOwner ⟨367,by decide⟩) (atomSpan ⟨367,by decide⟩) (atomLeft ⟨367,by decide⟩) (atomRight ⟨367,by decide⟩) := by
  have hs : atomSpan ⟨367,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨367,by decide⟩ = (⟨25921,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨367,by decide⟩ = (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n367_0_0j0
  · exact n367_0_0j1
  · exact n367_0_0j2
  · exact n367_0_0j3
  · exact n367_0_0j4
  · exact n367_0_0j5
  · exact n367_0_0j6
  · exact n367_0_0j7
  · exact n367_0_0j8
  · exact n367_0_0j9
  · exact n367_0_0j10
private theorem n368_0_0j0 : SpanFeatureComponent (atomOwner ⟨368,by decide⟩) 0 (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) (⟨535279,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n368_0_0v (by simp) n368_0_0t0
private theorem n368_0_0j1 : SpanFeatureComponent (atomOwner ⟨368,by decide⟩) 0 (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) (⟨535279,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n368_0_0v (by simp) n368_0_0t1
private theorem n368_0_0j2 : SpanFeatureComponent (atomOwner ⟨368,by decide⟩) 0 (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) (⟨535279,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n368_0_0v (by simp) n368_0_0t2
private theorem n368_0_0j3 : SpanFeatureComponent (atomOwner ⟨368,by decide⟩) 0 (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) (⟨535279,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n368_0_0v (by simp) n368_0_0t3
private theorem n368_0_0j5 : SpanFeatureComponent (atomOwner ⟨368,by decide⟩) 0 (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) (⟨535279,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n368_0_0v (by simp) n368_0_0t5
private theorem n368_0_0j6 : SpanFeatureComponent (atomOwner ⟨368,by decide⟩) 0 (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) (⟨535279,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n368_0_0v (fun _ => activeSpan0) n368_0_0t6
private theorem n368_0_0j7 : SpanFeatureComponent (atomOwner ⟨368,by decide⟩) 0 (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) (⟨535279,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n368_0_0v (by simp) n368_0_0t7
private theorem n368_0_0j8 : SpanFeatureComponent (atomOwner ⟨368,by decide⟩) 0 (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) (⟨535279,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n368_0_0v (by simp) n368_0_0t8
private theorem n368_0_0j9 : SpanFeatureComponent (atomOwner ⟨368,by decide⟩) 0 (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) (⟨535279,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n368_0_0v (by simp) n368_0_0t9
private theorem n368_0_0j4 : SpanFeatureComponent (atomOwner ⟨368,by decide⟩) 0 (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) (⟨535279,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue368_valid endpointValue369_valid endpointPass368_4
private theorem n368_0_0j10 : SpanFeatureComponent (atomOwner ⟨368,by decide⟩) 0 (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) (⟨535279,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue368_valid endpointValue369_valid endpointPass368_10
theorem atomReplay368 : Numerics.SpanFeatureBounds (atomOwner ⟨368,by decide⟩) (atomSpan ⟨368,by decide⟩) (atomLeft ⟨368,by decide⟩) (atomRight ⟨368,by decide⟩) := by
  have hs : atomSpan ⟨368,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨368,by decide⟩ = (⟨3948669,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨368,by decide⟩ = (⟨535279,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n368_0_0j0
  · exact n368_0_0j1
  · exact n368_0_0j2
  · exact n368_0_0j3
  · exact n368_0_0j4
  · exact n368_0_0j5
  · exact n368_0_0j6
  · exact n368_0_0j7
  · exact n368_0_0j8
  · exact n368_0_0j9
  · exact n368_0_0j10
private theorem n369_0_0j0 : SpanFeatureComponent (atomOwner ⟨369,by decide⟩) 0 (⟨535279,226492416,by decide,by decide⟩ : ℚ) (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n369_0_0v (by simp) n369_0_0t0
private theorem n369_0_0j1 : SpanFeatureComponent (atomOwner ⟨369,by decide⟩) 0 (⟨535279,226492416,by decide,by decide⟩ : ℚ) (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n369_0_0v (by simp) n369_0_0t1
private theorem n369_0_0j2 : SpanFeatureComponent (atomOwner ⟨369,by decide⟩) 0 (⟨535279,226492416,by decide,by decide⟩ : ℚ) (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n369_0_0v (by simp) n369_0_0t2
private theorem n369_0_0j3 : SpanFeatureComponent (atomOwner ⟨369,by decide⟩) 0 (⟨535279,226492416,by decide,by decide⟩ : ℚ) (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n369_0_0v (by simp) n369_0_0t3
private theorem n369_0_0j5 : SpanFeatureComponent (atomOwner ⟨369,by decide⟩) 0 (⟨535279,226492416,by decide,by decide⟩ : ℚ) (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n369_0_0v (by simp) n369_0_0t5
private theorem n369_0_0j6 : SpanFeatureComponent (atomOwner ⟨369,by decide⟩) 0 (⟨535279,226492416,by decide,by decide⟩ : ℚ) (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n369_0_0v (fun _ => activeSpan0) n369_0_0t6
private theorem n369_0_0j7 : SpanFeatureComponent (atomOwner ⟨369,by decide⟩) 0 (⟨535279,226492416,by decide,by decide⟩ : ℚ) (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n369_0_0v (by simp) n369_0_0t7
private theorem n369_0_0j8 : SpanFeatureComponent (atomOwner ⟨369,by decide⟩) 0 (⟨535279,226492416,by decide,by decide⟩ : ℚ) (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n369_0_0v (by simp) n369_0_0t8
private theorem n369_0_0j9 : SpanFeatureComponent (atomOwner ⟨369,by decide⟩) 0 (⟨535279,226492416,by decide,by decide⟩ : ℚ) (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n369_0_0v (by simp) n369_0_0t9
private theorem n369_0_0j4 : SpanFeatureComponent (atomOwner ⟨369,by decide⟩) 0 (⟨535279,226492416,by decide,by decide⟩ : ℚ) (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue369_valid endpointValue370_valid endpointPass369_4
private theorem n369_0_0j10 : SpanFeatureComponent (atomOwner ⟨369,by decide⟩) 0 (⟨535279,226492416,by decide,by decide⟩ : ℚ) (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue369_valid endpointValue370_valid endpointPass369_10
theorem atomReplay369 : Numerics.SpanFeatureBounds (atomOwner ⟨369,by decide⟩) (atomSpan ⟨369,by decide⟩) (atomLeft ⟨369,by decide⟩) (atomRight ⟨369,by decide⟩) := by
  have hs : atomSpan ⟨369,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨369,by decide⟩ = (⟨535279,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨369,by decide⟩ = (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n369_0_0j0
  · exact n369_0_0j1
  · exact n369_0_0j2
  · exact n369_0_0j3
  · exact n369_0_0j4
  · exact n369_0_0j5
  · exact n369_0_0j6
  · exact n369_0_0j7
  · exact n369_0_0j8
  · exact n369_0_0j9
  · exact n369_0_0j10
private theorem n370_0_0j0 : SpanFeatureComponent (atomOwner ⟨370,by decide⟩) 0 (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) (⟨12493,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n370_0_0v (by simp) n370_0_0t0
private theorem n370_0_0j1 : SpanFeatureComponent (atomOwner ⟨370,by decide⟩) 0 (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) (⟨12493,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n370_0_0v (by simp) n370_0_0t1
private theorem n370_0_0j2 : SpanFeatureComponent (atomOwner ⟨370,by decide⟩) 0 (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) (⟨12493,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n370_0_0v (by simp) n370_0_0t2
private theorem n370_0_0j3 : SpanFeatureComponent (atomOwner ⟨370,by decide⟩) 0 (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) (⟨12493,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n370_0_0v (by simp) n370_0_0t3
private theorem n370_0_0j5 : SpanFeatureComponent (atomOwner ⟨370,by decide⟩) 0 (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) (⟨12493,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n370_0_0v (by simp) n370_0_0t5
private theorem n370_0_0j6 : SpanFeatureComponent (atomOwner ⟨370,by decide⟩) 0 (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) (⟨12493,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n370_0_0v (fun _ => activeSpan0) n370_0_0t6
private theorem n370_0_0j7 : SpanFeatureComponent (atomOwner ⟨370,by decide⟩) 0 (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) (⟨12493,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n370_0_0v (by simp) n370_0_0t7
private theorem n370_0_0j8 : SpanFeatureComponent (atomOwner ⟨370,by decide⟩) 0 (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) (⟨12493,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n370_0_0v (by simp) n370_0_0t8
private theorem n370_0_0j9 : SpanFeatureComponent (atomOwner ⟨370,by decide⟩) 0 (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) (⟨12493,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n370_0_0v (by simp) n370_0_0t9
private theorem n370_0_0j4 : SpanFeatureComponent (atomOwner ⟨370,by decide⟩) 0 (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) (⟨12493,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue370_valid endpointValue371_valid endpointPass370_4
private theorem n370_0_0j10 : SpanFeatureComponent (atomOwner ⟨370,by decide⟩) 0 (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) (⟨12493,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue370_valid endpointValue371_valid endpointPass370_10
theorem atomReplay370 : Numerics.SpanFeatureBounds (atomOwner ⟨370,by decide⟩) (atomSpan ⟨370,by decide⟩) (atomLeft ⟨370,by decide⟩) (atomRight ⟨370,by decide⟩) := by
  have hs : atomSpan ⟨370,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨370,by decide⟩ = (⟨107497621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨370,by decide⟩ = (⟨12493,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n370_0_0j0
  · exact n370_0_0j1
  · exact n370_0_0j2
  · exact n370_0_0j3
  · exact n370_0_0j4
  · exact n370_0_0j5
  · exact n370_0_0j6
  · exact n370_0_0j7
  · exact n370_0_0j8
  · exact n370_0_0j9
  · exact n370_0_0j10
private theorem n371_0_0j0 : SpanFeatureComponent (atomOwner ⟨371,by decide⟩) 0 (⟨12493,5242880,by decide,by decide⟩ : ℚ) (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n371_0_0v (by simp) n371_0_0t0
private theorem n371_0_0j1 : SpanFeatureComponent (atomOwner ⟨371,by decide⟩) 0 (⟨12493,5242880,by decide,by decide⟩ : ℚ) (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n371_0_0v (by simp) n371_0_0t1
private theorem n371_0_0j2 : SpanFeatureComponent (atomOwner ⟨371,by decide⟩) 0 (⟨12493,5242880,by decide,by decide⟩ : ℚ) (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n371_0_0v (by simp) n371_0_0t2
private theorem n371_0_0j3 : SpanFeatureComponent (atomOwner ⟨371,by decide⟩) 0 (⟨12493,5242880,by decide,by decide⟩ : ℚ) (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n371_0_0v (by simp) n371_0_0t3
private theorem n371_0_0j5 : SpanFeatureComponent (atomOwner ⟨371,by decide⟩) 0 (⟨12493,5242880,by decide,by decide⟩ : ℚ) (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n371_0_0v (by simp) n371_0_0t5
private theorem n371_0_0j6 : SpanFeatureComponent (atomOwner ⟨371,by decide⟩) 0 (⟨12493,5242880,by decide,by decide⟩ : ℚ) (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n371_0_0v (fun _ => activeSpan0) n371_0_0t6
private theorem n371_0_0j7 : SpanFeatureComponent (atomOwner ⟨371,by decide⟩) 0 (⟨12493,5242880,by decide,by decide⟩ : ℚ) (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n371_0_0v (by simp) n371_0_0t7
private theorem n371_0_0j8 : SpanFeatureComponent (atomOwner ⟨371,by decide⟩) 0 (⟨12493,5242880,by decide,by decide⟩ : ℚ) (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n371_0_0v (by simp) n371_0_0t8
private theorem n371_0_0j9 : SpanFeatureComponent (atomOwner ⟨371,by decide⟩) 0 (⟨12493,5242880,by decide,by decide⟩ : ℚ) (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n371_0_0v (by simp) n371_0_0t9
private theorem n371_0_0j4 : SpanFeatureComponent (atomOwner ⟨371,by decide⟩) 0 (⟨12493,5242880,by decide,by decide⟩ : ℚ) (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue371_valid endpointValue372_valid endpointPass371_4
private theorem n371_0_0j10 : SpanFeatureComponent (atomOwner ⟨371,by decide⟩) 0 (⟨12493,5242880,by decide,by decide⟩ : ℚ) (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue371_valid endpointValue372_valid endpointPass371_10
theorem atomReplay371 : Numerics.SpanFeatureBounds (atomOwner ⟨371,by decide⟩) (atomSpan ⟨371,by decide⟩) (atomLeft ⟨371,by decide⟩) (atomRight ⟨371,by decide⟩) := by
  have hs : atomSpan ⟨371,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨371,by decide⟩ = (⟨12493,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨371,by decide⟩ = (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n371_0_0j0
  · exact n371_0_0j1
  · exact n371_0_0j2
  · exact n371_0_0j3
  · exact n371_0_0j4
  · exact n371_0_0j5
  · exact n371_0_0j6
  · exact n371_0_0j7
  · exact n371_0_0j8
  · exact n371_0_0j9
  · exact n371_0_0j10
private theorem n372_0_0j0 : SpanFeatureComponent (atomOwner ⟨372,by decide⟩) 0 (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n372_0_0v (by simp) n372_0_0t0
private theorem n372_0_0j1 : SpanFeatureComponent (atomOwner ⟨372,by decide⟩) 0 (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n372_0_0v (by simp) n372_0_0t1
private theorem n372_0_0j2 : SpanFeatureComponent (atomOwner ⟨372,by decide⟩) 0 (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n372_0_0v (by simp) n372_0_0t2
private theorem n372_0_0j3 : SpanFeatureComponent (atomOwner ⟨372,by decide⟩) 0 (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n372_0_0v (by simp) n372_0_0t3
private theorem n372_0_0j5 : SpanFeatureComponent (atomOwner ⟨372,by decide⟩) 0 (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n372_0_0v (by simp) n372_0_0t5
private theorem n372_0_0j6 : SpanFeatureComponent (atomOwner ⟨372,by decide⟩) 0 (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n372_0_0v (fun _ => activeSpan0) n372_0_0t6
private theorem n372_0_0j7 : SpanFeatureComponent (atomOwner ⟨372,by decide⟩) 0 (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n372_0_0v (by simp) n372_0_0t7
private theorem n372_0_0j8 : SpanFeatureComponent (atomOwner ⟨372,by decide⟩) 0 (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n372_0_0v (by simp) n372_0_0t8
private theorem n372_0_0j9 : SpanFeatureComponent (atomOwner ⟨372,by decide⟩) 0 (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n372_0_0v (by simp) n372_0_0t9
private theorem n372_0_0j4 : SpanFeatureComponent (atomOwner ⟨372,by decide⟩) 0 (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue372_valid endpointValue373_valid endpointPass372_4
private theorem n372_0_0j10 : SpanFeatureComponent (atomOwner ⟨372,by decide⟩) 0 (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue372_valid endpointValue373_valid endpointPass372_10
theorem atomReplay372 : Numerics.SpanFeatureBounds (atomOwner ⟨372,by decide⟩) (atomSpan ⟨372,by decide⟩) (atomLeft ⟨372,by decide⟩) (atomRight ⟨372,by decide⟩) := by
  have hs : atomSpan ⟨372,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨372,by decide⟩ = (⟨108381491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨372,by decide⟩ = (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n372_0_0j0
  · exact n372_0_0j1
  · exact n372_0_0j2
  · exact n372_0_0j3
  · exact n372_0_0j4
  · exact n372_0_0j5
  · exact n372_0_0j6
  · exact n372_0_0j7
  · exact n372_0_0j8
  · exact n372_0_0j9
  · exact n372_0_0j10
private theorem n373_0_0j0 : SpanFeatureComponent (atomOwner ⟨373,by decide⟩) 0 (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) (⟨161875,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n373_0_0v (by simp) n373_0_0t0
private theorem n373_0_0j1 : SpanFeatureComponent (atomOwner ⟨373,by decide⟩) 0 (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) (⟨161875,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n373_0_0v (by simp) n373_0_0t1
private theorem n373_0_0j2 : SpanFeatureComponent (atomOwner ⟨373,by decide⟩) 0 (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) (⟨161875,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n373_0_0v (by simp) n373_0_0t2
private theorem n373_0_0j3 : SpanFeatureComponent (atomOwner ⟨373,by decide⟩) 0 (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) (⟨161875,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n373_0_0v (by simp) n373_0_0t3
private theorem n373_0_0j5 : SpanFeatureComponent (atomOwner ⟨373,by decide⟩) 0 (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) (⟨161875,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n373_0_0v (by simp) n373_0_0t5
private theorem n373_0_0j6 : SpanFeatureComponent (atomOwner ⟨373,by decide⟩) 0 (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) (⟨161875,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n373_0_0v (fun _ => activeSpan0) n373_0_0t6
private theorem n373_0_0j7 : SpanFeatureComponent (atomOwner ⟨373,by decide⟩) 0 (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) (⟨161875,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n373_0_0v (by simp) n373_0_0t7
private theorem n373_0_0j8 : SpanFeatureComponent (atomOwner ⟨373,by decide⟩) 0 (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) (⟨161875,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n373_0_0v (by simp) n373_0_0t8
private theorem n373_0_0j9 : SpanFeatureComponent (atomOwner ⟨373,by decide⟩) 0 (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) (⟨161875,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n373_0_0v (by simp) n373_0_0t9
private theorem n373_0_0j4 : SpanFeatureComponent (atomOwner ⟨373,by decide⟩) 0 (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) (⟨161875,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue373_valid endpointValue374_valid endpointPass373_4
private theorem n373_0_0j10 : SpanFeatureComponent (atomOwner ⟨373,by decide⟩) 0 (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) (⟨161875,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue373_valid endpointValue374_valid endpointPass373_10
theorem atomReplay373 : Numerics.SpanFeatureBounds (atomOwner ⟨373,by decide⟩) (atomSpan ⟨373,by decide⟩) (atomLeft ⟨373,by decide⟩) (atomRight ⟨373,by decide⟩) := by
  have hs : atomSpan ⟨373,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨373,by decide⟩ = (⟨13602941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨373,by decide⟩ = (⟨161875,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n373_0_0j0
  · exact n373_0_0j1
  · exact n373_0_0j2
  · exact n373_0_0j3
  · exact n373_0_0j4
  · exact n373_0_0j5
  · exact n373_0_0j6
  · exact n373_0_0j7
  · exact n373_0_0j8
  · exact n373_0_0j9
  · exact n373_0_0j10
private theorem n374_0_0j0 : SpanFeatureComponent (atomOwner ⟨374,by decide⟩) 0 (⟨161875,67108864,by decide,by decide⟩ : ℚ) (⟨214273,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n374_0_0v (by simp) n374_0_0t0
private theorem n374_0_0j1 : SpanFeatureComponent (atomOwner ⟨374,by decide⟩) 0 (⟨161875,67108864,by decide,by decide⟩ : ℚ) (⟨214273,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n374_0_0v (by simp) n374_0_0t1
private theorem n374_0_0j2 : SpanFeatureComponent (atomOwner ⟨374,by decide⟩) 0 (⟨161875,67108864,by decide,by decide⟩ : ℚ) (⟨214273,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n374_0_0v (by simp) n374_0_0t2
private theorem n374_0_0j3 : SpanFeatureComponent (atomOwner ⟨374,by decide⟩) 0 (⟨161875,67108864,by decide,by decide⟩ : ℚ) (⟨214273,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n374_0_0v (by simp) n374_0_0t3
private theorem n374_0_0j5 : SpanFeatureComponent (atomOwner ⟨374,by decide⟩) 0 (⟨161875,67108864,by decide,by decide⟩ : ℚ) (⟨214273,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n374_0_0v (by simp) n374_0_0t5
private theorem n374_0_0j6 : SpanFeatureComponent (atomOwner ⟨374,by decide⟩) 0 (⟨161875,67108864,by decide,by decide⟩ : ℚ) (⟨214273,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n374_0_0v (fun _ => activeSpan0) n374_0_0t6
private theorem n374_0_0j7 : SpanFeatureComponent (atomOwner ⟨374,by decide⟩) 0 (⟨161875,67108864,by decide,by decide⟩ : ℚ) (⟨214273,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n374_0_0v (by simp) n374_0_0t7
private theorem n374_0_0j8 : SpanFeatureComponent (atomOwner ⟨374,by decide⟩) 0 (⟨161875,67108864,by decide,by decide⟩ : ℚ) (⟨214273,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n374_0_0v (by simp) n374_0_0t8
private theorem n374_0_0j9 : SpanFeatureComponent (atomOwner ⟨374,by decide⟩) 0 (⟨161875,67108864,by decide,by decide⟩ : ℚ) (⟨214273,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n374_0_0v (by simp) n374_0_0t9
private theorem n374_0_0j4 : SpanFeatureComponent (atomOwner ⟨374,by decide⟩) 0 (⟨161875,67108864,by decide,by decide⟩ : ℚ) (⟨214273,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue374_valid endpointValue375_valid endpointPass374_4
private theorem n374_0_0j10 : SpanFeatureComponent (atomOwner ⟨374,by decide⟩) 0 (⟨161875,67108864,by decide,by decide⟩ : ℚ) (⟨214273,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue374_valid endpointValue375_valid endpointPass374_10
theorem atomReplay374 : Numerics.SpanFeatureBounds (atomOwner ⟨374,by decide⟩) (atomSpan ⟨374,by decide⟩) (atomLeft ⟨374,by decide⟩) (atomRight ⟨374,by decide⟩) := by
  have hs : atomSpan ⟨374,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨374,by decide⟩ = (⟨161875,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨374,by decide⟩ = (⟨214273,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n374_0_0j0
  · exact n374_0_0j1
  · exact n374_0_0j2
  · exact n374_0_0j3
  · exact n374_0_0j4
  · exact n374_0_0j5
  · exact n374_0_0j6
  · exact n374_0_0j7
  · exact n374_0_0j8
  · exact n374_0_0j9
  · exact n374_0_0j10
private theorem n375_0_0j0 : SpanFeatureComponent (atomOwner ⟨375,by decide⟩) 0 (⟨214273,88473600,by decide,by decide⟩ : ℚ) (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n375_0_0v (by simp) n375_0_0t0
private theorem n375_0_0j1 : SpanFeatureComponent (atomOwner ⟨375,by decide⟩) 0 (⟨214273,88473600,by decide,by decide⟩ : ℚ) (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n375_0_0v (by simp) n375_0_0t1
private theorem n375_0_0j2 : SpanFeatureComponent (atomOwner ⟨375,by decide⟩) 0 (⟨214273,88473600,by decide,by decide⟩ : ℚ) (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n375_0_0v (by simp) n375_0_0t2
private theorem n375_0_0j3 : SpanFeatureComponent (atomOwner ⟨375,by decide⟩) 0 (⟨214273,88473600,by decide,by decide⟩ : ℚ) (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n375_0_0v (by simp) n375_0_0t3
private theorem n375_0_0j5 : SpanFeatureComponent (atomOwner ⟨375,by decide⟩) 0 (⟨214273,88473600,by decide,by decide⟩ : ℚ) (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n375_0_0v (by simp) n375_0_0t5
private theorem n375_0_0j6 : SpanFeatureComponent (atomOwner ⟨375,by decide⟩) 0 (⟨214273,88473600,by decide,by decide⟩ : ℚ) (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n375_0_0v (fun _ => activeSpan0) n375_0_0t6
private theorem n375_0_0j7 : SpanFeatureComponent (atomOwner ⟨375,by decide⟩) 0 (⟨214273,88473600,by decide,by decide⟩ : ℚ) (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n375_0_0v (by simp) n375_0_0t7
private theorem n375_0_0j8 : SpanFeatureComponent (atomOwner ⟨375,by decide⟩) 0 (⟨214273,88473600,by decide,by decide⟩ : ℚ) (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n375_0_0v (by simp) n375_0_0t8
private theorem n375_0_0j9 : SpanFeatureComponent (atomOwner ⟨375,by decide⟩) 0 (⟨214273,88473600,by decide,by decide⟩ : ℚ) (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n375_0_0v (by simp) n375_0_0t9
private theorem n375_0_0j4 : SpanFeatureComponent (atomOwner ⟨375,by decide⟩) 0 (⟨214273,88473600,by decide,by decide⟩ : ℚ) (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue375_valid endpointValue376_valid endpointPass375_4
private theorem n375_0_0j10 : SpanFeatureComponent (atomOwner ⟨375,by decide⟩) 0 (⟨214273,88473600,by decide,by decide⟩ : ℚ) (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue375_valid endpointValue376_valid endpointPass375_10
theorem atomReplay375 : Numerics.SpanFeatureBounds (atomOwner ⟨375,by decide⟩) (atomSpan ⟨375,by decide⟩) (atomLeft ⟨375,by decide⟩) (atomRight ⟨375,by decide⟩) := by
  have hs : atomSpan ⟨375,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨375,by decide⟩ = (⟨214273,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨375,by decide⟩ = (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n375_0_0j0
  · exact n375_0_0j1
  · exact n375_0_0j2
  · exact n375_0_0j3
  · exact n375_0_0j4
  · exact n375_0_0j5
  · exact n375_0_0j6
  · exact n375_0_0j7
  · exact n375_0_0j8
  · exact n375_0_0j9
  · exact n375_0_0j10
private theorem n376_0_0j0 : SpanFeatureComponent (atomOwner ⟨376,by decide⟩) 0 (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) (⟨512001,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n376_0_0v (by simp) n376_0_0t0
private theorem n376_0_0j1 : SpanFeatureComponent (atomOwner ⟨376,by decide⟩) 0 (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) (⟨512001,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n376_0_0v (by simp) n376_0_0t1
private theorem n376_0_0j2 : SpanFeatureComponent (atomOwner ⟨376,by decide⟩) 0 (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) (⟨512001,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n376_0_0v (by simp) n376_0_0t2
private theorem n376_0_0j3 : SpanFeatureComponent (atomOwner ⟨376,by decide⟩) 0 (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) (⟨512001,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n376_0_0v (by simp) n376_0_0t3
private theorem n376_0_0j5 : SpanFeatureComponent (atomOwner ⟨376,by decide⟩) 0 (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) (⟨512001,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n376_0_0v (by simp) n376_0_0t5
private theorem n376_0_0j6 : SpanFeatureComponent (atomOwner ⟨376,by decide⟩) 0 (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) (⟨512001,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n376_0_0v (fun _ => activeSpan0) n376_0_0t6
private theorem n376_0_0j7 : SpanFeatureComponent (atomOwner ⟨376,by decide⟩) 0 (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) (⟨512001,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n376_0_0v (by simp) n376_0_0t7
private theorem n376_0_0j8 : SpanFeatureComponent (atomOwner ⟨376,by decide⟩) 0 (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) (⟨512001,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n376_0_0v (by simp) n376_0_0t8
private theorem n376_0_0j9 : SpanFeatureComponent (atomOwner ⟨376,by decide⟩) 0 (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) (⟨512001,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n376_0_0v (by simp) n376_0_0t9
private theorem n376_0_0j4 : SpanFeatureComponent (atomOwner ⟨376,by decide⟩) 0 (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) (⟨512001,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue376_valid endpointValue377_valid endpointPass376_4
private theorem n376_0_0j10 : SpanFeatureComponent (atomOwner ⟨376,by decide⟩) 0 (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) (⟨512001,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue376_valid endpointValue377_valid endpointPass376_10
theorem atomReplay376 : Numerics.SpanFeatureBounds (atomOwner ⟨376,by decide⟩) (atomSpan ⟨376,by decide⟩) (atomLeft ⟨376,by decide⟩) (atomRight ⟨376,by decide⟩) := by
  have hs : atomSpan ⟨376,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨376,by decide⟩ = (⟨4405999,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨376,by decide⟩ = (⟨512001,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n376_0_0j0
  · exact n376_0_0j1
  · exact n376_0_0j2
  · exact n376_0_0j3
  · exact n376_0_0j4
  · exact n376_0_0j5
  · exact n376_0_0j6
  · exact n376_0_0j7
  · exact n376_0_0j8
  · exact n376_0_0j9
  · exact n376_0_0j10
private theorem n377_0_0j0 : SpanFeatureComponent (atomOwner ⟨377,by decide⟩) 0 (⟨512001,209715200,by decide,by decide⟩ : ℚ) (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n377_0_0v (by simp) n377_0_0t0
private theorem n377_0_0j1 : SpanFeatureComponent (atomOwner ⟨377,by decide⟩) 0 (⟨512001,209715200,by decide,by decide⟩ : ℚ) (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n377_0_0v (by simp) n377_0_0t1
private theorem n377_0_0j2 : SpanFeatureComponent (atomOwner ⟨377,by decide⟩) 0 (⟨512001,209715200,by decide,by decide⟩ : ℚ) (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n377_0_0v (by simp) n377_0_0t2
private theorem n377_0_0j3 : SpanFeatureComponent (atomOwner ⟨377,by decide⟩) 0 (⟨512001,209715200,by decide,by decide⟩ : ℚ) (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n377_0_0v (by simp) n377_0_0t3
private theorem n377_0_0j5 : SpanFeatureComponent (atomOwner ⟨377,by decide⟩) 0 (⟨512001,209715200,by decide,by decide⟩ : ℚ) (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n377_0_0v (by simp) n377_0_0t5
private theorem n377_0_0j6 : SpanFeatureComponent (atomOwner ⟨377,by decide⟩) 0 (⟨512001,209715200,by decide,by decide⟩ : ℚ) (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n377_0_0v (fun _ => activeSpan0) n377_0_0t6
private theorem n377_0_0j7 : SpanFeatureComponent (atomOwner ⟨377,by decide⟩) 0 (⟨512001,209715200,by decide,by decide⟩ : ℚ) (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n377_0_0v (by simp) n377_0_0t7
private theorem n377_0_0j8 : SpanFeatureComponent (atomOwner ⟨377,by decide⟩) 0 (⟨512001,209715200,by decide,by decide⟩ : ℚ) (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n377_0_0v (by simp) n377_0_0t8
private theorem n377_0_0j9 : SpanFeatureComponent (atomOwner ⟨377,by decide⟩) 0 (⟨512001,209715200,by decide,by decide⟩ : ℚ) (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n377_0_0v (by simp) n377_0_0t9
private theorem n377_0_0j4 : SpanFeatureComponent (atomOwner ⟨377,by decide⟩) 0 (⟨512001,209715200,by decide,by decide⟩ : ℚ) (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue377_valid endpointValue378_valid endpointPass377_4
private theorem n377_0_0j10 : SpanFeatureComponent (atomOwner ⟨377,by decide⟩) 0 (⟨512001,209715200,by decide,by decide⟩ : ℚ) (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue377_valid endpointValue378_valid endpointPass377_10
theorem atomReplay377 : Numerics.SpanFeatureBounds (atomOwner ⟨377,by decide⟩) (atomSpan ⟨377,by decide⟩) (atomLeft ⟨377,by decide⟩) (atomRight ⟨377,by decide⟩) := by
  have hs : atomSpan ⟨377,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨377,by decide⟩ = (⟨512001,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨377,by decide⟩ = (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n377_0_0j0
  · exact n377_0_0j1
  · exact n377_0_0j2
  · exact n377_0_0j3
  · exact n377_0_0j4
  · exact n377_0_0j5
  · exact n377_0_0j6
  · exact n377_0_0j7
  · exact n377_0_0j8
  · exact n377_0_0j9
  · exact n377_0_0j10
private theorem n378_0_0j0 : SpanFeatureComponent (atomOwner ⟨378,by decide⟩) 0 (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) (⟨69673,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n378_0_0v (by simp) n378_0_0t0
private theorem n378_0_0j1 : SpanFeatureComponent (atomOwner ⟨378,by decide⟩) 0 (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) (⟨69673,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n378_0_0v (by simp) n378_0_0t1
private theorem n378_0_0j2 : SpanFeatureComponent (atomOwner ⟨378,by decide⟩) 0 (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) (⟨69673,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n378_0_0v (by simp) n378_0_0t2
private theorem n378_0_0j3 : SpanFeatureComponent (atomOwner ⟨378,by decide⟩) 0 (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) (⟨69673,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n378_0_0v (by simp) n378_0_0t3
private theorem n378_0_0j5 : SpanFeatureComponent (atomOwner ⟨378,by decide⟩) 0 (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) (⟨69673,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n378_0_0v (by simp) n378_0_0t5
private theorem n378_0_0j6 : SpanFeatureComponent (atomOwner ⟨378,by decide⟩) 0 (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) (⟨69673,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n378_0_0v (fun _ => activeSpan0) n378_0_0t6
private theorem n378_0_0j7 : SpanFeatureComponent (atomOwner ⟨378,by decide⟩) 0 (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) (⟨69673,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n378_0_0v (by simp) n378_0_0t7
private theorem n378_0_0j8 : SpanFeatureComponent (atomOwner ⟨378,by decide⟩) 0 (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) (⟨69673,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n378_0_0v (by simp) n378_0_0t8
private theorem n378_0_0j9 : SpanFeatureComponent (atomOwner ⟨378,by decide⟩) 0 (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) (⟨69673,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n378_0_0v (by simp) n378_0_0t9
private theorem n378_0_0j4 : SpanFeatureComponent (atomOwner ⟨378,by decide⟩) 0 (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) (⟨69673,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue378_valid endpointValue379_valid endpointPass378_4
private theorem n378_0_0j10 : SpanFeatureComponent (atomOwner ⟨378,by decide⟩) 0 (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) (⟨69673,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue378_valid endpointValue379_valid endpointPass378_10
theorem atomReplay378 : Numerics.SpanFeatureBounds (atomOwner ⟨378,by decide⟩) (atomSpan ⟨378,by decide⟩) (atomLeft ⟨378,by decide⟩) (atomRight ⟨378,by decide⟩) := by
  have hs : atomSpan ⟨378,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨378,by decide⟩ = (⟨111034493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨378,by decide⟩ = (⟨69673,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n378_0_0j0
  · exact n378_0_0j1
  · exact n378_0_0j2
  · exact n378_0_0j3
  · exact n378_0_0j4
  · exact n378_0_0j5
  · exact n378_0_0j6
  · exact n378_0_0j7
  · exact n378_0_0j8
  · exact n378_0_0j9
  · exact n378_0_0j10
private theorem n379_0_0j0 : SpanFeatureComponent (atomOwner ⟨379,by decide⟩) 0 (⟨69673,28311552,by decide,by decide⟩ : ℚ) (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n379_0_0v (by simp) n379_0_0t0
private theorem n379_0_0j1 : SpanFeatureComponent (atomOwner ⟨379,by decide⟩) 0 (⟨69673,28311552,by decide,by decide⟩ : ℚ) (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n379_0_0v (by simp) n379_0_0t1
private theorem n379_0_0j2 : SpanFeatureComponent (atomOwner ⟨379,by decide⟩) 0 (⟨69673,28311552,by decide,by decide⟩ : ℚ) (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n379_0_0v (by simp) n379_0_0t2
private theorem n379_0_0j3 : SpanFeatureComponent (atomOwner ⟨379,by decide⟩) 0 (⟨69673,28311552,by decide,by decide⟩ : ℚ) (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n379_0_0v (by simp) n379_0_0t3
private theorem n379_0_0j5 : SpanFeatureComponent (atomOwner ⟨379,by decide⟩) 0 (⟨69673,28311552,by decide,by decide⟩ : ℚ) (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n379_0_0v (by simp) n379_0_0t5
private theorem n379_0_0j6 : SpanFeatureComponent (atomOwner ⟨379,by decide⟩) 0 (⟨69673,28311552,by decide,by decide⟩ : ℚ) (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n379_0_0v (fun _ => activeSpan0) n379_0_0t6
private theorem n379_0_0j7 : SpanFeatureComponent (atomOwner ⟨379,by decide⟩) 0 (⟨69673,28311552,by decide,by decide⟩ : ℚ) (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n379_0_0v (by simp) n379_0_0t7
private theorem n379_0_0j8 : SpanFeatureComponent (atomOwner ⟨379,by decide⟩) 0 (⟨69673,28311552,by decide,by decide⟩ : ℚ) (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n379_0_0v (by simp) n379_0_0t8
private theorem n379_0_0j9 : SpanFeatureComponent (atomOwner ⟨379,by decide⟩) 0 (⟨69673,28311552,by decide,by decide⟩ : ℚ) (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n379_0_0v (by simp) n379_0_0t9
private theorem n379_0_0j4 : SpanFeatureComponent (atomOwner ⟨379,by decide⟩) 0 (⟨69673,28311552,by decide,by decide⟩ : ℚ) (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue379_valid endpointValue380_valid endpointPass379_4
private theorem n379_0_0j10 : SpanFeatureComponent (atomOwner ⟨379,by decide⟩) 0 (⟨69673,28311552,by decide,by decide⟩ : ℚ) (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue379_valid endpointValue380_valid endpointPass379_10
theorem atomReplay379 : Numerics.SpanFeatureBounds (atomOwner ⟨379,by decide⟩) (atomSpan ⟨379,by decide⟩) (atomLeft ⟨379,by decide⟩) (atomRight ⟨379,by decide⟩) := by
  have hs : atomSpan ⟨379,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨379,by decide⟩ = (⟨69673,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨379,by decide⟩ = (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n379_0_0j0
  · exact n379_0_0j1
  · exact n379_0_0j2
  · exact n379_0_0j3
  · exact n379_0_0j4
  · exact n379_0_0j5
  · exact n379_0_0j6
  · exact n379_0_0j7
  · exact n379_0_0j8
  · exact n379_0_0j9
  · exact n379_0_0j10
private theorem n380_0_0j0 : SpanFeatureComponent (atomOwner ⟨380,by decide⟩) 0 (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n380_0_0v (by simp) n380_0_0t0
private theorem n380_0_0j1 : SpanFeatureComponent (atomOwner ⟨380,by decide⟩) 0 (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n380_0_0v (by simp) n380_0_0t1
private theorem n380_0_0j2 : SpanFeatureComponent (atomOwner ⟨380,by decide⟩) 0 (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n380_0_0v (by simp) n380_0_0t2
private theorem n380_0_0j3 : SpanFeatureComponent (atomOwner ⟨380,by decide⟩) 0 (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n380_0_0v (by simp) n380_0_0t3
private theorem n380_0_0j5 : SpanFeatureComponent (atomOwner ⟨380,by decide⟩) 0 (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n380_0_0v (by simp) n380_0_0t5
private theorem n380_0_0j6 : SpanFeatureComponent (atomOwner ⟨380,by decide⟩) 0 (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n380_0_0v (fun _ => activeSpan0) n380_0_0t6
private theorem n380_0_0j7 : SpanFeatureComponent (atomOwner ⟨380,by decide⟩) 0 (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n380_0_0v (by simp) n380_0_0t7
private theorem n380_0_0j8 : SpanFeatureComponent (atomOwner ⟨380,by decide⟩) 0 (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n380_0_0v (by simp) n380_0_0t8
private theorem n380_0_0j9 : SpanFeatureComponent (atomOwner ⟨380,by decide⟩) 0 (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n380_0_0v (by simp) n380_0_0t9
private theorem n380_0_0j4 : SpanFeatureComponent (atomOwner ⟨380,by decide⟩) 0 (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue380_valid endpointValue381_valid endpointPass380_4
private theorem n380_0_0j10 : SpanFeatureComponent (atomOwner ⟨380,by decide⟩) 0 (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue380_valid endpointValue381_valid endpointPass380_10
theorem atomReplay380 : Numerics.SpanFeatureBounds (atomOwner ⟨380,by decide⟩) (atomSpan ⟨380,by decide⟩) (atomLeft ⟨380,by decide⟩) (atomRight ⟨380,by decide⟩) := by
  have hs : atomSpan ⟨380,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨380,by decide⟩ = (⟨4145153,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨380,by decide⟩ = (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n380_0_0j0
  · exact n380_0_0j1
  · exact n380_0_0j2
  · exact n380_0_0j3
  · exact n380_0_0j4
  · exact n380_0_0j5
  · exact n380_0_0j6
  · exact n380_0_0j7
  · exact n380_0_0j8
  · exact n380_0_0j9
  · exact n380_0_0j10
private theorem n381_0_0j0 : SpanFeatureComponent (atomOwner ⟨381,by decide⟩) 0 (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n381_0_0v (by simp) n381_0_0t0
private theorem n381_0_0j1 : SpanFeatureComponent (atomOwner ⟨381,by decide⟩) 0 (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n381_0_0v (by simp) n381_0_0t1
private theorem n381_0_0j2 : SpanFeatureComponent (atomOwner ⟨381,by decide⟩) 0 (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n381_0_0v (by simp) n381_0_0t2
private theorem n381_0_0j3 : SpanFeatureComponent (atomOwner ⟨381,by decide⟩) 0 (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n381_0_0v (by simp) n381_0_0t3
private theorem n381_0_0j5 : SpanFeatureComponent (atomOwner ⟨381,by decide⟩) 0 (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n381_0_0v (by simp) n381_0_0t5
private theorem n381_0_0j6 : SpanFeatureComponent (atomOwner ⟨381,by decide⟩) 0 (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n381_0_0v (fun _ => activeSpan0) n381_0_0t6
private theorem n381_0_0j7 : SpanFeatureComponent (atomOwner ⟨381,by decide⟩) 0 (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n381_0_0v (by simp) n381_0_0t7
private theorem n381_0_0j8 : SpanFeatureComponent (atomOwner ⟨381,by decide⟩) 0 (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n381_0_0v (by simp) n381_0_0t8
private theorem n381_0_0j9 : SpanFeatureComponent (atomOwner ⟨381,by decide⟩) 0 (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n381_0_0v (by simp) n381_0_0t9
private theorem n381_0_0j4 : SpanFeatureComponent (atomOwner ⟨381,by decide⟩) 0 (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue381_valid endpointValue382_valid endpointPass381_4
private theorem n381_0_0j10 : SpanFeatureComponent (atomOwner ⟨381,by decide⟩) 0 (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue381_valid endpointValue382_valid endpointPass381_10
theorem atomReplay381 : Numerics.SpanFeatureBounds (atomOwner ⟨381,by decide⟩) (atomSpan ⟨381,by decide⟩) (atomLeft ⟨381,by decide⟩) (atomRight ⟨381,by decide⟩) := by
  have hs : atomSpan ⟨381,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨381,by decide⟩ = (⟨2809037,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨381,by decide⟩ = (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n381_0_0j0
  · exact n381_0_0j1
  · exact n381_0_0j2
  · exact n381_0_0j3
  · exact n381_0_0j4
  · exact n381_0_0j5
  · exact n381_0_0j6
  · exact n381_0_0j7
  · exact n381_0_0j8
  · exact n381_0_0j9
  · exact n381_0_0j10
private theorem n382_0_0j0 : SpanFeatureComponent (atomOwner ⟨382,by decide⟩) 0 (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) (⟨1,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n382_0_0v (by simp) n382_0_0t0
private theorem n382_0_0j1 : SpanFeatureComponent (atomOwner ⟨382,by decide⟩) 0 (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) (⟨1,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n382_0_0v (by simp) n382_0_0t1
private theorem n382_0_0j2 : SpanFeatureComponent (atomOwner ⟨382,by decide⟩) 0 (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) (⟨1,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n382_0_0v (by simp) n382_0_0t2
private theorem n382_0_0j3 : SpanFeatureComponent (atomOwner ⟨382,by decide⟩) 0 (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) (⟨1,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n382_0_0v (by simp) n382_0_0t3
private theorem n382_0_0j5 : SpanFeatureComponent (atomOwner ⟨382,by decide⟩) 0 (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) (⟨1,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n382_0_0v (by simp) n382_0_0t5
private theorem n382_0_0j6 : SpanFeatureComponent (atomOwner ⟨382,by decide⟩) 0 (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) (⟨1,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n382_0_0v (fun _ => activeSpan0) n382_0_0t6
private theorem n382_0_0j7 : SpanFeatureComponent (atomOwner ⟨382,by decide⟩) 0 (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) (⟨1,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n382_0_0v (by simp) n382_0_0t7
private theorem n382_0_0j8 : SpanFeatureComponent (atomOwner ⟨382,by decide⟩) 0 (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) (⟨1,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n382_0_0v (by simp) n382_0_0t8
private theorem n382_0_0j9 : SpanFeatureComponent (atomOwner ⟨382,by decide⟩) 0 (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) (⟨1,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n382_0_0v (by simp) n382_0_0t9
private theorem n382_0_0j4 : SpanFeatureComponent (atomOwner ⟨382,by decide⟩) 0 (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) (⟨1,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue382_valid endpointValue383_valid endpointPass382_4
private theorem n382_0_0j10 : SpanFeatureComponent (atomOwner ⟨382,by decide⟩) 0 (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) (⟨1,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue382_valid endpointValue383_valid endpointPass382_10
theorem atomReplay382 : Numerics.SpanFeatureBounds (atomOwner ⟨382,by decide⟩) (atomSpan ⟨382,by decide⟩) (atomLeft ⟨382,by decide⟩) (atomRight ⟨382,by decide⟩) := by
  have hs : atomSpan ⟨382,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨382,by decide⟩ = (⟨112803841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨382,by decide⟩ = (⟨1,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n382_0_0j0
  · exact n382_0_0j1
  · exact n382_0_0j2
  · exact n382_0_0j3
  · exact n382_0_0j4
  · exact n382_0_0j5
  · exact n382_0_0j6
  · exact n382_0_0j7
  · exact n382_0_0j8
  · exact n382_0_0j9
  · exact n382_0_0j10
private theorem n383_0_0j0 : SpanFeatureComponent (atomOwner ⟨383,by decide⟩) 0 (⟨1,400,by decide,by decide⟩ : ℚ) (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n383_0_0v (by simp) n383_0_0t0
private theorem n383_0_0j1 : SpanFeatureComponent (atomOwner ⟨383,by decide⟩) 0 (⟨1,400,by decide,by decide⟩ : ℚ) (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n383_0_0v (by simp) n383_0_0t1
private theorem n383_0_0j2 : SpanFeatureComponent (atomOwner ⟨383,by decide⟩) 0 (⟨1,400,by decide,by decide⟩ : ℚ) (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n383_0_0v (by simp) n383_0_0t2
private theorem n383_0_0j3 : SpanFeatureComponent (atomOwner ⟨383,by decide⟩) 0 (⟨1,400,by decide,by decide⟩ : ℚ) (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n383_0_0v (by simp) n383_0_0t3
private theorem n383_0_0j5 : SpanFeatureComponent (atomOwner ⟨383,by decide⟩) 0 (⟨1,400,by decide,by decide⟩ : ℚ) (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n383_0_0v (by simp) n383_0_0t5
private theorem n383_0_0j6 : SpanFeatureComponent (atomOwner ⟨383,by decide⟩) 0 (⟨1,400,by decide,by decide⟩ : ℚ) (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n383_0_0v (fun _ => activeSpan0) n383_0_0t6
private theorem n383_0_0j7 : SpanFeatureComponent (atomOwner ⟨383,by decide⟩) 0 (⟨1,400,by decide,by decide⟩ : ℚ) (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n383_0_0v (by simp) n383_0_0t7
private theorem n383_0_0j8 : SpanFeatureComponent (atomOwner ⟨383,by decide⟩) 0 (⟨1,400,by decide,by decide⟩ : ℚ) (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n383_0_0v (by simp) n383_0_0t8
private theorem n383_0_0j9 : SpanFeatureComponent (atomOwner ⟨383,by decide⟩) 0 (⟨1,400,by decide,by decide⟩ : ℚ) (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n383_0_0v (by simp) n383_0_0t9
private theorem n383_0_0j4 : SpanFeatureComponent (atomOwner ⟨383,by decide⟩) 0 (⟨1,400,by decide,by decide⟩ : ℚ) (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue383_valid endpointValue384_valid endpointPass383_4
private theorem n383_0_0j10 : SpanFeatureComponent (atomOwner ⟨383,by decide⟩) 0 (⟨1,400,by decide,by decide⟩ : ℚ) (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue383_valid endpointValue384_valid endpointPass383_10
theorem atomReplay383 : Numerics.SpanFeatureBounds (atomOwner ⟨383,by decide⟩) (atomSpan ⟨383,by decide⟩) (atomLeft ⟨383,by decide⟩) (atomRight ⟨383,by decide⟩) := by
  have hs : atomSpan ⟨383,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨383,by decide⟩ = (⟨1,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨383,by decide⟩ = (⟨4547543,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n383_0_0j0
  · exact n383_0_0j1
  · exact n383_0_0j2
  · exact n383_0_0j3
  · exact n383_0_0j4
  · exact n383_0_0j5
  · exact n383_0_0j6
  · exact n383_0_0j7
  · exact n383_0_0j8
  · exact n383_0_0j9
  · exact n383_0_0j10

theorem replayPart11 : CoversIndices AtomReplayed 352 384 := by
  refine coversIndices_of_fin (P := AtomReplayed) 352 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay352
  · intro h
    exact atomReplay353
  · intro h
    exact atomReplay354
  · intro h
    exact atomReplay355
  · intro h
    exact atomReplay356
  · intro h
    exact atomReplay357
  · intro h
    exact atomReplay358
  · intro h
    exact atomReplay359
  · intro h
    exact atomReplay360
  · intro h
    exact atomReplay361
  · intro h
    exact atomReplay362
  · intro h
    exact atomReplay363
  · intro h
    exact atomReplay364
  · intro h
    exact atomReplay365
  · intro h
    exact atomReplay366
  · intro h
    exact atomReplay367
  · intro h
    exact atomReplay368
  · intro h
    exact atomReplay369
  · intro h
    exact atomReplay370
  · intro h
    exact atomReplay371
  · intro h
    exact atomReplay372
  · intro h
    exact atomReplay373
  · intro h
    exact atomReplay374
  · intro h
    exact atomReplay375
  · intro h
    exact atomReplay376
  · intro h
    exact atomReplay377
  · intro h
    exact atomReplay378
  · intro h
    exact atomReplay379
  · intro h
    exact atomReplay380
  · intro h
    exact atomReplay381
  · intro h
    exact atomReplay382
  · intro h
    exact atomReplay383
end Frankl.CertificateFeature
