import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part174
import Frankl.CertificateFeatureReplay.Part172
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5568_0_0j0 : SpanFeatureComponent (atomOwner ⟨5568,by decide⟩) 129 (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) (⟨27071141,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5568_0_0v (by simp) n5568_0_0t0
private theorem n5568_0_0j1 : SpanFeatureComponent (atomOwner ⟨5568,by decide⟩) 129 (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) (⟨27071141,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5568_0_0v (by simp) n5568_0_0t1
private theorem n5568_0_0j2 : SpanFeatureComponent (atomOwner ⟨5568,by decide⟩) 129 (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) (⟨27071141,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5568_0_0v (by simp) n5568_0_0t2
private theorem n5568_0_0j3 : SpanFeatureComponent (atomOwner ⟨5568,by decide⟩) 129 (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) (⟨27071141,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5568_0_0v (by simp) n5568_0_0t3
private theorem n5568_0_0j5 : SpanFeatureComponent (atomOwner ⟨5568,by decide⟩) 129 (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) (⟨27071141,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5568_0_0v (by simp) n5568_0_0t5
private theorem n5568_0_0j6 : SpanFeatureComponent (atomOwner ⟨5568,by decide⟩) 129 (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) (⟨27071141,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5568_0_0v (fun _ => activeSpan129) n5568_0_0t6
private theorem n5568_0_0j7 : SpanFeatureComponent (atomOwner ⟨5568,by decide⟩) 129 (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) (⟨27071141,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5568_0_0v (by simp) n5568_0_0t7
private theorem n5568_0_0j8 : SpanFeatureComponent (atomOwner ⟨5568,by decide⟩) 129 (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) (⟨27071141,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5568_0_0v (by simp) n5568_0_0t8
private theorem n5568_0_0j9 : SpanFeatureComponent (atomOwner ⟨5568,by decide⟩) 129 (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) (⟨27071141,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5568_0_0v (by simp) n5568_0_0t9
private theorem n5568_0_0j4 : SpanFeatureComponent (atomOwner ⟨5568,by decide⟩) 129 (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) (⟨27071141,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5568_valid endpointValue5569_valid endpointPass5568_4
private theorem n5568_0_0j10 : SpanFeatureComponent (atomOwner ⟨5568,by decide⟩) 129 (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) (⟨27071141,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5568_valid endpointValue5569_valid endpointPass5568_10
theorem atomReplay5568 : Numerics.SpanFeatureBounds (atomOwner ⟨5568,by decide⟩) (atomSpan ⟨5568,by decide⟩) (atomLeft ⟨5568,by decide⟩) (atomRight ⟨5568,by decide⟩) := by
  have hs : atomSpan ⟨5568,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5568,by decide⟩ = (⟨29236572199,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5568,by decide⟩ = (⟨27071141,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5568_0_0j0
  · exact n5568_0_0j1
  · exact n5568_0_0j2
  · exact n5568_0_0j3
  · exact n5568_0_0j4
  · exact n5568_0_0j5
  · exact n5568_0_0j6
  · exact n5568_0_0j7
  · exact n5568_0_0j8
  · exact n5568_0_0j9
  · exact n5568_0_0j10
private theorem n5569_0_0j0 : SpanFeatureComponent (atomOwner ⟨5569,by decide⟩) 129 (⟨27071141,41943040,by decide,by decide⟩ : ℚ) (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5569_0_0v (by simp) n5569_0_0t0
private theorem n5569_0_0j1 : SpanFeatureComponent (atomOwner ⟨5569,by decide⟩) 129 (⟨27071141,41943040,by decide,by decide⟩ : ℚ) (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5569_0_0v (by simp) n5569_0_0t1
private theorem n5569_0_0j2 : SpanFeatureComponent (atomOwner ⟨5569,by decide⟩) 129 (⟨27071141,41943040,by decide,by decide⟩ : ℚ) (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5569_0_0v (by simp) n5569_0_0t2
private theorem n5569_0_0j3 : SpanFeatureComponent (atomOwner ⟨5569,by decide⟩) 129 (⟨27071141,41943040,by decide,by decide⟩ : ℚ) (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5569_0_0v (by simp) n5569_0_0t3
private theorem n5569_0_0j5 : SpanFeatureComponent (atomOwner ⟨5569,by decide⟩) 129 (⟨27071141,41943040,by decide,by decide⟩ : ℚ) (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5569_0_0v (by simp) n5569_0_0t5
private theorem n5569_0_0j6 : SpanFeatureComponent (atomOwner ⟨5569,by decide⟩) 129 (⟨27071141,41943040,by decide,by decide⟩ : ℚ) (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5569_0_0v (fun _ => activeSpan129) n5569_0_0t6
private theorem n5569_0_0j7 : SpanFeatureComponent (atomOwner ⟨5569,by decide⟩) 129 (⟨27071141,41943040,by decide,by decide⟩ : ℚ) (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5569_0_0v (by simp) n5569_0_0t7
private theorem n5569_0_0j8 : SpanFeatureComponent (atomOwner ⟨5569,by decide⟩) 129 (⟨27071141,41943040,by decide,by decide⟩ : ℚ) (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5569_0_0v (by simp) n5569_0_0t8
private theorem n5569_0_0j9 : SpanFeatureComponent (atomOwner ⟨5569,by decide⟩) 129 (⟨27071141,41943040,by decide,by decide⟩ : ℚ) (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5569_0_0v (by simp) n5569_0_0t9
private theorem n5569_0_0j4 : SpanFeatureComponent (atomOwner ⟨5569,by decide⟩) 129 (⟨27071141,41943040,by decide,by decide⟩ : ℚ) (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5569_valid endpointValue5570_valid endpointPass5569_4
private theorem n5569_0_0j10 : SpanFeatureComponent (atomOwner ⟨5569,by decide⟩) 129 (⟨27071141,41943040,by decide,by decide⟩ : ℚ) (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5569_valid endpointValue5570_valid endpointPass5569_10
theorem atomReplay5569 : Numerics.SpanFeatureBounds (atomOwner ⟨5569,by decide⟩) (atomSpan ⟨5569,by decide⟩) (atomLeft ⟨5569,by decide⟩) (atomRight ⟨5569,by decide⟩) := by
  have hs : atomSpan ⟨5569,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5569,by decide⟩ = (⟨27071141,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5569,by decide⟩ = (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5569_0_0j0
  · exact n5569_0_0j1
  · exact n5569_0_0j2
  · exact n5569_0_0j3
  · exact n5569_0_0j4
  · exact n5569_0_0j5
  · exact n5569_0_0j6
  · exact n5569_0_0j7
  · exact n5569_0_0j8
  · exact n5569_0_0j9
  · exact n5569_0_0j10
private theorem n5570_0_0j0 : SpanFeatureComponent (atomOwner ⟨5570,by decide⟩) 129 (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) (⟨456833701,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5570_0_0v (by simp) n5570_0_0t0
private theorem n5570_0_0j1 : SpanFeatureComponent (atomOwner ⟨5570,by decide⟩) 129 (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) (⟨456833701,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5570_0_0v (by simp) n5570_0_0t1
private theorem n5570_0_0j2 : SpanFeatureComponent (atomOwner ⟨5570,by decide⟩) 129 (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) (⟨456833701,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5570_0_0v (by simp) n5570_0_0t2
private theorem n5570_0_0j3 : SpanFeatureComponent (atomOwner ⟨5570,by decide⟩) 129 (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) (⟨456833701,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5570_0_0v (by simp) n5570_0_0t3
private theorem n5570_0_0j5 : SpanFeatureComponent (atomOwner ⟨5570,by decide⟩) 129 (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) (⟨456833701,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5570_0_0v (by simp) n5570_0_0t5
private theorem n5570_0_0j6 : SpanFeatureComponent (atomOwner ⟨5570,by decide⟩) 129 (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) (⟨456833701,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5570_0_0v (fun _ => activeSpan129) n5570_0_0t6
private theorem n5570_0_0j7 : SpanFeatureComponent (atomOwner ⟨5570,by decide⟩) 129 (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) (⟨456833701,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5570_0_0v (by simp) n5570_0_0t7
private theorem n5570_0_0j8 : SpanFeatureComponent (atomOwner ⟨5570,by decide⟩) 129 (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) (⟨456833701,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5570_0_0v (by simp) n5570_0_0t8
private theorem n5570_0_0j9 : SpanFeatureComponent (atomOwner ⟨5570,by decide⟩) 129 (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) (⟨456833701,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5570_0_0v (by simp) n5570_0_0t9
private theorem n5570_0_0j4 : SpanFeatureComponent (atomOwner ⟨5570,by decide⟩) 129 (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) (⟨456833701,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5570_valid endpointValue5571_valid endpointPass5570_4
private theorem n5570_0_0j10 : SpanFeatureComponent (atomOwner ⟨5570,by decide⟩) 129 (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) (⟨456833701,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5570_valid endpointValue5571_valid endpointPass5570_10
theorem atomReplay5570 : Numerics.SpanFeatureBounds (atomOwner ⟨5570,by decide⟩) (atomSpan ⟨5570,by decide⟩) (atomLeft ⟨5570,by decide⟩) (atomRight ⟨5570,by decide⟩) := by
  have hs : atomSpan ⟨5570,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5570,by decide⟩ = (⟨29237093837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5570,by decide⟩ = (⟨456833701,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5570_0_0j0
  · exact n5570_0_0j1
  · exact n5570_0_0j2
  · exact n5570_0_0j3
  · exact n5570_0_0j4
  · exact n5570_0_0j5
  · exact n5570_0_0j6
  · exact n5570_0_0j7
  · exact n5570_0_0j8
  · exact n5570_0_0j9
  · exact n5570_0_0j10
private theorem n5571_0_0j0 : SpanFeatureComponent (atomOwner ⟨5571,by decide⟩) 129 (⟨456833701,707788800,by decide,by decide⟩ : ℚ) (⟨216574973,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5571_0_0v (by simp) n5571_0_0t0
private theorem n5571_0_0j1 : SpanFeatureComponent (atomOwner ⟨5571,by decide⟩) 129 (⟨456833701,707788800,by decide,by decide⟩ : ℚ) (⟨216574973,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5571_0_0v (by simp) n5571_0_0t1
private theorem n5571_0_0j2 : SpanFeatureComponent (atomOwner ⟨5571,by decide⟩) 129 (⟨456833701,707788800,by decide,by decide⟩ : ℚ) (⟨216574973,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5571_0_0v (by simp) n5571_0_0t2
private theorem n5571_0_0j3 : SpanFeatureComponent (atomOwner ⟨5571,by decide⟩) 129 (⟨456833701,707788800,by decide,by decide⟩ : ℚ) (⟨216574973,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5571_0_0v (by simp) n5571_0_0t3
private theorem n5571_0_0j5 : SpanFeatureComponent (atomOwner ⟨5571,by decide⟩) 129 (⟨456833701,707788800,by decide,by decide⟩ : ℚ) (⟨216574973,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5571_0_0v (by simp) n5571_0_0t5
private theorem n5571_0_0j6 : SpanFeatureComponent (atomOwner ⟨5571,by decide⟩) 129 (⟨456833701,707788800,by decide,by decide⟩ : ℚ) (⟨216574973,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5571_0_0v (fun _ => activeSpan129) n5571_0_0t6
private theorem n5571_0_0j7 : SpanFeatureComponent (atomOwner ⟨5571,by decide⟩) 129 (⟨456833701,707788800,by decide,by decide⟩ : ℚ) (⟨216574973,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5571_0_0v (by simp) n5571_0_0t7
private theorem n5571_0_0j8 : SpanFeatureComponent (atomOwner ⟨5571,by decide⟩) 129 (⟨456833701,707788800,by decide,by decide⟩ : ℚ) (⟨216574973,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5571_0_0v (by simp) n5571_0_0t8
private theorem n5571_0_0j9 : SpanFeatureComponent (atomOwner ⟨5571,by decide⟩) 129 (⟨456833701,707788800,by decide,by decide⟩ : ℚ) (⟨216574973,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5571_0_0v (by simp) n5571_0_0t9
private theorem n5571_0_0j4 : SpanFeatureComponent (atomOwner ⟨5571,by decide⟩) 129 (⟨456833701,707788800,by decide,by decide⟩ : ℚ) (⟨216574973,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5571_valid endpointValue5572_valid endpointPass5571_4
private theorem n5571_0_0j10 : SpanFeatureComponent (atomOwner ⟨5571,by decide⟩) 129 (⟨456833701,707788800,by decide,by decide⟩ : ℚ) (⟨216574973,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5571_valid endpointValue5572_valid endpointPass5571_10
theorem atomReplay5571 : Numerics.SpanFeatureBounds (atomOwner ⟨5571,by decide⟩) (atomSpan ⟨5571,by decide⟩) (atomLeft ⟨5571,by decide⟩) (atomRight ⟨5571,by decide⟩) := by
  have hs : atomSpan ⟨5571,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5571,by decide⟩ = (⟨456833701,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5571,by decide⟩ = (⟨216574973,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5571_0_0j0
  · exact n5571_0_0j1
  · exact n5571_0_0j2
  · exact n5571_0_0j3
  · exact n5571_0_0j4
  · exact n5571_0_0j5
  · exact n5571_0_0j6
  · exact n5571_0_0j7
  · exact n5571_0_0j8
  · exact n5571_0_0j9
  · exact n5571_0_0j10
private theorem n5572_0_0j0 : SpanFeatureComponent (atomOwner ⟨5572,by decide⟩) 129 (⟨216574973,335544320,by decide,by decide⟩ : ℚ) (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5572_0_0v (by simp) n5572_0_0t0
private theorem n5572_0_0j1 : SpanFeatureComponent (atomOwner ⟨5572,by decide⟩) 129 (⟨216574973,335544320,by decide,by decide⟩ : ℚ) (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5572_0_0v (by simp) n5572_0_0t1
private theorem n5572_0_0j2 : SpanFeatureComponent (atomOwner ⟨5572,by decide⟩) 129 (⟨216574973,335544320,by decide,by decide⟩ : ℚ) (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5572_0_0v (by simp) n5572_0_0t2
private theorem n5572_0_0j3 : SpanFeatureComponent (atomOwner ⟨5572,by decide⟩) 129 (⟨216574973,335544320,by decide,by decide⟩ : ℚ) (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5572_0_0v (by simp) n5572_0_0t3
private theorem n5572_0_0j5 : SpanFeatureComponent (atomOwner ⟨5572,by decide⟩) 129 (⟨216574973,335544320,by decide,by decide⟩ : ℚ) (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5572_0_0v (by simp) n5572_0_0t5
private theorem n5572_0_0j6 : SpanFeatureComponent (atomOwner ⟨5572,by decide⟩) 129 (⟨216574973,335544320,by decide,by decide⟩ : ℚ) (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5572_0_0v (fun _ => activeSpan129) n5572_0_0t6
private theorem n5572_0_0j7 : SpanFeatureComponent (atomOwner ⟨5572,by decide⟩) 129 (⟨216574973,335544320,by decide,by decide⟩ : ℚ) (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5572_0_0v (by simp) n5572_0_0t7
private theorem n5572_0_0j8 : SpanFeatureComponent (atomOwner ⟨5572,by decide⟩) 129 (⟨216574973,335544320,by decide,by decide⟩ : ℚ) (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5572_0_0v (by simp) n5572_0_0t8
private theorem n5572_0_0j9 : SpanFeatureComponent (atomOwner ⟨5572,by decide⟩) 129 (⟨216574973,335544320,by decide,by decide⟩ : ℚ) (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5572_0_0v (by simp) n5572_0_0t9
private theorem n5572_0_0j4 : SpanFeatureComponent (atomOwner ⟨5572,by decide⟩) 129 (⟨216574973,335544320,by decide,by decide⟩ : ℚ) (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5572_valid endpointValue5573_valid endpointPass5572_4
private theorem n5572_0_0j10 : SpanFeatureComponent (atomOwner ⟨5572,by decide⟩) 129 (⟨216574973,335544320,by decide,by decide⟩ : ℚ) (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5572_valid endpointValue5573_valid endpointPass5572_10
theorem atomReplay5572 : Numerics.SpanFeatureBounds (atomOwner ⟨5572,by decide⟩) (atomSpan ⟨5572,by decide⟩) (atomLeft ⟨5572,by decide⟩) (atomRight ⟨5572,by decide⟩) := by
  have hs : atomSpan ⟨5572,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5572,by decide⟩ = (⟨216574973,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5572,by decide⟩ = (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5572_0_0j0
  · exact n5572_0_0j1
  · exact n5572_0_0j2
  · exact n5572_0_0j3
  · exact n5572_0_0j4
  · exact n5572_0_0j5
  · exact n5572_0_0j6
  · exact n5572_0_0j7
  · exact n5572_0_0j8
  · exact n5572_0_0j9
  · exact n5572_0_0j10
private theorem n5573_0_0j0 : SpanFeatureComponent (atomOwner ⟨5573,by decide⟩) 129 (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5573_0_0v (by simp) n5573_0_0t0
private theorem n5573_0_0j1 : SpanFeatureComponent (atomOwner ⟨5573,by decide⟩) 129 (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5573_0_0v (by simp) n5573_0_0t1
private theorem n5573_0_0j2 : SpanFeatureComponent (atomOwner ⟨5573,by decide⟩) 129 (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5573_0_0v (by simp) n5573_0_0t2
private theorem n5573_0_0j3 : SpanFeatureComponent (atomOwner ⟨5573,by decide⟩) 129 (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5573_0_0v (by simp) n5573_0_0t3
private theorem n5573_0_0j5 : SpanFeatureComponent (atomOwner ⟨5573,by decide⟩) 129 (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5573_0_0v (by simp) n5573_0_0t5
private theorem n5573_0_0j6 : SpanFeatureComponent (atomOwner ⟨5573,by decide⟩) 129 (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5573_0_0v (fun _ => activeSpan129) n5573_0_0t6
private theorem n5573_0_0j7 : SpanFeatureComponent (atomOwner ⟨5573,by decide⟩) 129 (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5573_0_0v (by simp) n5573_0_0t7
private theorem n5573_0_0j8 : SpanFeatureComponent (atomOwner ⟨5573,by decide⟩) 129 (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5573_0_0v (by simp) n5573_0_0t8
private theorem n5573_0_0j9 : SpanFeatureComponent (atomOwner ⟨5573,by decide⟩) 129 (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5573_0_0v (by simp) n5573_0_0t9
private theorem n5573_0_0j4 : SpanFeatureComponent (atomOwner ⟨5573,by decide⟩) 129 (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5573_valid endpointValue5574_valid endpointPass5573_4
private theorem n5573_0_0j10 : SpanFeatureComponent (atomOwner ⟨5573,by decide⟩) 129 (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5573_valid endpointValue5574_valid endpointPass5573_10
theorem atomReplay5573 : Numerics.SpanFeatureBounds (atomOwner ⟨5573,by decide⟩) (atomSpan ⟨5573,by decide⟩) (atomLeft ⟨5573,by decide⟩) (atomRight ⟨5573,by decide⟩) := by
  have hs : atomSpan ⟨5573,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5573,by decide⟩ = (⟨3654735913,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5573,by decide⟩ = (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5573_0_0j0
  · exact n5573_0_0j1
  · exact n5573_0_0j2
  · exact n5573_0_0j3
  · exact n5573_0_0j4
  · exact n5573_0_0j5
  · exact n5573_0_0j6
  · exact n5573_0_0j7
  · exact n5573_0_0j8
  · exact n5573_0_0j9
  · exact n5573_0_0j10
private theorem n5574_0_0j0 : SpanFeatureComponent (atomOwner ⟨5574,by decide⟩) 129 (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) (⟨264381,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5574_0_0v (by simp) n5574_0_0t0
private theorem n5574_0_0j1 : SpanFeatureComponent (atomOwner ⟨5574,by decide⟩) 129 (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) (⟨264381,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5574_0_0v (by simp) n5574_0_0t1
private theorem n5574_0_0j2 : SpanFeatureComponent (atomOwner ⟨5574,by decide⟩) 129 (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) (⟨264381,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5574_0_0v (by simp) n5574_0_0t2
private theorem n5574_0_0j3 : SpanFeatureComponent (atomOwner ⟨5574,by decide⟩) 129 (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) (⟨264381,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5574_0_0v (by simp) n5574_0_0t3
private theorem n5574_0_0j5 : SpanFeatureComponent (atomOwner ⟨5574,by decide⟩) 129 (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) (⟨264381,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5574_0_0v (by simp) n5574_0_0t5
private theorem n5574_0_0j6 : SpanFeatureComponent (atomOwner ⟨5574,by decide⟩) 129 (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) (⟨264381,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5574_0_0v (fun _ => activeSpan129) n5574_0_0t6
private theorem n5574_0_0j7 : SpanFeatureComponent (atomOwner ⟨5574,by decide⟩) 129 (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) (⟨264381,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5574_0_0v (by simp) n5574_0_0t7
private theorem n5574_0_0j8 : SpanFeatureComponent (atomOwner ⟨5574,by decide⟩) 129 (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) (⟨264381,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5574_0_0v (by simp) n5574_0_0t8
private theorem n5574_0_0j9 : SpanFeatureComponent (atomOwner ⟨5574,by decide⟩) 129 (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) (⟨264381,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5574_0_0v (by simp) n5574_0_0t9
private theorem n5574_0_0j4 : SpanFeatureComponent (atomOwner ⟨5574,by decide⟩) 129 (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) (⟨264381,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5574_valid endpointValue5575_valid endpointPass5574_4
private theorem n5574_0_0j10 : SpanFeatureComponent (atomOwner ⟨5574,by decide⟩) 129 (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) (⟨264381,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5574_valid endpointValue5575_valid endpointPass5574_10
theorem atomReplay5574 : Numerics.SpanFeatureBounds (atomOwner ⟨5574,by decide⟩) (atomSpan ⟨5574,by decide⟩) (atomLeft ⟨5574,by decide⟩) (atomRight ⟨5574,by decide⟩) := by
  have hs : atomSpan ⟨5574,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5574,by decide⟩ = (⟨5847630941,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5574,by decide⟩ = (⟨264381,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5574_0_0j0
  · exact n5574_0_0j1
  · exact n5574_0_0j2
  · exact n5574_0_0j3
  · exact n5574_0_0j4
  · exact n5574_0_0j5
  · exact n5574_0_0j6
  · exact n5574_0_0j7
  · exact n5574_0_0j8
  · exact n5574_0_0j9
  · exact n5574_0_0j10
private theorem n5575_0_0j0 : SpanFeatureComponent (atomOwner ⟨5575,by decide⟩) 129 (⟨264381,409600,by decide,by decide⟩ : ℚ) (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5575_0_0v (by simp) n5575_0_0t0
private theorem n5575_0_0j1 : SpanFeatureComponent (atomOwner ⟨5575,by decide⟩) 129 (⟨264381,409600,by decide,by decide⟩ : ℚ) (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5575_0_0v (by simp) n5575_0_0t1
private theorem n5575_0_0j2 : SpanFeatureComponent (atomOwner ⟨5575,by decide⟩) 129 (⟨264381,409600,by decide,by decide⟩ : ℚ) (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5575_0_0v (by simp) n5575_0_0t2
private theorem n5575_0_0j3 : SpanFeatureComponent (atomOwner ⟨5575,by decide⟩) 129 (⟨264381,409600,by decide,by decide⟩ : ℚ) (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5575_0_0v (by simp) n5575_0_0t3
private theorem n5575_0_0j5 : SpanFeatureComponent (atomOwner ⟨5575,by decide⟩) 129 (⟨264381,409600,by decide,by decide⟩ : ℚ) (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5575_0_0v (by simp) n5575_0_0t5
private theorem n5575_0_0j6 : SpanFeatureComponent (atomOwner ⟨5575,by decide⟩) 129 (⟨264381,409600,by decide,by decide⟩ : ℚ) (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5575_0_0v (fun _ => activeSpan129) n5575_0_0t6
private theorem n5575_0_0j7 : SpanFeatureComponent (atomOwner ⟨5575,by decide⟩) 129 (⟨264381,409600,by decide,by decide⟩ : ℚ) (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5575_0_0v (by simp) n5575_0_0t7
private theorem n5575_0_0j8 : SpanFeatureComponent (atomOwner ⟨5575,by decide⟩) 129 (⟨264381,409600,by decide,by decide⟩ : ℚ) (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5575_0_0v (by simp) n5575_0_0t8
private theorem n5575_0_0j9 : SpanFeatureComponent (atomOwner ⟨5575,by decide⟩) 129 (⟨264381,409600,by decide,by decide⟩ : ℚ) (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5575_0_0v (by simp) n5575_0_0t9
private theorem n5575_0_0j4 : SpanFeatureComponent (atomOwner ⟨5575,by decide⟩) 129 (⟨264381,409600,by decide,by decide⟩ : ℚ) (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5575_valid endpointValue5576_valid endpointPass5575_4
private theorem n5575_0_0j10 : SpanFeatureComponent (atomOwner ⟨5575,by decide⟩) 129 (⟨264381,409600,by decide,by decide⟩ : ℚ) (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5575_valid endpointValue5576_valid endpointPass5575_10
theorem atomReplay5575 : Numerics.SpanFeatureBounds (atomOwner ⟨5575,by decide⟩) (atomSpan ⟨5575,by decide⟩) (atomLeft ⟨5575,by decide⟩) (atomRight ⟨5575,by decide⟩) := by
  have hs : atomSpan ⟨5575,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5575,by decide⟩ = (⟨264381,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5575,by decide⟩ = (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5575_0_0j0
  · exact n5575_0_0j1
  · exact n5575_0_0j2
  · exact n5575_0_0j3
  · exact n5575_0_0j4
  · exact n5575_0_0j5
  · exact n5575_0_0j6
  · exact n5575_0_0j7
  · exact n5575_0_0j8
  · exact n5575_0_0j9
  · exact n5575_0_0j10
private theorem n5576_0_0j0 : SpanFeatureComponent (atomOwner ⟨5576,by decide⟩) 129 (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5576_0_0v (by simp) n5576_0_0t0
private theorem n5576_0_0j1 : SpanFeatureComponent (atomOwner ⟨5576,by decide⟩) 129 (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5576_0_0v (by simp) n5576_0_0t1
private theorem n5576_0_0j2 : SpanFeatureComponent (atomOwner ⟨5576,by decide⟩) 129 (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5576_0_0v (by simp) n5576_0_0t2
private theorem n5576_0_0j3 : SpanFeatureComponent (atomOwner ⟨5576,by decide⟩) 129 (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5576_0_0v (by simp) n5576_0_0t3
private theorem n5576_0_0j5 : SpanFeatureComponent (atomOwner ⟨5576,by decide⟩) 129 (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5576_0_0v (by simp) n5576_0_0t5
private theorem n5576_0_0j6 : SpanFeatureComponent (atomOwner ⟨5576,by decide⟩) 129 (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5576_0_0v (fun _ => activeSpan129) n5576_0_0t6
private theorem n5576_0_0j7 : SpanFeatureComponent (atomOwner ⟨5576,by decide⟩) 129 (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5576_0_0v (by simp) n5576_0_0t7
private theorem n5576_0_0j8 : SpanFeatureComponent (atomOwner ⟨5576,by decide⟩) 129 (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5576_0_0v (by simp) n5576_0_0t8
private theorem n5576_0_0j9 : SpanFeatureComponent (atomOwner ⟨5576,by decide⟩) 129 (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5576_0_0v (by simp) n5576_0_0t9
private theorem n5576_0_0j4 : SpanFeatureComponent (atomOwner ⟨5576,by decide⟩) 129 (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5576_valid endpointValue5577_valid endpointPass5576_4
private theorem n5576_0_0j10 : SpanFeatureComponent (atomOwner ⟨5576,by decide⟩) 129 (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5576_valid endpointValue5577_valid endpointPass5576_10
theorem atomReplay5576 : Numerics.SpanFeatureBounds (atomOwner ⟨5576,by decide⟩) (atomSpan ⟨5576,by decide⟩) (atomLeft ⟨5576,by decide⟩) (atomRight ⟨5576,by decide⟩) := by
  have hs : atomSpan ⟨5576,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5576,by decide⟩ = (⟨29238693839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5576,by decide⟩ = (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5576_0_0j0
  · exact n5576_0_0j1
  · exact n5576_0_0j2
  · exact n5576_0_0j3
  · exact n5576_0_0j4
  · exact n5576_0_0j5
  · exact n5576_0_0j6
  · exact n5576_0_0j7
  · exact n5576_0_0j8
  · exact n5576_0_0j9
  · exact n5576_0_0j10
private theorem n5577_0_0j0 : SpanFeatureComponent (atomOwner ⟨5577,by decide⟩) 129 (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5577_0_0v (by simp) n5577_0_0t0
private theorem n5577_0_0j1 : SpanFeatureComponent (atomOwner ⟨5577,by decide⟩) 129 (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5577_0_0v (by simp) n5577_0_0t1
private theorem n5577_0_0j2 : SpanFeatureComponent (atomOwner ⟨5577,by decide⟩) 129 (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5577_0_0v (by simp) n5577_0_0t2
private theorem n5577_0_0j3 : SpanFeatureComponent (atomOwner ⟨5577,by decide⟩) 129 (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5577_0_0v (by simp) n5577_0_0t3
private theorem n5577_0_0j5 : SpanFeatureComponent (atomOwner ⟨5577,by decide⟩) 129 (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5577_0_0v (by simp) n5577_0_0t5
private theorem n5577_0_0j6 : SpanFeatureComponent (atomOwner ⟨5577,by decide⟩) 129 (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5577_0_0v (fun _ => activeSpan129) n5577_0_0t6
private theorem n5577_0_0j7 : SpanFeatureComponent (atomOwner ⟨5577,by decide⟩) 129 (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5577_0_0v (by simp) n5577_0_0t7
private theorem n5577_0_0j8 : SpanFeatureComponent (atomOwner ⟨5577,by decide⟩) 129 (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5577_0_0v (by simp) n5577_0_0t8
private theorem n5577_0_0j9 : SpanFeatureComponent (atomOwner ⟨5577,by decide⟩) 129 (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5577_0_0v (by simp) n5577_0_0t9
private theorem n5577_0_0j4 : SpanFeatureComponent (atomOwner ⟨5577,by decide⟩) 129 (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5577_valid endpointValue5578_valid endpointPass5577_4
private theorem n5577_0_0j10 : SpanFeatureComponent (atomOwner ⟨5577,by decide⟩) 129 (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5577_valid endpointValue5578_valid endpointPass5577_10
theorem atomReplay5577 : Numerics.SpanFeatureBounds (atomOwner ⟨5577,by decide⟩) (atomSpan ⟨5577,by decide⟩) (atomLeft ⟨5577,by decide⟩) (atomRight ⟨5577,by decide⟩) := by
  have hs : atomSpan ⟨5577,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5577,by decide⟩ = (⟨730974139,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5577,by decide⟩ = (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5577_0_0j0
  · exact n5577_0_0j1
  · exact n5577_0_0j2
  · exact n5577_0_0j3
  · exact n5577_0_0j4
  · exact n5577_0_0j5
  · exact n5577_0_0j6
  · exact n5577_0_0j7
  · exact n5577_0_0j8
  · exact n5577_0_0j9
  · exact n5577_0_0j10
private theorem n5578_0_0j0 : SpanFeatureComponent (atomOwner ⟨5578,by decide⟩) 129 (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) (⟨91373479,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5578_0_0v (by simp) n5578_0_0t0
private theorem n5578_0_0j1 : SpanFeatureComponent (atomOwner ⟨5578,by decide⟩) 129 (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) (⟨91373479,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5578_0_0v (by simp) n5578_0_0t1
private theorem n5578_0_0j2 : SpanFeatureComponent (atomOwner ⟨5578,by decide⟩) 129 (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) (⟨91373479,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5578_0_0v (by simp) n5578_0_0t2
private theorem n5578_0_0j3 : SpanFeatureComponent (atomOwner ⟨5578,by decide⟩) 129 (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) (⟨91373479,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5578_0_0v (by simp) n5578_0_0t3
private theorem n5578_0_0j5 : SpanFeatureComponent (atomOwner ⟨5578,by decide⟩) 129 (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) (⟨91373479,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5578_0_0v (by simp) n5578_0_0t5
private theorem n5578_0_0j6 : SpanFeatureComponent (atomOwner ⟨5578,by decide⟩) 129 (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) (⟨91373479,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5578_0_0v (fun _ => activeSpan129) n5578_0_0t6
private theorem n5578_0_0j7 : SpanFeatureComponent (atomOwner ⟨5578,by decide⟩) 129 (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) (⟨91373479,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5578_0_0v (by simp) n5578_0_0t7
private theorem n5578_0_0j8 : SpanFeatureComponent (atomOwner ⟨5578,by decide⟩) 129 (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) (⟨91373479,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5578_0_0v (by simp) n5578_0_0t8
private theorem n5578_0_0j9 : SpanFeatureComponent (atomOwner ⟨5578,by decide⟩) 129 (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) (⟨91373479,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5578_0_0v (by simp) n5578_0_0t9
private theorem n5578_0_0j4 : SpanFeatureComponent (atomOwner ⟨5578,by decide⟩) 129 (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) (⟨91373479,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5578_valid endpointValue5579_valid endpointPass5578_4
private theorem n5578_0_0j10 : SpanFeatureComponent (atomOwner ⟨5578,by decide⟩) 129 (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) (⟨91373479,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5578_valid endpointValue5579_valid endpointPass5578_10
theorem atomReplay5578 : Numerics.SpanFeatureBounds (atomOwner ⟨5578,by decide⟩) (atomSpan ⟨5578,by decide⟩) (atomLeft ⟨5578,by decide⟩) (atomRight ⟨5578,by decide⟩) := by
  have hs : atomSpan ⟨5578,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5578,by decide⟩ = (⟨1082934767,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5578,by decide⟩ = (⟨91373479,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5578_0_0j0
  · exact n5578_0_0j1
  · exact n5578_0_0j2
  · exact n5578_0_0j3
  · exact n5578_0_0j4
  · exact n5578_0_0j5
  · exact n5578_0_0j6
  · exact n5578_0_0j7
  · exact n5578_0_0j8
  · exact n5578_0_0j9
  · exact n5578_0_0j10
private theorem n5579_0_0j0 : SpanFeatureComponent (atomOwner ⟨5579,by decide⟩) 129 (⟨91373479,141557760,by decide,by decide⟩ : ℚ) (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5579_0_0v (by simp) n5579_0_0t0
private theorem n5579_0_0j1 : SpanFeatureComponent (atomOwner ⟨5579,by decide⟩) 129 (⟨91373479,141557760,by decide,by decide⟩ : ℚ) (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5579_0_0v (by simp) n5579_0_0t1
private theorem n5579_0_0j2 : SpanFeatureComponent (atomOwner ⟨5579,by decide⟩) 129 (⟨91373479,141557760,by decide,by decide⟩ : ℚ) (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5579_0_0v (by simp) n5579_0_0t2
private theorem n5579_0_0j3 : SpanFeatureComponent (atomOwner ⟨5579,by decide⟩) 129 (⟨91373479,141557760,by decide,by decide⟩ : ℚ) (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5579_0_0v (by simp) n5579_0_0t3
private theorem n5579_0_0j5 : SpanFeatureComponent (atomOwner ⟨5579,by decide⟩) 129 (⟨91373479,141557760,by decide,by decide⟩ : ℚ) (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5579_0_0v (by simp) n5579_0_0t5
private theorem n5579_0_0j6 : SpanFeatureComponent (atomOwner ⟨5579,by decide⟩) 129 (⟨91373479,141557760,by decide,by decide⟩ : ℚ) (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5579_0_0v (fun _ => activeSpan129) n5579_0_0t6
private theorem n5579_0_0j7 : SpanFeatureComponent (atomOwner ⟨5579,by decide⟩) 129 (⟨91373479,141557760,by decide,by decide⟩ : ℚ) (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5579_0_0v (by simp) n5579_0_0t7
private theorem n5579_0_0j8 : SpanFeatureComponent (atomOwner ⟨5579,by decide⟩) 129 (⟨91373479,141557760,by decide,by decide⟩ : ℚ) (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5579_0_0v (by simp) n5579_0_0t8
private theorem n5579_0_0j9 : SpanFeatureComponent (atomOwner ⟨5579,by decide⟩) 129 (⟨91373479,141557760,by decide,by decide⟩ : ℚ) (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5579_0_0v (by simp) n5579_0_0t9
private theorem n5579_0_0j4 : SpanFeatureComponent (atomOwner ⟨5579,by decide⟩) 129 (⟨91373479,141557760,by decide,by decide⟩ : ℚ) (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5579_valid endpointValue5580_valid endpointPass5579_4
private theorem n5579_0_0j10 : SpanFeatureComponent (atomOwner ⟨5579,by decide⟩) 129 (⟨91373479,141557760,by decide,by decide⟩ : ℚ) (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5579_valid endpointValue5580_valid endpointPass5579_10
theorem atomReplay5579 : Numerics.SpanFeatureBounds (atomOwner ⟨5579,by decide⟩) (atomSpan ⟨5579,by decide⟩) (atomLeft ⟨5579,by decide⟩) (atomRight ⟨5579,by decide⟩) := by
  have hs : atomSpan ⟨5579,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5579,by decide⟩ = (⟨91373479,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5579,by decide⟩ = (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5579_0_0j0
  · exact n5579_0_0j1
  · exact n5579_0_0j2
  · exact n5579_0_0j3
  · exact n5579_0_0j4
  · exact n5579_0_0j5
  · exact n5579_0_0j6
  · exact n5579_0_0j7
  · exact n5579_0_0j8
  · exact n5579_0_0j9
  · exact n5579_0_0j10
private theorem n5580_0_0j0 : SpanFeatureComponent (atomOwner ⟨5580,by decide⟩) 129 (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) (⟨135370679,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5580_0_0v (by simp) n5580_0_0t0
private theorem n5580_0_0j1 : SpanFeatureComponent (atomOwner ⟨5580,by decide⟩) 129 (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) (⟨135370679,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5580_0_0v (by simp) n5580_0_0t1
private theorem n5580_0_0j2 : SpanFeatureComponent (atomOwner ⟨5580,by decide⟩) 129 (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) (⟨135370679,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5580_0_0v (by simp) n5580_0_0t2
private theorem n5580_0_0j3 : SpanFeatureComponent (atomOwner ⟨5580,by decide⟩) 129 (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) (⟨135370679,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5580_0_0v (by simp) n5580_0_0t3
private theorem n5580_0_0j5 : SpanFeatureComponent (atomOwner ⟨5580,by decide⟩) 129 (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) (⟨135370679,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5580_0_0v (by simp) n5580_0_0t5
private theorem n5580_0_0j6 : SpanFeatureComponent (atomOwner ⟨5580,by decide⟩) 129 (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) (⟨135370679,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5580_0_0v (fun _ => activeSpan129) n5580_0_0t6
private theorem n5580_0_0j7 : SpanFeatureComponent (atomOwner ⟨5580,by decide⟩) 129 (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) (⟨135370679,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5580_0_0v (by simp) n5580_0_0t7
private theorem n5580_0_0j8 : SpanFeatureComponent (atomOwner ⟨5580,by decide⟩) 129 (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) (⟨135370679,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5580_0_0v (by simp) n5580_0_0t8
private theorem n5580_0_0j9 : SpanFeatureComponent (atomOwner ⟨5580,by decide⟩) 129 (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) (⟨135370679,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5580_0_0v (by simp) n5580_0_0t9
private theorem n5580_0_0j4 : SpanFeatureComponent (atomOwner ⟨5580,by decide⟩) 129 (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) (⟨135370679,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5580_valid endpointValue5581_valid endpointPass5580_4
private theorem n5580_0_0j10 : SpanFeatureComponent (atomOwner ⟨5580,by decide⟩) 129 (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) (⟨135370679,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5580_valid endpointValue5581_valid endpointPass5580_10
theorem atomReplay5580 : Numerics.SpanFeatureBounds (atomOwner ⟨5580,by decide⟩) (atomSpan ⟨5580,by decide⟩) (atomLeft ⟨5580,by decide⟩) (atomRight ⟨5580,by decide⟩) := by
  have hs : atomSpan ⟨5580,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5580,by decide⟩ = (⟨29239789267,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5580,by decide⟩ = (⟨135370679,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5580_0_0j0
  · exact n5580_0_0j1
  · exact n5580_0_0j2
  · exact n5580_0_0j3
  · exact n5580_0_0j4
  · exact n5580_0_0j5
  · exact n5580_0_0j6
  · exact n5580_0_0j7
  · exact n5580_0_0j8
  · exact n5580_0_0j9
  · exact n5580_0_0j10
private theorem n5581_0_0j0 : SpanFeatureComponent (atomOwner ⟨5581,by decide⟩) 129 (⟨135370679,209715200,by decide,by decide⟩ : ℚ) (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5581_0_0v (by simp) n5581_0_0t0
private theorem n5581_0_0j1 : SpanFeatureComponent (atomOwner ⟨5581,by decide⟩) 129 (⟨135370679,209715200,by decide,by decide⟩ : ℚ) (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5581_0_0v (by simp) n5581_0_0t1
private theorem n5581_0_0j2 : SpanFeatureComponent (atomOwner ⟨5581,by decide⟩) 129 (⟨135370679,209715200,by decide,by decide⟩ : ℚ) (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5581_0_0v (by simp) n5581_0_0t2
private theorem n5581_0_0j3 : SpanFeatureComponent (atomOwner ⟨5581,by decide⟩) 129 (⟨135370679,209715200,by decide,by decide⟩ : ℚ) (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5581_0_0v (by simp) n5581_0_0t3
private theorem n5581_0_0j5 : SpanFeatureComponent (atomOwner ⟨5581,by decide⟩) 129 (⟨135370679,209715200,by decide,by decide⟩ : ℚ) (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5581_0_0v (by simp) n5581_0_0t5
private theorem n5581_0_0j6 : SpanFeatureComponent (atomOwner ⟨5581,by decide⟩) 129 (⟨135370679,209715200,by decide,by decide⟩ : ℚ) (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5581_0_0v (fun _ => activeSpan129) n5581_0_0t6
private theorem n5581_0_0j7 : SpanFeatureComponent (atomOwner ⟨5581,by decide⟩) 129 (⟨135370679,209715200,by decide,by decide⟩ : ℚ) (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5581_0_0v (by simp) n5581_0_0t7
private theorem n5581_0_0j8 : SpanFeatureComponent (atomOwner ⟨5581,by decide⟩) 129 (⟨135370679,209715200,by decide,by decide⟩ : ℚ) (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5581_0_0v (by simp) n5581_0_0t8
private theorem n5581_0_0j9 : SpanFeatureComponent (atomOwner ⟨5581,by decide⟩) 129 (⟨135370679,209715200,by decide,by decide⟩ : ℚ) (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5581_0_0v (by simp) n5581_0_0t9
private theorem n5581_0_0j4 : SpanFeatureComponent (atomOwner ⟨5581,by decide⟩) 129 (⟨135370679,209715200,by decide,by decide⟩ : ℚ) (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5581_valid endpointValue5582_valid endpointPass5581_4
private theorem n5581_0_0j10 : SpanFeatureComponent (atomOwner ⟨5581,by decide⟩) 129 (⟨135370679,209715200,by decide,by decide⟩ : ℚ) (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5581_valid endpointValue5582_valid endpointPass5581_10
theorem atomReplay5581 : Numerics.SpanFeatureBounds (atomOwner ⟨5581,by decide⟩) (atomSpan ⟨5581,by decide⟩) (atomLeft ⟨5581,by decide⟩) (atomRight ⟨5581,by decide⟩) := by
  have hs : atomSpan ⟨5581,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5581,by decide⟩ = (⟨135370679,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5581,by decide⟩ = (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5581_0_0j0
  · exact n5581_0_0j1
  · exact n5581_0_0j2
  · exact n5581_0_0j3
  · exact n5581_0_0j4
  · exact n5581_0_0j5
  · exact n5581_0_0j6
  · exact n5581_0_0j7
  · exact n5581_0_0j8
  · exact n5581_0_0j9
  · exact n5581_0_0j10
private theorem n5582_0_0j0 : SpanFeatureComponent (atomOwner ⟨5582,by decide⟩) 129 (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) (⟨57110597,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5582_0_0v (by simp) n5582_0_0t0
private theorem n5582_0_0j1 : SpanFeatureComponent (atomOwner ⟨5582,by decide⟩) 129 (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) (⟨57110597,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5582_0_0v (by simp) n5582_0_0t1
private theorem n5582_0_0j2 : SpanFeatureComponent (atomOwner ⟨5582,by decide⟩) 129 (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) (⟨57110597,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5582_0_0v (by simp) n5582_0_0t2
private theorem n5582_0_0j3 : SpanFeatureComponent (atomOwner ⟨5582,by decide⟩) 129 (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) (⟨57110597,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5582_0_0v (by simp) n5582_0_0t3
private theorem n5582_0_0j5 : SpanFeatureComponent (atomOwner ⟨5582,by decide⟩) 129 (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) (⟨57110597,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5582_0_0v (by simp) n5582_0_0t5
private theorem n5582_0_0j6 : SpanFeatureComponent (atomOwner ⟨5582,by decide⟩) 129 (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) (⟨57110597,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5582_0_0v (fun _ => activeSpan129) n5582_0_0t6
private theorem n5582_0_0j7 : SpanFeatureComponent (atomOwner ⟨5582,by decide⟩) 129 (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) (⟨57110597,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5582_0_0v (by simp) n5582_0_0t7
private theorem n5582_0_0j8 : SpanFeatureComponent (atomOwner ⟨5582,by decide⟩) 129 (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) (⟨57110597,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5582_0_0v (by simp) n5582_0_0t8
private theorem n5582_0_0j9 : SpanFeatureComponent (atomOwner ⟨5582,by decide⟩) 129 (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) (⟨57110597,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5582_0_0v (by simp) n5582_0_0t9
private theorem n5582_0_0j4 : SpanFeatureComponent (atomOwner ⟨5582,by decide⟩) 129 (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) (⟨57110597,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5582_valid endpointValue5583_valid endpointPass5582_4
private theorem n5582_0_0j10 : SpanFeatureComponent (atomOwner ⟨5582,by decide⟩) 129 (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) (⟨57110597,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5582_valid endpointValue5583_valid endpointPass5582_10
theorem atomReplay5582 : Numerics.SpanFeatureBounds (atomOwner ⟨5582,by decide⟩) (atomSpan ⟨5582,by decide⟩) (atomLeft ⟨5582,by decide⟩) (atomRight ⟨5582,by decide⟩) := by
  have hs : atomSpan ⟨5582,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5582,by decide⟩ = (⟨5848069093,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5582,by decide⟩ = (⟨57110597,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5582_0_0j0
  · exact n5582_0_0j1
  · exact n5582_0_0j2
  · exact n5582_0_0j3
  · exact n5582_0_0j4
  · exact n5582_0_0j5
  · exact n5582_0_0j6
  · exact n5582_0_0j7
  · exact n5582_0_0j8
  · exact n5582_0_0j9
  · exact n5582_0_0j10
private theorem n5583_0_0j0 : SpanFeatureComponent (atomOwner ⟨5583,by decide⟩) 129 (⟨57110597,88473600,by decide,by decide⟩ : ℚ) (⟨216599313,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5583_0_0v (by simp) n5583_0_0t0
private theorem n5583_0_0j1 : SpanFeatureComponent (atomOwner ⟨5583,by decide⟩) 129 (⟨57110597,88473600,by decide,by decide⟩ : ℚ) (⟨216599313,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5583_0_0v (by simp) n5583_0_0t1
private theorem n5583_0_0j2 : SpanFeatureComponent (atomOwner ⟨5583,by decide⟩) 129 (⟨57110597,88473600,by decide,by decide⟩ : ℚ) (⟨216599313,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5583_0_0v (by simp) n5583_0_0t2
private theorem n5583_0_0j3 : SpanFeatureComponent (atomOwner ⟨5583,by decide⟩) 129 (⟨57110597,88473600,by decide,by decide⟩ : ℚ) (⟨216599313,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5583_0_0v (by simp) n5583_0_0t3
private theorem n5583_0_0j5 : SpanFeatureComponent (atomOwner ⟨5583,by decide⟩) 129 (⟨57110597,88473600,by decide,by decide⟩ : ℚ) (⟨216599313,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5583_0_0v (by simp) n5583_0_0t5
private theorem n5583_0_0j6 : SpanFeatureComponent (atomOwner ⟨5583,by decide⟩) 129 (⟨57110597,88473600,by decide,by decide⟩ : ℚ) (⟨216599313,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5583_0_0v (fun _ => activeSpan129) n5583_0_0t6
private theorem n5583_0_0j7 : SpanFeatureComponent (atomOwner ⟨5583,by decide⟩) 129 (⟨57110597,88473600,by decide,by decide⟩ : ℚ) (⟨216599313,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5583_0_0v (by simp) n5583_0_0t7
private theorem n5583_0_0j8 : SpanFeatureComponent (atomOwner ⟨5583,by decide⟩) 129 (⟨57110597,88473600,by decide,by decide⟩ : ℚ) (⟨216599313,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5583_0_0v (by simp) n5583_0_0t8
private theorem n5583_0_0j9 : SpanFeatureComponent (atomOwner ⟨5583,by decide⟩) 129 (⟨57110597,88473600,by decide,by decide⟩ : ℚ) (⟨216599313,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5583_0_0v (by simp) n5583_0_0t9
private theorem n5583_0_0j4 : SpanFeatureComponent (atomOwner ⟨5583,by decide⟩) 129 (⟨57110597,88473600,by decide,by decide⟩ : ℚ) (⟨216599313,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5583_valid endpointValue5584_valid endpointPass5583_4
private theorem n5583_0_0j10 : SpanFeatureComponent (atomOwner ⟨5583,by decide⟩) 129 (⟨57110597,88473600,by decide,by decide⟩ : ℚ) (⟨216599313,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5583_valid endpointValue5584_valid endpointPass5583_10
theorem atomReplay5583 : Numerics.SpanFeatureBounds (atomOwner ⟨5583,by decide⟩) (atomSpan ⟨5583,by decide⟩) (atomLeft ⟨5583,by decide⟩) (atomRight ⟨5583,by decide⟩) := by
  have hs : atomSpan ⟨5583,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5583,by decide⟩ = (⟨57110597,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5583,by decide⟩ = (⟨216599313,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5583_0_0j0
  · exact n5583_0_0j1
  · exact n5583_0_0j2
  · exact n5583_0_0j3
  · exact n5583_0_0j4
  · exact n5583_0_0j5
  · exact n5583_0_0j6
  · exact n5583_0_0j7
  · exact n5583_0_0j8
  · exact n5583_0_0j9
  · exact n5583_0_0j10
private theorem n5584_0_0j0 : SpanFeatureComponent (atomOwner ⟨5584,by decide⟩) 129 (⟨216599313,335544320,by decide,by decide⟩ : ℚ) (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5584_0_0v (by simp) n5584_0_0t0
private theorem n5584_0_0j1 : SpanFeatureComponent (atomOwner ⟨5584,by decide⟩) 129 (⟨216599313,335544320,by decide,by decide⟩ : ℚ) (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5584_0_0v (by simp) n5584_0_0t1
private theorem n5584_0_0j2 : SpanFeatureComponent (atomOwner ⟨5584,by decide⟩) 129 (⟨216599313,335544320,by decide,by decide⟩ : ℚ) (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5584_0_0v (by simp) n5584_0_0t2
private theorem n5584_0_0j3 : SpanFeatureComponent (atomOwner ⟨5584,by decide⟩) 129 (⟨216599313,335544320,by decide,by decide⟩ : ℚ) (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5584_0_0v (by simp) n5584_0_0t3
private theorem n5584_0_0j5 : SpanFeatureComponent (atomOwner ⟨5584,by decide⟩) 129 (⟨216599313,335544320,by decide,by decide⟩ : ℚ) (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5584_0_0v (by simp) n5584_0_0t5
private theorem n5584_0_0j6 : SpanFeatureComponent (atomOwner ⟨5584,by decide⟩) 129 (⟨216599313,335544320,by decide,by decide⟩ : ℚ) (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5584_0_0v (fun _ => activeSpan129) n5584_0_0t6
private theorem n5584_0_0j7 : SpanFeatureComponent (atomOwner ⟨5584,by decide⟩) 129 (⟨216599313,335544320,by decide,by decide⟩ : ℚ) (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5584_0_0v (by simp) n5584_0_0t7
private theorem n5584_0_0j8 : SpanFeatureComponent (atomOwner ⟨5584,by decide⟩) 129 (⟨216599313,335544320,by decide,by decide⟩ : ℚ) (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5584_0_0v (by simp) n5584_0_0t8
private theorem n5584_0_0j9 : SpanFeatureComponent (atomOwner ⟨5584,by decide⟩) 129 (⟨216599313,335544320,by decide,by decide⟩ : ℚ) (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5584_0_0v (by simp) n5584_0_0t9
private theorem n5584_0_0j4 : SpanFeatureComponent (atomOwner ⟨5584,by decide⟩) 129 (⟨216599313,335544320,by decide,by decide⟩ : ℚ) (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5584_valid endpointValue5585_valid endpointPass5584_4
private theorem n5584_0_0j10 : SpanFeatureComponent (atomOwner ⟨5584,by decide⟩) 129 (⟨216599313,335544320,by decide,by decide⟩ : ℚ) (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5584_valid endpointValue5585_valid endpointPass5584_10
theorem atomReplay5584 : Numerics.SpanFeatureBounds (atomOwner ⟨5584,by decide⟩) (atomSpan ⟨5584,by decide⟩) (atomLeft ⟨5584,by decide⟩) (atomRight ⟨5584,by decide⟩) := by
  have hs : atomSpan ⟨5584,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5584,by decide⟩ = (⟨216599313,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5584,by decide⟩ = (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5584_0_0j0
  · exact n5584_0_0j1
  · exact n5584_0_0j2
  · exact n5584_0_0j3
  · exact n5584_0_0j4
  · exact n5584_0_0j5
  · exact n5584_0_0j6
  · exact n5584_0_0j7
  · exact n5584_0_0j8
  · exact n5584_0_0j9
  · exact n5584_0_0j10
private theorem n5585_0_0j0 : SpanFeatureComponent (atomOwner ⟨5585,by decide⟩) 129 (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5585_0_0v (by simp) n5585_0_0t0
private theorem n5585_0_0j1 : SpanFeatureComponent (atomOwner ⟨5585,by decide⟩) 129 (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5585_0_0v (by simp) n5585_0_0t1
private theorem n5585_0_0j2 : SpanFeatureComponent (atomOwner ⟨5585,by decide⟩) 129 (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5585_0_0v (by simp) n5585_0_0t2
private theorem n5585_0_0j3 : SpanFeatureComponent (atomOwner ⟨5585,by decide⟩) 129 (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5585_0_0v (by simp) n5585_0_0t3
private theorem n5585_0_0j5 : SpanFeatureComponent (atomOwner ⟨5585,by decide⟩) 129 (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5585_0_0v (by simp) n5585_0_0t5
private theorem n5585_0_0j6 : SpanFeatureComponent (atomOwner ⟨5585,by decide⟩) 129 (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5585_0_0v (fun _ => activeSpan129) n5585_0_0t6
private theorem n5585_0_0j7 : SpanFeatureComponent (atomOwner ⟨5585,by decide⟩) 129 (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5585_0_0v (by simp) n5585_0_0t7
private theorem n5585_0_0j8 : SpanFeatureComponent (atomOwner ⟨5585,by decide⟩) 129 (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5585_0_0v (by simp) n5585_0_0t8
private theorem n5585_0_0j9 : SpanFeatureComponent (atomOwner ⟨5585,by decide⟩) 129 (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5585_0_0v (by simp) n5585_0_0t9
private theorem n5585_0_0j4 : SpanFeatureComponent (atomOwner ⟨5585,by decide⟩) 129 (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5585_valid endpointValue5586_valid endpointPass5585_4
private theorem n5585_0_0j10 : SpanFeatureComponent (atomOwner ⟨5585,by decide⟩) 129 (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5585_valid endpointValue5586_valid endpointPass5585_10
theorem atomReplay5585 : Numerics.SpanFeatureBounds (atomOwner ⟨5585,by decide⟩) (atomSpan ⟨5585,by decide⟩) (atomLeft ⟨5585,by decide⟩) (atomRight ⟨5585,by decide⟩) := by
  have hs : atomSpan ⟨5585,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5585,by decide⟩ = (⟨3655148779,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5585,by decide⟩ = (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5585_0_0j0
  · exact n5585_0_0j1
  · exact n5585_0_0j2
  · exact n5585_0_0j3
  · exact n5585_0_0j4
  · exact n5585_0_0j5
  · exact n5585_0_0j6
  · exact n5585_0_0j7
  · exact n5585_0_0j8
  · exact n5585_0_0j9
  · exact n5585_0_0j10
private theorem n5586_0_0j0 : SpanFeatureComponent (atomOwner ⟨5586,by decide⟩) 129 (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) (⟨3384463,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5586_0_0v (by simp) n5586_0_0t0
private theorem n5586_0_0j1 : SpanFeatureComponent (atomOwner ⟨5586,by decide⟩) 129 (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) (⟨3384463,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5586_0_0v (by simp) n5586_0_0t1
private theorem n5586_0_0j2 : SpanFeatureComponent (atomOwner ⟨5586,by decide⟩) 129 (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) (⟨3384463,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5586_0_0v (by simp) n5586_0_0t2
private theorem n5586_0_0j3 : SpanFeatureComponent (atomOwner ⟨5586,by decide⟩) 129 (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) (⟨3384463,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5586_0_0v (by simp) n5586_0_0t3
private theorem n5586_0_0j5 : SpanFeatureComponent (atomOwner ⟨5586,by decide⟩) 129 (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) (⟨3384463,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5586_0_0v (by simp) n5586_0_0t5
private theorem n5586_0_0j6 : SpanFeatureComponent (atomOwner ⟨5586,by decide⟩) 129 (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) (⟨3384463,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5586_0_0v (fun _ => activeSpan129) n5586_0_0t6
private theorem n5586_0_0j7 : SpanFeatureComponent (atomOwner ⟨5586,by decide⟩) 129 (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) (⟨3384463,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5586_0_0v (by simp) n5586_0_0t7
private theorem n5586_0_0j8 : SpanFeatureComponent (atomOwner ⟨5586,by decide⟩) 129 (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) (⟨3384463,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5586_0_0v (by simp) n5586_0_0t8
private theorem n5586_0_0j9 : SpanFeatureComponent (atomOwner ⟨5586,by decide⟩) 129 (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) (⟨3384463,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5586_0_0v (by simp) n5586_0_0t9
private theorem n5586_0_0j4 : SpanFeatureComponent (atomOwner ⟨5586,by decide⟩) 129 (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) (⟨3384463,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5586_valid endpointValue5587_valid endpointPass5586_4
private theorem n5586_0_0j10 : SpanFeatureComponent (atomOwner ⟨5586,by decide⟩) 129 (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) (⟨3384463,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5586_valid endpointValue5587_valid endpointPass5586_10
theorem atomReplay5586 : Numerics.SpanFeatureBounds (atomOwner ⟨5586,by decide⟩) (atomSpan ⟨5586,by decide⟩) (atomLeft ⟨5586,by decide⟩) (atomRight ⟨5586,by decide⟩) := by
  have hs : atomSpan ⟨5586,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5586,by decide⟩ = (⟨29241474589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5586,by decide⟩ = (⟨3384463,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5586_0_0j0
  · exact n5586_0_0j1
  · exact n5586_0_0j2
  · exact n5586_0_0j3
  · exact n5586_0_0j4
  · exact n5586_0_0j5
  · exact n5586_0_0j6
  · exact n5586_0_0j7
  · exact n5586_0_0j8
  · exact n5586_0_0j9
  · exact n5586_0_0j10
private theorem n5587_0_0j0 : SpanFeatureComponent (atomOwner ⟨5587,by decide⟩) 129 (⟨3384463,5242880,by decide,by decide⟩ : ℚ) (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5587_0_0v (by simp) n5587_0_0t0
private theorem n5587_0_0j1 : SpanFeatureComponent (atomOwner ⟨5587,by decide⟩) 129 (⟨3384463,5242880,by decide,by decide⟩ : ℚ) (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5587_0_0v (by simp) n5587_0_0t1
private theorem n5587_0_0j2 : SpanFeatureComponent (atomOwner ⟨5587,by decide⟩) 129 (⟨3384463,5242880,by decide,by decide⟩ : ℚ) (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5587_0_0v (by simp) n5587_0_0t2
private theorem n5587_0_0j3 : SpanFeatureComponent (atomOwner ⟨5587,by decide⟩) 129 (⟨3384463,5242880,by decide,by decide⟩ : ℚ) (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5587_0_0v (by simp) n5587_0_0t3
private theorem n5587_0_0j5 : SpanFeatureComponent (atomOwner ⟨5587,by decide⟩) 129 (⟨3384463,5242880,by decide,by decide⟩ : ℚ) (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5587_0_0v (by simp) n5587_0_0t5
private theorem n5587_0_0j6 : SpanFeatureComponent (atomOwner ⟨5587,by decide⟩) 129 (⟨3384463,5242880,by decide,by decide⟩ : ℚ) (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5587_0_0v (fun _ => activeSpan129) n5587_0_0t6
private theorem n5587_0_0j7 : SpanFeatureComponent (atomOwner ⟨5587,by decide⟩) 129 (⟨3384463,5242880,by decide,by decide⟩ : ℚ) (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5587_0_0v (by simp) n5587_0_0t7
private theorem n5587_0_0j8 : SpanFeatureComponent (atomOwner ⟨5587,by decide⟩) 129 (⟨3384463,5242880,by decide,by decide⟩ : ℚ) (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5587_0_0v (by simp) n5587_0_0t8
private theorem n5587_0_0j9 : SpanFeatureComponent (atomOwner ⟨5587,by decide⟩) 129 (⟨3384463,5242880,by decide,by decide⟩ : ℚ) (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5587_0_0v (by simp) n5587_0_0t9
private theorem n5587_0_0j4 : SpanFeatureComponent (atomOwner ⟨5587,by decide⟩) 129 (⟨3384463,5242880,by decide,by decide⟩ : ℚ) (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5587_valid endpointValue5588_valid endpointPass5587_4
private theorem n5587_0_0j10 : SpanFeatureComponent (atomOwner ⟨5587,by decide⟩) 129 (⟨3384463,5242880,by decide,by decide⟩ : ℚ) (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5587_valid endpointValue5588_valid endpointPass5587_10
theorem atomReplay5587 : Numerics.SpanFeatureBounds (atomOwner ⟨5587,by decide⟩) (atomSpan ⟨5587,by decide⟩) (atomLeft ⟨5587,by decide⟩) (atomRight ⟨5587,by decide⟩) := by
  have hs : atomSpan ⟨5587,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5587,by decide⟩ = (⟨3384463,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5587,by decide⟩ = (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5587_0_0j0
  · exact n5587_0_0j1
  · exact n5587_0_0j2
  · exact n5587_0_0j3
  · exact n5587_0_0j4
  · exact n5587_0_0j5
  · exact n5587_0_0j6
  · exact n5587_0_0j7
  · exact n5587_0_0j8
  · exact n5587_0_0j9
  · exact n5587_0_0j10
private theorem n5588_0_0j0 : SpanFeatureComponent (atomOwner ⟨5588,by decide⟩) 129 (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5588_0_0v (by simp) n5588_0_0t0
private theorem n5588_0_0j1 : SpanFeatureComponent (atomOwner ⟨5588,by decide⟩) 129 (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5588_0_0v (by simp) n5588_0_0t1
private theorem n5588_0_0j2 : SpanFeatureComponent (atomOwner ⟨5588,by decide⟩) 129 (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5588_0_0v (by simp) n5588_0_0t2
private theorem n5588_0_0j3 : SpanFeatureComponent (atomOwner ⟨5588,by decide⟩) 129 (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5588_0_0v (by simp) n5588_0_0t3
private theorem n5588_0_0j5 : SpanFeatureComponent (atomOwner ⟨5588,by decide⟩) 129 (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5588_0_0v (by simp) n5588_0_0t5
private theorem n5588_0_0j6 : SpanFeatureComponent (atomOwner ⟨5588,by decide⟩) 129 (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5588_0_0v (fun _ => activeSpan129) n5588_0_0t6
private theorem n5588_0_0j7 : SpanFeatureComponent (atomOwner ⟨5588,by decide⟩) 129 (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5588_0_0v (by simp) n5588_0_0t7
private theorem n5588_0_0j8 : SpanFeatureComponent (atomOwner ⟨5588,by decide⟩) 129 (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5588_0_0v (by simp) n5588_0_0t8
private theorem n5588_0_0j9 : SpanFeatureComponent (atomOwner ⟨5588,by decide⟩) 129 (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5588_0_0v (by simp) n5588_0_0t9
private theorem n5588_0_0j4 : SpanFeatureComponent (atomOwner ⟨5588,by decide⟩) 129 (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5588_valid endpointValue5589_valid endpointPass5588_4
private theorem n5588_0_0j10 : SpanFeatureComponent (atomOwner ⟨5588,by decide⟩) 129 (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5588_valid endpointValue5589_valid endpointPass5588_10
theorem atomReplay5588 : Numerics.SpanFeatureBounds (atomOwner ⟨5588,by decide⟩) (atomSpan ⟨5588,by decide⟩) (atomLeft ⟨5588,by decide⟩) (atomRight ⟨5588,by decide⟩) := by
  have hs : atomSpan ⟨5588,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5588,by decide⟩ = (⟨29242047419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5588,by decide⟩ = (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5588_0_0j0
  · exact n5588_0_0j1
  · exact n5588_0_0j2
  · exact n5588_0_0j3
  · exact n5588_0_0j4
  · exact n5588_0_0j5
  · exact n5588_0_0j6
  · exact n5588_0_0j7
  · exact n5588_0_0j8
  · exact n5588_0_0j9
  · exact n5588_0_0j10
private theorem n5589_0_0j0 : SpanFeatureComponent (atomOwner ⟨5589,by decide⟩) 129 (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5589_0_0v (by simp) n5589_0_0t0
private theorem n5589_0_0j1 : SpanFeatureComponent (atomOwner ⟨5589,by decide⟩) 129 (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5589_0_0v (by simp) n5589_0_0t1
private theorem n5589_0_0j2 : SpanFeatureComponent (atomOwner ⟨5589,by decide⟩) 129 (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5589_0_0v (by simp) n5589_0_0t2
private theorem n5589_0_0j3 : SpanFeatureComponent (atomOwner ⟨5589,by decide⟩) 129 (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5589_0_0v (by simp) n5589_0_0t3
private theorem n5589_0_0j5 : SpanFeatureComponent (atomOwner ⟨5589,by decide⟩) 129 (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5589_0_0v (by simp) n5589_0_0t5
private theorem n5589_0_0j6 : SpanFeatureComponent (atomOwner ⟨5589,by decide⟩) 129 (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5589_0_0v (fun _ => activeSpan129) n5589_0_0t6
private theorem n5589_0_0j7 : SpanFeatureComponent (atomOwner ⟨5589,by decide⟩) 129 (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5589_0_0v (by simp) n5589_0_0t7
private theorem n5589_0_0j8 : SpanFeatureComponent (atomOwner ⟨5589,by decide⟩) 129 (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5589_0_0v (by simp) n5589_0_0t8
private theorem n5589_0_0j9 : SpanFeatureComponent (atomOwner ⟨5589,by decide⟩) 129 (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5589_0_0v (by simp) n5589_0_0t9
private theorem n5589_0_0j4 : SpanFeatureComponent (atomOwner ⟨5589,by decide⟩) 129 (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5589_valid endpointValue5590_valid endpointPass5589_4
private theorem n5589_0_0j10 : SpanFeatureComponent (atomOwner ⟨5589,by decide⟩) 129 (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5589_valid endpointValue5590_valid endpointPass5589_10
theorem atomReplay5589 : Numerics.SpanFeatureBounds (atomOwner ⟨5589,by decide⟩) (atomSpan ⟨5589,by decide⟩) (atomLeft ⟨5589,by decide⟩) (atomRight ⟨5589,by decide⟩) := by
  have hs : atomSpan ⟨5589,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5589,by decide⟩ = (⟨731058397,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5589,by decide⟩ = (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5589_0_0j0
  · exact n5589_0_0j1
  · exact n5589_0_0j2
  · exact n5589_0_0j3
  · exact n5589_0_0j4
  · exact n5589_0_0j5
  · exact n5589_0_0j6
  · exact n5589_0_0j7
  · exact n5589_0_0j8
  · exact n5589_0_0j9
  · exact n5589_0_0j10
private theorem n5590_0_0j0 : SpanFeatureComponent (atomOwner ⟨5590,by decide⟩) 129 (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) (⟨892423,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5590_0_0v (by simp) n5590_0_0t0
private theorem n5590_0_0j1 : SpanFeatureComponent (atomOwner ⟨5590,by decide⟩) 129 (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) (⟨892423,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5590_0_0v (by simp) n5590_0_0t1
private theorem n5590_0_0j2 : SpanFeatureComponent (atomOwner ⟨5590,by decide⟩) 129 (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) (⟨892423,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5590_0_0v (by simp) n5590_0_0t2
private theorem n5590_0_0j3 : SpanFeatureComponent (atomOwner ⟨5590,by decide⟩) 129 (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) (⟨892423,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5590_0_0v (by simp) n5590_0_0t3
private theorem n5590_0_0j5 : SpanFeatureComponent (atomOwner ⟨5590,by decide⟩) 129 (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) (⟨892423,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5590_0_0v (by simp) n5590_0_0t5
private theorem n5590_0_0j6 : SpanFeatureComponent (atomOwner ⟨5590,by decide⟩) 129 (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) (⟨892423,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5590_0_0v (fun _ => activeSpan129) n5590_0_0t6
private theorem n5590_0_0j7 : SpanFeatureComponent (atomOwner ⟨5590,by decide⟩) 129 (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) (⟨892423,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5590_0_0v (by simp) n5590_0_0t7
private theorem n5590_0_0j8 : SpanFeatureComponent (atomOwner ⟨5590,by decide⟩) 129 (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) (⟨892423,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5590_0_0v (by simp) n5590_0_0t8
private theorem n5590_0_0j9 : SpanFeatureComponent (atomOwner ⟨5590,by decide⟩) 129 (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) (⟨892423,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5590_0_0v (by simp) n5590_0_0t9
private theorem n5590_0_0j4 : SpanFeatureComponent (atomOwner ⟨5590,by decide⟩) 129 (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) (⟨892423,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5590_valid endpointValue5591_valid endpointPass5590_4
private theorem n5590_0_0j10 : SpanFeatureComponent (atomOwner ⟨5590,by decide⟩) 129 (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) (⟨892423,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5590_valid endpointValue5591_valid endpointPass5590_10
theorem atomReplay5590 : Numerics.SpanFeatureBounds (atomOwner ⟨5590,by decide⟩) (atomSpan ⟨5590,by decide⟩) (atomLeft ⟨5590,by decide⟩) (atomRight ⟨5590,by decide⟩) := by
  have hs : atomSpan ⟨5590,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5590,by decide⟩ = (⟨1083060211,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5590,by decide⟩ = (⟨892423,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5590_0_0j0
  · exact n5590_0_0j1
  · exact n5590_0_0j2
  · exact n5590_0_0j3
  · exact n5590_0_0j4
  · exact n5590_0_0j5
  · exact n5590_0_0j6
  · exact n5590_0_0j7
  · exact n5590_0_0j8
  · exact n5590_0_0j9
  · exact n5590_0_0j10
private theorem n5591_0_0j0 : SpanFeatureComponent (atomOwner ⟨5591,by decide⟩) 129 (⟨892423,1382400,by decide,by decide⟩ : ℚ) (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5591_0_0v (by simp) n5591_0_0t0
private theorem n5591_0_0j1 : SpanFeatureComponent (atomOwner ⟨5591,by decide⟩) 129 (⟨892423,1382400,by decide,by decide⟩ : ℚ) (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5591_0_0v (by simp) n5591_0_0t1
private theorem n5591_0_0j2 : SpanFeatureComponent (atomOwner ⟨5591,by decide⟩) 129 (⟨892423,1382400,by decide,by decide⟩ : ℚ) (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5591_0_0v (by simp) n5591_0_0t2
private theorem n5591_0_0j3 : SpanFeatureComponent (atomOwner ⟨5591,by decide⟩) 129 (⟨892423,1382400,by decide,by decide⟩ : ℚ) (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5591_0_0v (by simp) n5591_0_0t3
private theorem n5591_0_0j5 : SpanFeatureComponent (atomOwner ⟨5591,by decide⟩) 129 (⟨892423,1382400,by decide,by decide⟩ : ℚ) (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5591_0_0v (by simp) n5591_0_0t5
private theorem n5591_0_0j6 : SpanFeatureComponent (atomOwner ⟨5591,by decide⟩) 129 (⟨892423,1382400,by decide,by decide⟩ : ℚ) (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5591_0_0v (fun _ => activeSpan129) n5591_0_0t6
private theorem n5591_0_0j7 : SpanFeatureComponent (atomOwner ⟨5591,by decide⟩) 129 (⟨892423,1382400,by decide,by decide⟩ : ℚ) (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5591_0_0v (by simp) n5591_0_0t7
private theorem n5591_0_0j8 : SpanFeatureComponent (atomOwner ⟨5591,by decide⟩) 129 (⟨892423,1382400,by decide,by decide⟩ : ℚ) (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5591_0_0v (by simp) n5591_0_0t8
private theorem n5591_0_0j9 : SpanFeatureComponent (atomOwner ⟨5591,by decide⟩) 129 (⟨892423,1382400,by decide,by decide⟩ : ℚ) (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5591_0_0v (by simp) n5591_0_0t9
private theorem n5591_0_0j4 : SpanFeatureComponent (atomOwner ⟨5591,by decide⟩) 129 (⟨892423,1382400,by decide,by decide⟩ : ℚ) (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5591_valid endpointValue5592_valid endpointPass5591_4
private theorem n5591_0_0j10 : SpanFeatureComponent (atomOwner ⟨5591,by decide⟩) 129 (⟨892423,1382400,by decide,by decide⟩ : ℚ) (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5591_valid endpointValue5592_valid endpointPass5591_10
theorem atomReplay5591 : Numerics.SpanFeatureBounds (atomOwner ⟨5591,by decide⟩) (atomSpan ⟨5591,by decide⟩) (atomLeft ⟨5591,by decide⟩) (atomRight ⟨5591,by decide⟩) := by
  have hs : atomSpan ⟨5591,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5591,by decide⟩ = (⟨892423,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5591,by decide⟩ = (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5591_0_0j0
  · exact n5591_0_0j1
  · exact n5591_0_0j2
  · exact n5591_0_0j3
  · exact n5591_0_0j4
  · exact n5591_0_0j5
  · exact n5591_0_0j6
  · exact n5591_0_0j7
  · exact n5591_0_0j8
  · exact n5591_0_0j9
  · exact n5591_0_0j10
private theorem n5592_0_0j0 : SpanFeatureComponent (atomOwner ⟨5592,by decide⟩) 129 (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) (⟨135386589,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5592_0_0v (by simp) n5592_0_0t0
private theorem n5592_0_0j1 : SpanFeatureComponent (atomOwner ⟨5592,by decide⟩) 129 (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) (⟨135386589,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5592_0_0v (by simp) n5592_0_0t1
private theorem n5592_0_0j2 : SpanFeatureComponent (atomOwner ⟨5592,by decide⟩) 129 (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) (⟨135386589,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5592_0_0v (by simp) n5592_0_0t2
private theorem n5592_0_0j3 : SpanFeatureComponent (atomOwner ⟨5592,by decide⟩) 129 (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) (⟨135386589,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5592_0_0v (by simp) n5592_0_0t3
private theorem n5592_0_0j5 : SpanFeatureComponent (atomOwner ⟨5592,by decide⟩) 129 (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) (⟨135386589,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5592_0_0v (by simp) n5592_0_0t5
private theorem n5592_0_0j6 : SpanFeatureComponent (atomOwner ⟨5592,by decide⟩) 129 (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) (⟨135386589,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5592_0_0v (fun _ => activeSpan129) n5592_0_0t6
private theorem n5592_0_0j7 : SpanFeatureComponent (atomOwner ⟨5592,by decide⟩) 129 (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) (⟨135386589,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5592_0_0v (by simp) n5592_0_0t7
private theorem n5592_0_0j8 : SpanFeatureComponent (atomOwner ⟨5592,by decide⟩) 129 (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) (⟨135386589,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5592_0_0v (by simp) n5592_0_0t8
private theorem n5592_0_0j9 : SpanFeatureComponent (atomOwner ⟨5592,by decide⟩) 129 (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) (⟨135386589,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5592_0_0v (by simp) n5592_0_0t9
private theorem n5592_0_0j4 : SpanFeatureComponent (atomOwner ⟨5592,by decide⟩) 129 (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) (⟨135386589,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5592_valid endpointValue5593_valid endpointPass5592_4
private theorem n5592_0_0j10 : SpanFeatureComponent (atomOwner ⟨5592,by decide⟩) 129 (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) (⟨135386589,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5592_valid endpointValue5593_valid endpointPass5592_10
theorem atomReplay5592 : Numerics.SpanFeatureBounds (atomOwner ⟨5592,by decide⟩) (atomSpan ⟨5592,by decide⟩) (atomLeft ⟨5592,by decide⟩) (atomRight ⟨5592,by decide⟩) := by
  have hs : atomSpan ⟨5592,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5592,by decide⟩ = (⟨1169728375,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5592,by decide⟩ = (⟨135386589,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5592_0_0j0
  · exact n5592_0_0j1
  · exact n5592_0_0j2
  · exact n5592_0_0j3
  · exact n5592_0_0j4
  · exact n5592_0_0j5
  · exact n5592_0_0j6
  · exact n5592_0_0j7
  · exact n5592_0_0j8
  · exact n5592_0_0j9
  · exact n5592_0_0j10
private theorem n5593_0_0j0 : SpanFeatureComponent (atomOwner ⟨5593,by decide⟩) 129 (⟨135386589,209715200,by decide,by decide⟩ : ℚ) (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5593_0_0v (by simp) n5593_0_0t0
private theorem n5593_0_0j1 : SpanFeatureComponent (atomOwner ⟨5593,by decide⟩) 129 (⟨135386589,209715200,by decide,by decide⟩ : ℚ) (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5593_0_0v (by simp) n5593_0_0t1
private theorem n5593_0_0j2 : SpanFeatureComponent (atomOwner ⟨5593,by decide⟩) 129 (⟨135386589,209715200,by decide,by decide⟩ : ℚ) (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5593_0_0v (by simp) n5593_0_0t2
private theorem n5593_0_0j3 : SpanFeatureComponent (atomOwner ⟨5593,by decide⟩) 129 (⟨135386589,209715200,by decide,by decide⟩ : ℚ) (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5593_0_0v (by simp) n5593_0_0t3
private theorem n5593_0_0j5 : SpanFeatureComponent (atomOwner ⟨5593,by decide⟩) 129 (⟨135386589,209715200,by decide,by decide⟩ : ℚ) (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5593_0_0v (by simp) n5593_0_0t5
private theorem n5593_0_0j6 : SpanFeatureComponent (atomOwner ⟨5593,by decide⟩) 129 (⟨135386589,209715200,by decide,by decide⟩ : ℚ) (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5593_0_0v (fun _ => activeSpan129) n5593_0_0t6
private theorem n5593_0_0j7 : SpanFeatureComponent (atomOwner ⟨5593,by decide⟩) 129 (⟨135386589,209715200,by decide,by decide⟩ : ℚ) (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5593_0_0v (by simp) n5593_0_0t7
private theorem n5593_0_0j8 : SpanFeatureComponent (atomOwner ⟨5593,by decide⟩) 129 (⟨135386589,209715200,by decide,by decide⟩ : ℚ) (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5593_0_0v (by simp) n5593_0_0t8
private theorem n5593_0_0j9 : SpanFeatureComponent (atomOwner ⟨5593,by decide⟩) 129 (⟨135386589,209715200,by decide,by decide⟩ : ℚ) (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5593_0_0v (by simp) n5593_0_0t9
private theorem n5593_0_0j4 : SpanFeatureComponent (atomOwner ⟨5593,by decide⟩) 129 (⟨135386589,209715200,by decide,by decide⟩ : ℚ) (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5593_valid endpointValue5594_valid endpointPass5593_4
private theorem n5593_0_0j10 : SpanFeatureComponent (atomOwner ⟨5593,by decide⟩) 129 (⟨135386589,209715200,by decide,by decide⟩ : ℚ) (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5593_valid endpointValue5594_valid endpointPass5593_10
theorem atomReplay5593 : Numerics.SpanFeatureBounds (atomOwner ⟨5593,by decide⟩) (atomSpan ⟨5593,by decide⟩) (atomLeft ⟨5593,by decide⟩) (atomRight ⟨5593,by decide⟩) := by
  have hs : atomSpan ⟨5593,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5593,by decide⟩ = (⟨135386589,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5593,by decide⟩ = (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5593_0_0j0
  · exact n5593_0_0j1
  · exact n5593_0_0j2
  · exact n5593_0_0j3
  · exact n5593_0_0j4
  · exact n5593_0_0j5
  · exact n5593_0_0j6
  · exact n5593_0_0j7
  · exact n5593_0_0j8
  · exact n5593_0_0j9
  · exact n5593_0_0j10
private theorem n5594_0_0j0 : SpanFeatureComponent (atomOwner ⟨5594,by decide⟩) 129 (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) (⟨456938983,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5594_0_0v (by simp) n5594_0_0t0
private theorem n5594_0_0j1 : SpanFeatureComponent (atomOwner ⟨5594,by decide⟩) 129 (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) (⟨456938983,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5594_0_0v (by simp) n5594_0_0t1
private theorem n5594_0_0j2 : SpanFeatureComponent (atomOwner ⟨5594,by decide⟩) 129 (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) (⟨456938983,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5594_0_0v (by simp) n5594_0_0t2
private theorem n5594_0_0j3 : SpanFeatureComponent (atomOwner ⟨5594,by decide⟩) 129 (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) (⟨456938983,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5594_0_0v (by simp) n5594_0_0t3
private theorem n5594_0_0j5 : SpanFeatureComponent (atomOwner ⟨5594,by decide⟩) 129 (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) (⟨456938983,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5594_0_0v (by simp) n5594_0_0t5
private theorem n5594_0_0j6 : SpanFeatureComponent (atomOwner ⟨5594,by decide⟩) 129 (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) (⟨456938983,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5594_0_0v (fun _ => activeSpan129) n5594_0_0t6
private theorem n5594_0_0j7 : SpanFeatureComponent (atomOwner ⟨5594,by decide⟩) 129 (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) (⟨456938983,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5594_0_0v (by simp) n5594_0_0t7
private theorem n5594_0_0j8 : SpanFeatureComponent (atomOwner ⟨5594,by decide⟩) 129 (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) (⟨456938983,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5594_0_0v (by simp) n5594_0_0t8
private theorem n5594_0_0j9 : SpanFeatureComponent (atomOwner ⟨5594,by decide⟩) 129 (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) (⟨456938983,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5594_0_0v (by simp) n5594_0_0t9
private theorem n5594_0_0j4 : SpanFeatureComponent (atomOwner ⟨5594,by decide⟩) 129 (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) (⟨456938983,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5594_valid endpointValue5595_valid endpointPass5594_4
private theorem n5594_0_0j10 : SpanFeatureComponent (atomOwner ⟨5594,by decide⟩) 129 (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) (⟨456938983,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5594_valid endpointValue5595_valid endpointPass5594_10
theorem atomReplay5594 : Numerics.SpanFeatureBounds (atomOwner ⟨5594,by decide⟩) (atomSpan ⟨5594,by decide⟩) (atomLeft ⟨5594,by decide⟩) (atomRight ⟨5594,by decide⟩) := by
  have hs : atomSpan ⟨5594,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5594,by decide⟩ = (⟨5848759681,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5594,by decide⟩ = (⟨456938983,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5594_0_0j0
  · exact n5594_0_0j1
  · exact n5594_0_0j2
  · exact n5594_0_0j3
  · exact n5594_0_0j4
  · exact n5594_0_0j5
  · exact n5594_0_0j6
  · exact n5594_0_0j7
  · exact n5594_0_0j8
  · exact n5594_0_0j9
  · exact n5594_0_0j10
private theorem n5595_0_0j0 : SpanFeatureComponent (atomOwner ⟨5595,by decide⟩) 129 (⟨456938983,707788800,by decide,by decide⟩ : ℚ) (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5595_0_0v (by simp) n5595_0_0t0
private theorem n5595_0_0j1 : SpanFeatureComponent (atomOwner ⟨5595,by decide⟩) 129 (⟨456938983,707788800,by decide,by decide⟩ : ℚ) (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5595_0_0v (by simp) n5595_0_0t1
private theorem n5595_0_0j2 : SpanFeatureComponent (atomOwner ⟨5595,by decide⟩) 129 (⟨456938983,707788800,by decide,by decide⟩ : ℚ) (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5595_0_0v (by simp) n5595_0_0t2
private theorem n5595_0_0j3 : SpanFeatureComponent (atomOwner ⟨5595,by decide⟩) 129 (⟨456938983,707788800,by decide,by decide⟩ : ℚ) (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5595_0_0v (by simp) n5595_0_0t3
private theorem n5595_0_0j5 : SpanFeatureComponent (atomOwner ⟨5595,by decide⟩) 129 (⟨456938983,707788800,by decide,by decide⟩ : ℚ) (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5595_0_0v (by simp) n5595_0_0t5
private theorem n5595_0_0j6 : SpanFeatureComponent (atomOwner ⟨5595,by decide⟩) 129 (⟨456938983,707788800,by decide,by decide⟩ : ℚ) (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5595_0_0v (fun _ => activeSpan129) n5595_0_0t6
private theorem n5595_0_0j7 : SpanFeatureComponent (atomOwner ⟨5595,by decide⟩) 129 (⟨456938983,707788800,by decide,by decide⟩ : ℚ) (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5595_0_0v (by simp) n5595_0_0t7
private theorem n5595_0_0j8 : SpanFeatureComponent (atomOwner ⟨5595,by decide⟩) 129 (⟨456938983,707788800,by decide,by decide⟩ : ℚ) (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5595_0_0v (by simp) n5595_0_0t8
private theorem n5595_0_0j9 : SpanFeatureComponent (atomOwner ⟨5595,by decide⟩) 129 (⟨456938983,707788800,by decide,by decide⟩ : ℚ) (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5595_0_0v (by simp) n5595_0_0t9
private theorem n5595_0_0j4 : SpanFeatureComponent (atomOwner ⟨5595,by decide⟩) 129 (⟨456938983,707788800,by decide,by decide⟩ : ℚ) (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5595_valid endpointValue5596_valid endpointPass5595_4
private theorem n5595_0_0j10 : SpanFeatureComponent (atomOwner ⟨5595,by decide⟩) 129 (⟨456938983,707788800,by decide,by decide⟩ : ℚ) (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5595_valid endpointValue5596_valid endpointPass5595_10
theorem atomReplay5595 : Numerics.SpanFeatureBounds (atomOwner ⟨5595,by decide⟩) (atomSpan ⟨5595,by decide⟩) (atomLeft ⟨5595,by decide⟩) (atomRight ⟨5595,by decide⟩) := by
  have hs : atomSpan ⟨5595,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5595,by decide⟩ = (⟨456938983,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5595,by decide⟩ = (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5595_0_0j0
  · exact n5595_0_0j1
  · exact n5595_0_0j2
  · exact n5595_0_0j3
  · exact n5595_0_0j4
  · exact n5595_0_0j5
  · exact n5595_0_0j6
  · exact n5595_0_0j7
  · exact n5595_0_0j8
  · exact n5595_0_0j9
  · exact n5595_0_0j10
private theorem n5596_0_0j0 : SpanFeatureComponent (atomOwner ⟨5596,by decide⟩) 129 (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5596_0_0v (by simp) n5596_0_0t0
private theorem n5596_0_0j1 : SpanFeatureComponent (atomOwner ⟨5596,by decide⟩) 129 (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5596_0_0v (by simp) n5596_0_0t1
private theorem n5596_0_0j2 : SpanFeatureComponent (atomOwner ⟨5596,by decide⟩) 129 (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5596_0_0v (by simp) n5596_0_0t2
private theorem n5596_0_0j3 : SpanFeatureComponent (atomOwner ⟨5596,by decide⟩) 129 (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5596_0_0v (by simp) n5596_0_0t3
private theorem n5596_0_0j5 : SpanFeatureComponent (atomOwner ⟨5596,by decide⟩) 129 (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5596_0_0v (by simp) n5596_0_0t5
private theorem n5596_0_0j6 : SpanFeatureComponent (atomOwner ⟨5596,by decide⟩) 129 (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5596_0_0v (fun _ => activeSpan129) n5596_0_0t6
private theorem n5596_0_0j7 : SpanFeatureComponent (atomOwner ⟨5596,by decide⟩) 129 (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5596_0_0v (by simp) n5596_0_0t7
private theorem n5596_0_0j8 : SpanFeatureComponent (atomOwner ⟨5596,by decide⟩) 129 (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5596_0_0v (by simp) n5596_0_0t8
private theorem n5596_0_0j9 : SpanFeatureComponent (atomOwner ⟨5596,by decide⟩) 129 (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5596_0_0v (by simp) n5596_0_0t9
private theorem n5596_0_0j4 : SpanFeatureComponent (atomOwner ⟨5596,by decide⟩) 129 (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5596_valid endpointValue5597_valid endpointPass5596_4
private theorem n5596_0_0j10 : SpanFeatureComponent (atomOwner ⟨5596,by decide⟩) 129 (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5596_valid endpointValue5597_valid endpointPass5596_10
theorem atomReplay5596 : Numerics.SpanFeatureBounds (atomOwner ⟨5596,by decide⟩) (atomSpan ⟨5596,by decide⟩) (atomLeft ⟨5596,by decide⟩) (atomRight ⟨5596,by decide⟩) := by
  have hs : atomSpan ⟨5596,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5596,by decide⟩ = (⟨1083125657,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5596,by decide⟩ = (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5596_0_0j0
  · exact n5596_0_0j1
  · exact n5596_0_0j2
  · exact n5596_0_0j3
  · exact n5596_0_0j4
  · exact n5596_0_0j5
  · exact n5596_0_0j6
  · exact n5596_0_0j7
  · exact n5596_0_0j8
  · exact n5596_0_0j9
  · exact n5596_0_0j10
private theorem n5597_0_0j0 : SpanFeatureComponent (atomOwner ⟨5597,by decide⟩) 129 (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5597_0_0v (by simp) n5597_0_0t0
private theorem n5597_0_0j1 : SpanFeatureComponent (atomOwner ⟨5597,by decide⟩) 129 (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5597_0_0v (by simp) n5597_0_0t1
private theorem n5597_0_0j2 : SpanFeatureComponent (atomOwner ⟨5597,by decide⟩) 129 (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5597_0_0v (by simp) n5597_0_0t2
private theorem n5597_0_0j3 : SpanFeatureComponent (atomOwner ⟨5597,by decide⟩) 129 (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5597_0_0v (by simp) n5597_0_0t3
private theorem n5597_0_0j5 : SpanFeatureComponent (atomOwner ⟨5597,by decide⟩) 129 (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5597_0_0v (by simp) n5597_0_0t5
private theorem n5597_0_0j6 : SpanFeatureComponent (atomOwner ⟨5597,by decide⟩) 129 (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5597_0_0v (fun _ => activeSpan129) n5597_0_0t6
private theorem n5597_0_0j7 : SpanFeatureComponent (atomOwner ⟨5597,by decide⟩) 129 (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5597_0_0v (by simp) n5597_0_0t7
private theorem n5597_0_0j8 : SpanFeatureComponent (atomOwner ⟨5597,by decide⟩) 129 (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5597_0_0v (by simp) n5597_0_0t8
private theorem n5597_0_0j9 : SpanFeatureComponent (atomOwner ⟨5597,by decide⟩) 129 (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5597_0_0v (by simp) n5597_0_0t9
private theorem n5597_0_0j4 : SpanFeatureComponent (atomOwner ⟨5597,by decide⟩) 129 (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5597_valid endpointValue5598_valid endpointPass5597_4
private theorem n5597_0_0j10 : SpanFeatureComponent (atomOwner ⟨5597,by decide⟩) 129 (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5597_valid endpointValue5598_valid endpointPass5597_10
theorem atomReplay5597 : Numerics.SpanFeatureBounds (atomOwner ⟨5597,by decide⟩) (atomSpan ⟨5597,by decide⟩) (atomLeft ⟨5597,by decide⟩) (atomRight ⟨5597,by decide⟩) := by
  have hs : atomSpan ⟨5597,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5597,by decide⟩ = (⟨731117297,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5597,by decide⟩ = (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5597_0_0j0
  · exact n5597_0_0j1
  · exact n5597_0_0j2
  · exact n5597_0_0j3
  · exact n5597_0_0j4
  · exact n5597_0_0j5
  · exact n5597_0_0j6
  · exact n5597_0_0j7
  · exact n5597_0_0j8
  · exact n5597_0_0j9
  · exact n5597_0_0j10
private theorem n5598_0_0j0 : SpanFeatureComponent (atomOwner ⟨5598,by decide⟩) 129 (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) (⟨423109,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5598_0_0v (by simp) n5598_0_0t0
private theorem n5598_0_0j1 : SpanFeatureComponent (atomOwner ⟨5598,by decide⟩) 129 (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) (⟨423109,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5598_0_0v (by simp) n5598_0_0t1
private theorem n5598_0_0j2 : SpanFeatureComponent (atomOwner ⟨5598,by decide⟩) 129 (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) (⟨423109,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5598_0_0v (by simp) n5598_0_0t2
private theorem n5598_0_0j3 : SpanFeatureComponent (atomOwner ⟨5598,by decide⟩) 129 (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) (⟨423109,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5598_0_0v (by simp) n5598_0_0t3
private theorem n5598_0_0j5 : SpanFeatureComponent (atomOwner ⟨5598,by decide⟩) 129 (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) (⟨423109,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5598_0_0v (by simp) n5598_0_0t5
private theorem n5598_0_0j6 : SpanFeatureComponent (atomOwner ⟨5598,by decide⟩) 129 (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) (⟨423109,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5598_0_0v (fun _ => activeSpan129) n5598_0_0t6
private theorem n5598_0_0j7 : SpanFeatureComponent (atomOwner ⟨5598,by decide⟩) 129 (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) (⟨423109,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5598_0_0v (by simp) n5598_0_0t7
private theorem n5598_0_0j8 : SpanFeatureComponent (atomOwner ⟨5598,by decide⟩) 129 (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) (⟨423109,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5598_0_0v (by simp) n5598_0_0t8
private theorem n5598_0_0j9 : SpanFeatureComponent (atomOwner ⟨5598,by decide⟩) 129 (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) (⟨423109,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5598_0_0v (by simp) n5598_0_0t9
private theorem n5598_0_0j4 : SpanFeatureComponent (atomOwner ⟨5598,by decide⟩) 129 (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) (⟨423109,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5598_valid endpointValue5599_valid endpointPass5598_4
private theorem n5598_0_0j10 : SpanFeatureComponent (atomOwner ⟨5598,by decide⟩) 129 (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) (⟨423109,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5598_valid endpointValue5599_valid endpointPass5598_10
theorem atomReplay5598 : Numerics.SpanFeatureBounds (atomOwner ⟨5598,by decide⟩) (atomSpan ⟨5598,by decide⟩) (atomLeft ⟨5598,by decide⟩) (atomRight ⟨5598,by decide⟩) := by
  have hs : atomSpan ⟨5598,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5598,by decide⟩ = (⟨29244992329,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5598,by decide⟩ = (⟨423109,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5598_0_0j0
  · exact n5598_0_0j1
  · exact n5598_0_0j2
  · exact n5598_0_0j3
  · exact n5598_0_0j4
  · exact n5598_0_0j5
  · exact n5598_0_0j6
  · exact n5598_0_0j7
  · exact n5598_0_0j8
  · exact n5598_0_0j9
  · exact n5598_0_0j10
private theorem n5599_0_0j0 : SpanFeatureComponent (atomOwner ⟨5599,by decide⟩) 129 (⟨423109,655360,by decide,by decide⟩ : ℚ) (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5599_0_0v (by simp) n5599_0_0t0
private theorem n5599_0_0j1 : SpanFeatureComponent (atomOwner ⟨5599,by decide⟩) 129 (⟨423109,655360,by decide,by decide⟩ : ℚ) (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5599_0_0v (by simp) n5599_0_0t1
private theorem n5599_0_0j2 : SpanFeatureComponent (atomOwner ⟨5599,by decide⟩) 129 (⟨423109,655360,by decide,by decide⟩ : ℚ) (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5599_0_0v (by simp) n5599_0_0t2
private theorem n5599_0_0j3 : SpanFeatureComponent (atomOwner ⟨5599,by decide⟩) 129 (⟨423109,655360,by decide,by decide⟩ : ℚ) (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5599_0_0v (by simp) n5599_0_0t3
private theorem n5599_0_0j5 : SpanFeatureComponent (atomOwner ⟨5599,by decide⟩) 129 (⟨423109,655360,by decide,by decide⟩ : ℚ) (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5599_0_0v (by simp) n5599_0_0t5
private theorem n5599_0_0j6 : SpanFeatureComponent (atomOwner ⟨5599,by decide⟩) 129 (⟨423109,655360,by decide,by decide⟩ : ℚ) (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5599_0_0v (fun _ => activeSpan129) n5599_0_0t6
private theorem n5599_0_0j7 : SpanFeatureComponent (atomOwner ⟨5599,by decide⟩) 129 (⟨423109,655360,by decide,by decide⟩ : ℚ) (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5599_0_0v (by simp) n5599_0_0t7
private theorem n5599_0_0j8 : SpanFeatureComponent (atomOwner ⟨5599,by decide⟩) 129 (⟨423109,655360,by decide,by decide⟩ : ℚ) (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5599_0_0v (by simp) n5599_0_0t8
private theorem n5599_0_0j9 : SpanFeatureComponent (atomOwner ⟨5599,by decide⟩) 129 (⟨423109,655360,by decide,by decide⟩ : ℚ) (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5599_0_0v (by simp) n5599_0_0t9
private theorem n5599_0_0j4 : SpanFeatureComponent (atomOwner ⟨5599,by decide⟩) 129 (⟨423109,655360,by decide,by decide⟩ : ℚ) (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5599_valid endpointValue5600_valid endpointPass5599_4
private theorem n5599_0_0j10 : SpanFeatureComponent (atomOwner ⟨5599,by decide⟩) 129 (⟨423109,655360,by decide,by decide⟩ : ℚ) (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5599_valid endpointValue5600_valid endpointPass5599_10
theorem atomReplay5599 : Numerics.SpanFeatureBounds (atomOwner ⟨5599,by decide⟩) (atomSpan ⟨5599,by decide⟩) (atomLeft ⟨5599,by decide⟩) (atomRight ⟨5599,by decide⟩) := by
  have hs : atomSpan ⟨5599,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5599,by decide⟩ = (⟨423109,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5599,by decide⟩ = (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5599_0_0j0
  · exact n5599_0_0j1
  · exact n5599_0_0j2
  · exact n5599_0_0j3
  · exact n5599_0_0j4
  · exact n5599_0_0j5
  · exact n5599_0_0j6
  · exact n5599_0_0j7
  · exact n5599_0_0j8
  · exact n5599_0_0j9
  · exact n5599_0_0j10

theorem replayPart174 : CoversIndices AtomReplayed 5568 5600 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5568 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5568
  · intro h
    exact atomReplay5569
  · intro h
    exact atomReplay5570
  · intro h
    exact atomReplay5571
  · intro h
    exact atomReplay5572
  · intro h
    exact atomReplay5573
  · intro h
    exact atomReplay5574
  · intro h
    exact atomReplay5575
  · intro h
    exact atomReplay5576
  · intro h
    exact atomReplay5577
  · intro h
    exact atomReplay5578
  · intro h
    exact atomReplay5579
  · intro h
    exact atomReplay5580
  · intro h
    exact atomReplay5581
  · intro h
    exact atomReplay5582
  · intro h
    exact atomReplay5583
  · intro h
    exact atomReplay5584
  · intro h
    exact atomReplay5585
  · intro h
    exact atomReplay5586
  · intro h
    exact atomReplay5587
  · intro h
    exact atomReplay5588
  · intro h
    exact atomReplay5589
  · intro h
    exact atomReplay5590
  · intro h
    exact atomReplay5591
  · intro h
    exact atomReplay5592
  · intro h
    exact atomReplay5593
  · intro h
    exact atomReplay5594
  · intro h
    exact atomReplay5595
  · intro h
    exact atomReplay5596
  · intro h
    exact atomReplay5597
  · intro h
    exact atomReplay5598
  · intro h
    exact atomReplay5599
end Frankl.CertificateFeature
