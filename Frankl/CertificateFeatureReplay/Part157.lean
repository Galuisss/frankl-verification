import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part157
import Frankl.CertificateFeatureReplay.Part155
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5024_0_0j0 : SpanFeatureComponent (atomOwner ⟨5024,by decide⟩) 128 (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5024_0_0v (by simp) n5024_0_0t0
private theorem n5024_0_0j1 : SpanFeatureComponent (atomOwner ⟨5024,by decide⟩) 128 (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5024_0_0v (by simp) n5024_0_0t1
private theorem n5024_0_0j2 : SpanFeatureComponent (atomOwner ⟨5024,by decide⟩) 128 (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5024_0_0v (by simp) n5024_0_0t2
private theorem n5024_0_0j3 : SpanFeatureComponent (atomOwner ⟨5024,by decide⟩) 128 (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5024_0_0v (by simp) n5024_0_0t3
private theorem n5024_0_0j5 : SpanFeatureComponent (atomOwner ⟨5024,by decide⟩) 128 (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5024_0_0v (by simp) n5024_0_0t5
private theorem n5024_0_0j6 : SpanFeatureComponent (atomOwner ⟨5024,by decide⟩) 128 (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5024_0_0v (fun _ => activeSpan128) n5024_0_0t6
private theorem n5024_0_0j7 : SpanFeatureComponent (atomOwner ⟨5024,by decide⟩) 128 (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5024_0_0v (by simp) n5024_0_0t7
private theorem n5024_0_0j8 : SpanFeatureComponent (atomOwner ⟨5024,by decide⟩) 128 (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5024_0_0v (by simp) n5024_0_0t8
private theorem n5024_0_0j9 : SpanFeatureComponent (atomOwner ⟨5024,by decide⟩) 128 (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5024_0_0v (by simp) n5024_0_0t9
private theorem n5024_0_0j4 : SpanFeatureComponent (atomOwner ⟨5024,by decide⟩) 128 (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5024_valid endpointValue5025_valid endpointPass5024_4
private theorem n5024_0_0j10 : SpanFeatureComponent (atomOwner ⟨5024,by decide⟩) 128 (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5024_valid endpointValue5025_valid endpointPass5024_10
theorem atomReplay5024 : Numerics.SpanFeatureBounds (atomOwner ⟨5024,by decide⟩) (atomSpan ⟨5024,by decide⟩) (atomLeft ⟨5024,by decide⟩) (atomRight ⟨5024,by decide⟩) := by
  have hs : atomSpan ⟨5024,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5024,by decide⟩ = (⟨29035057463,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5024,by decide⟩ = (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5024_0_0j0
  · exact n5024_0_0j1
  · exact n5024_0_0j2
  · exact n5024_0_0j3
  · exact n5024_0_0j4
  · exact n5024_0_0j5
  · exact n5024_0_0j6
  · exact n5024_0_0j7
  · exact n5024_0_0j8
  · exact n5024_0_0j9
  · exact n5024_0_0j10
private theorem n5025_0_0j0 : SpanFeatureComponent (atomOwner ⟨5025,by decide⟩) 128 (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5025_0_0v (by simp) n5025_0_0t0
private theorem n5025_0_0j1 : SpanFeatureComponent (atomOwner ⟨5025,by decide⟩) 128 (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5025_0_0v (by simp) n5025_0_0t1
private theorem n5025_0_0j2 : SpanFeatureComponent (atomOwner ⟨5025,by decide⟩) 128 (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5025_0_0v (by simp) n5025_0_0t2
private theorem n5025_0_0j3 : SpanFeatureComponent (atomOwner ⟨5025,by decide⟩) 128 (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5025_0_0v (by simp) n5025_0_0t3
private theorem n5025_0_0j5 : SpanFeatureComponent (atomOwner ⟨5025,by decide⟩) 128 (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5025_0_0v (by simp) n5025_0_0t5
private theorem n5025_0_0j6 : SpanFeatureComponent (atomOwner ⟨5025,by decide⟩) 128 (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5025_0_0v (fun _ => activeSpan128) n5025_0_0t6
private theorem n5025_0_0j7 : SpanFeatureComponent (atomOwner ⟨5025,by decide⟩) 128 (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5025_0_0v (by simp) n5025_0_0t7
private theorem n5025_0_0j8 : SpanFeatureComponent (atomOwner ⟨5025,by decide⟩) 128 (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5025_0_0v (by simp) n5025_0_0t8
private theorem n5025_0_0j9 : SpanFeatureComponent (atomOwner ⟨5025,by decide⟩) 128 (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5025_0_0v (by simp) n5025_0_0t9
private theorem n5025_0_0j4 : SpanFeatureComponent (atomOwner ⟨5025,by decide⟩) 128 (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5025_valid endpointValue5026_valid endpointPass5025_4
private theorem n5025_0_0j10 : SpanFeatureComponent (atomOwner ⟨5025,by decide⟩) 128 (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5025_valid endpointValue5026_valid endpointPass5025_10
theorem atomReplay5025 : Numerics.SpanFeatureBounds (atomOwner ⟨5025,by decide⟩) (atomSpan ⟨5025,by decide⟩) (atomLeft ⟨5025,by decide⟩) (atomRight ⟨5025,by decide⟩) := by
  have hs : atomSpan ⟨5025,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5025,by decide⟩ = (⟨3629427083,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5025,by decide⟩ = (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5025_0_0j0
  · exact n5025_0_0j1
  · exact n5025_0_0j2
  · exact n5025_0_0j3
  · exact n5025_0_0j4
  · exact n5025_0_0j5
  · exact n5025_0_0j6
  · exact n5025_0_0j7
  · exact n5025_0_0j8
  · exact n5025_0_0j9
  · exact n5025_0_0j10
private theorem n5026_0_0j0 : SpanFeatureComponent (atomOwner ⟨5026,by decide⟩) 128 (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) (⟨453689657,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5026_0_0v (by simp) n5026_0_0t0
private theorem n5026_0_0j1 : SpanFeatureComponent (atomOwner ⟨5026,by decide⟩) 128 (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) (⟨453689657,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5026_0_0v (by simp) n5026_0_0t1
private theorem n5026_0_0j2 : SpanFeatureComponent (atomOwner ⟨5026,by decide⟩) 128 (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) (⟨453689657,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5026_0_0v (by simp) n5026_0_0t2
private theorem n5026_0_0j3 : SpanFeatureComponent (atomOwner ⟨5026,by decide⟩) 128 (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) (⟨453689657,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5026_0_0v (by simp) n5026_0_0t3
private theorem n5026_0_0j5 : SpanFeatureComponent (atomOwner ⟨5026,by decide⟩) 128 (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) (⟨453689657,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5026_0_0v (by simp) n5026_0_0t5
private theorem n5026_0_0j6 : SpanFeatureComponent (atomOwner ⟨5026,by decide⟩) 128 (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) (⟨453689657,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5026_0_0v (fun _ => activeSpan128) n5026_0_0t6
private theorem n5026_0_0j7 : SpanFeatureComponent (atomOwner ⟨5026,by decide⟩) 128 (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) (⟨453689657,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5026_0_0v (by simp) n5026_0_0t7
private theorem n5026_0_0j8 : SpanFeatureComponent (atomOwner ⟨5026,by decide⟩) 128 (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) (⟨453689657,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5026_0_0v (by simp) n5026_0_0t8
private theorem n5026_0_0j9 : SpanFeatureComponent (atomOwner ⟨5026,by decide⟩) 128 (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) (⟨453689657,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5026_0_0v (by simp) n5026_0_0t9
private theorem n5026_0_0j4 : SpanFeatureComponent (atomOwner ⟨5026,by decide⟩) 128 (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) (⟨453689657,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5026_valid endpointValue5027_valid endpointPass5026_4
private theorem n5026_0_0j10 : SpanFeatureComponent (atomOwner ⟨5026,by decide⟩) 128 (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) (⟨453689657,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5026_valid endpointValue5027_valid endpointPass5026_10
theorem atomReplay5026 : Numerics.SpanFeatureBounds (atomOwner ⟨5026,by decide⟩) (atomSpan ⟨5026,by decide⟩) (atomLeft ⟨5026,by decide⟩) (atomRight ⟨5026,by decide⟩) := by
  have hs : atomSpan ⟨5026,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5026,by decide⟩ = (⟨1075399143,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5026,by decide⟩ = (⟨453689657,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5026_0_0j0
  · exact n5026_0_0j1
  · exact n5026_0_0j2
  · exact n5026_0_0j3
  · exact n5026_0_0j4
  · exact n5026_0_0j5
  · exact n5026_0_0j6
  · exact n5026_0_0j7
  · exact n5026_0_0j8
  · exact n5026_0_0j9
  · exact n5026_0_0j10
private theorem n5027_0_0j0 : SpanFeatureComponent (atomOwner ⟨5027,by decide⟩) 128 (⟨453689657,707788800,by decide,by decide⟩ : ℚ) (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5027_0_0v (by simp) n5027_0_0t0
private theorem n5027_0_0j1 : SpanFeatureComponent (atomOwner ⟨5027,by decide⟩) 128 (⟨453689657,707788800,by decide,by decide⟩ : ℚ) (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5027_0_0v (by simp) n5027_0_0t1
private theorem n5027_0_0j2 : SpanFeatureComponent (atomOwner ⟨5027,by decide⟩) 128 (⟨453689657,707788800,by decide,by decide⟩ : ℚ) (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5027_0_0v (by simp) n5027_0_0t2
private theorem n5027_0_0j3 : SpanFeatureComponent (atomOwner ⟨5027,by decide⟩) 128 (⟨453689657,707788800,by decide,by decide⟩ : ℚ) (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5027_0_0v (by simp) n5027_0_0t3
private theorem n5027_0_0j5 : SpanFeatureComponent (atomOwner ⟨5027,by decide⟩) 128 (⟨453689657,707788800,by decide,by decide⟩ : ℚ) (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5027_0_0v (by simp) n5027_0_0t5
private theorem n5027_0_0j6 : SpanFeatureComponent (atomOwner ⟨5027,by decide⟩) 128 (⟨453689657,707788800,by decide,by decide⟩ : ℚ) (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5027_0_0v (fun _ => activeSpan128) n5027_0_0t6
private theorem n5027_0_0j7 : SpanFeatureComponent (atomOwner ⟨5027,by decide⟩) 128 (⟨453689657,707788800,by decide,by decide⟩ : ℚ) (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5027_0_0v (by simp) n5027_0_0t7
private theorem n5027_0_0j8 : SpanFeatureComponent (atomOwner ⟨5027,by decide⟩) 128 (⟨453689657,707788800,by decide,by decide⟩ : ℚ) (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5027_0_0v (by simp) n5027_0_0t8
private theorem n5027_0_0j9 : SpanFeatureComponent (atomOwner ⟨5027,by decide⟩) 128 (⟨453689657,707788800,by decide,by decide⟩ : ℚ) (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5027_0_0v (by simp) n5027_0_0t9
private theorem n5027_0_0j4 : SpanFeatureComponent (atomOwner ⟨5027,by decide⟩) 128 (⟨453689657,707788800,by decide,by decide⟩ : ℚ) (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5027_valid endpointValue5028_valid endpointPass5027_4
private theorem n5027_0_0j10 : SpanFeatureComponent (atomOwner ⟨5027,by decide⟩) 128 (⟨453689657,707788800,by decide,by decide⟩ : ℚ) (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5027_valid endpointValue5028_valid endpointPass5027_10
theorem atomReplay5027 : Numerics.SpanFeatureBounds (atomOwner ⟨5027,by decide⟩) (atomSpan ⟨5027,by decide⟩) (atomLeft ⟨5027,by decide⟩) (atomRight ⟨5027,by decide⟩) := by
  have hs : atomSpan ⟨5027,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5027,by decide⟩ = (⟨453689657,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5027,by decide⟩ = (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5027_0_0j0
  · exact n5027_0_0j1
  · exact n5027_0_0j2
  · exact n5027_0_0j3
  · exact n5027_0_0j4
  · exact n5027_0_0j5
  · exact n5027_0_0j6
  · exact n5027_0_0j7
  · exact n5027_0_0j8
  · exact n5027_0_0j9
  · exact n5027_0_0j10
private theorem n5028_0_0j0 : SpanFeatureComponent (atomOwner ⟨5028,by decide⟩) 128 (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) (⟨134429923,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5028_0_0v (by simp) n5028_0_0t0
private theorem n5028_0_0j1 : SpanFeatureComponent (atomOwner ⟨5028,by decide⟩) 128 (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) (⟨134429923,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5028_0_0v (by simp) n5028_0_0t1
private theorem n5028_0_0j2 : SpanFeatureComponent (atomOwner ⟨5028,by decide⟩) 128 (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) (⟨134429923,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5028_0_0v (by simp) n5028_0_0t2
private theorem n5028_0_0j3 : SpanFeatureComponent (atomOwner ⟨5028,by decide⟩) 128 (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) (⟨134429923,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5028_0_0v (by simp) n5028_0_0t3
private theorem n5028_0_0j5 : SpanFeatureComponent (atomOwner ⟨5028,by decide⟩) 128 (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) (⟨134429923,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5028_0_0v (by simp) n5028_0_0t5
private theorem n5028_0_0j6 : SpanFeatureComponent (atomOwner ⟨5028,by decide⟩) 128 (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) (⟨134429923,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5028_0_0v (fun _ => activeSpan128) n5028_0_0t6
private theorem n5028_0_0j7 : SpanFeatureComponent (atomOwner ⟨5028,by decide⟩) 128 (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) (⟨134429923,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5028_0_0v (by simp) n5028_0_0t7
private theorem n5028_0_0j8 : SpanFeatureComponent (atomOwner ⟨5028,by decide⟩) 128 (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) (⟨134429923,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5028_0_0v (by simp) n5028_0_0t8
private theorem n5028_0_0j9 : SpanFeatureComponent (atomOwner ⟨5028,by decide⟩) 128 (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) (⟨134429923,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5028_0_0v (by simp) n5028_0_0t9
private theorem n5028_0_0j4 : SpanFeatureComponent (atomOwner ⟨5028,by decide⟩) 128 (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) (⟨134429923,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5028_valid endpointValue5029_valid endpointPass5028_4
private theorem n5028_0_0j10 : SpanFeatureComponent (atomOwner ⟨5028,by decide⟩) 128 (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) (⟨134429923,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5028_valid endpointValue5029_valid endpointPass5028_10
theorem atomReplay5028 : Numerics.SpanFeatureBounds (atomOwner ⟨5028,by decide⟩) (atomSpan ⟨5028,by decide⟩) (atomLeft ⟨5028,by decide⟩) (atomRight ⟨5028,by decide⟩) := by
  have hs : atomSpan ⟨5028,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5028,by decide⟩ = (⟨29036500219,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5028,by decide⟩ = (⟨134429923,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5028_0_0j0
  · exact n5028_0_0j1
  · exact n5028_0_0j2
  · exact n5028_0_0j3
  · exact n5028_0_0j4
  · exact n5028_0_0j5
  · exact n5028_0_0j6
  · exact n5028_0_0j7
  · exact n5028_0_0j8
  · exact n5028_0_0j9
  · exact n5028_0_0j10
private theorem n5029_0_0j0 : SpanFeatureComponent (atomOwner ⟨5029,by decide⟩) 128 (⟨134429923,209715200,by decide,by decide⟩ : ℚ) (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5029_0_0v (by simp) n5029_0_0t0
private theorem n5029_0_0j1 : SpanFeatureComponent (atomOwner ⟨5029,by decide⟩) 128 (⟨134429923,209715200,by decide,by decide⟩ : ℚ) (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5029_0_0v (by simp) n5029_0_0t1
private theorem n5029_0_0j2 : SpanFeatureComponent (atomOwner ⟨5029,by decide⟩) 128 (⟨134429923,209715200,by decide,by decide⟩ : ℚ) (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5029_0_0v (by simp) n5029_0_0t2
private theorem n5029_0_0j3 : SpanFeatureComponent (atomOwner ⟨5029,by decide⟩) 128 (⟨134429923,209715200,by decide,by decide⟩ : ℚ) (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5029_0_0v (by simp) n5029_0_0t3
private theorem n5029_0_0j5 : SpanFeatureComponent (atomOwner ⟨5029,by decide⟩) 128 (⟨134429923,209715200,by decide,by decide⟩ : ℚ) (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5029_0_0v (by simp) n5029_0_0t5
private theorem n5029_0_0j6 : SpanFeatureComponent (atomOwner ⟨5029,by decide⟩) 128 (⟨134429923,209715200,by decide,by decide⟩ : ℚ) (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5029_0_0v (fun _ => activeSpan128) n5029_0_0t6
private theorem n5029_0_0j7 : SpanFeatureComponent (atomOwner ⟨5029,by decide⟩) 128 (⟨134429923,209715200,by decide,by decide⟩ : ℚ) (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5029_0_0v (by simp) n5029_0_0t7
private theorem n5029_0_0j8 : SpanFeatureComponent (atomOwner ⟨5029,by decide⟩) 128 (⟨134429923,209715200,by decide,by decide⟩ : ℚ) (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5029_0_0v (by simp) n5029_0_0t8
private theorem n5029_0_0j9 : SpanFeatureComponent (atomOwner ⟨5029,by decide⟩) 128 (⟨134429923,209715200,by decide,by decide⟩ : ℚ) (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5029_0_0v (by simp) n5029_0_0t9
private theorem n5029_0_0j4 : SpanFeatureComponent (atomOwner ⟨5029,by decide⟩) 128 (⟨134429923,209715200,by decide,by decide⟩ : ℚ) (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5029_valid endpointValue5030_valid endpointPass5029_4
private theorem n5029_0_0j10 : SpanFeatureComponent (atomOwner ⟨5029,by decide⟩) 128 (⟨134429923,209715200,by decide,by decide⟩ : ℚ) (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5029_valid endpointValue5030_valid endpointPass5029_10
theorem atomReplay5029 : Numerics.SpanFeatureBounds (atomOwner ⟨5029,by decide⟩) (atomSpan ⟨5029,by decide⟩) (atomLeft ⟨5029,by decide⟩) (atomRight ⟨5029,by decide⟩) := by
  have hs : atomSpan ⟨5029,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5029,by decide⟩ = (⟨134429923,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5029,by decide⟩ = (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5029_0_0j0
  · exact n5029_0_0j1
  · exact n5029_0_0j2
  · exact n5029_0_0j3
  · exact n5029_0_0j4
  · exact n5029_0_0j5
  · exact n5029_0_0j6
  · exact n5029_0_0j7
  · exact n5029_0_0j8
  · exact n5029_0_0j9
  · exact n5029_0_0j10
private theorem n5030_0_0j0 : SpanFeatureComponent (atomOwner ⟨5030,by decide⟩) 128 (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) (⟨886157,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5030_0_0v (by simp) n5030_0_0t0
private theorem n5030_0_0j1 : SpanFeatureComponent (atomOwner ⟨5030,by decide⟩) 128 (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) (⟨886157,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5030_0_0v (by simp) n5030_0_0t1
private theorem n5030_0_0j2 : SpanFeatureComponent (atomOwner ⟨5030,by decide⟩) 128 (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) (⟨886157,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5030_0_0v (by simp) n5030_0_0t2
private theorem n5030_0_0j3 : SpanFeatureComponent (atomOwner ⟨5030,by decide⟩) 128 (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) (⟨886157,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5030_0_0v (by simp) n5030_0_0t3
private theorem n5030_0_0j5 : SpanFeatureComponent (atomOwner ⟨5030,by decide⟩) 128 (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) (⟨886157,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5030_0_0v (by simp) n5030_0_0t5
private theorem n5030_0_0j6 : SpanFeatureComponent (atomOwner ⟨5030,by decide⟩) 128 (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) (⟨886157,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5030_0_0v (fun _ => activeSpan128) n5030_0_0t6
private theorem n5030_0_0j7 : SpanFeatureComponent (atomOwner ⟨5030,by decide⟩) 128 (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) (⟨886157,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5030_0_0v (by simp) n5030_0_0t7
private theorem n5030_0_0j8 : SpanFeatureComponent (atomOwner ⟨5030,by decide⟩) 128 (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) (⟨886157,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5030_0_0v (by simp) n5030_0_0t8
private theorem n5030_0_0j9 : SpanFeatureComponent (atomOwner ⟨5030,by decide⟩) 128 (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) (⟨886157,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5030_0_0v (by simp) n5030_0_0t9
private theorem n5030_0_0j4 : SpanFeatureComponent (atomOwner ⟨5030,by decide⟩) 128 (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) (⟨886157,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5030_valid endpointValue5031_valid endpointPass5030_4
private theorem n5030_0_0j10 : SpanFeatureComponent (atomOwner ⟨5030,by decide⟩) 128 (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) (⟨886157,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5030_valid endpointValue5031_valid endpointPass5030_10
theorem atomReplay5030 : Numerics.SpanFeatureBounds (atomOwner ⟨5030,by decide⟩) (atomSpan ⟨5030,by decide⟩) (atomLeft ⟨5030,by decide⟩) (atomRight ⟨5030,by decide⟩) := by
  have hs : atomSpan ⟨5030,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5030,by decide⟩ = (⟨29037227489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5030,by decide⟩ = (⟨886157,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5030_0_0j0
  · exact n5030_0_0j1
  · exact n5030_0_0j2
  · exact n5030_0_0j3
  · exact n5030_0_0j4
  · exact n5030_0_0j5
  · exact n5030_0_0j6
  · exact n5030_0_0j7
  · exact n5030_0_0j8
  · exact n5030_0_0j9
  · exact n5030_0_0j10
private theorem n5031_0_0j0 : SpanFeatureComponent (atomOwner ⟨5031,by decide⟩) 128 (⟨886157,1382400,by decide,by decide⟩ : ℚ) (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5031_0_0v (by simp) n5031_0_0t0
private theorem n5031_0_0j1 : SpanFeatureComponent (atomOwner ⟨5031,by decide⟩) 128 (⟨886157,1382400,by decide,by decide⟩ : ℚ) (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5031_0_0v (by simp) n5031_0_0t1
private theorem n5031_0_0j2 : SpanFeatureComponent (atomOwner ⟨5031,by decide⟩) 128 (⟨886157,1382400,by decide,by decide⟩ : ℚ) (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5031_0_0v (by simp) n5031_0_0t2
private theorem n5031_0_0j3 : SpanFeatureComponent (atomOwner ⟨5031,by decide⟩) 128 (⟨886157,1382400,by decide,by decide⟩ : ℚ) (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5031_0_0v (by simp) n5031_0_0t3
private theorem n5031_0_0j5 : SpanFeatureComponent (atomOwner ⟨5031,by decide⟩) 128 (⟨886157,1382400,by decide,by decide⟩ : ℚ) (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5031_0_0v (by simp) n5031_0_0t5
private theorem n5031_0_0j6 : SpanFeatureComponent (atomOwner ⟨5031,by decide⟩) 128 (⟨886157,1382400,by decide,by decide⟩ : ℚ) (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5031_0_0v (fun _ => activeSpan128) n5031_0_0t6
private theorem n5031_0_0j7 : SpanFeatureComponent (atomOwner ⟨5031,by decide⟩) 128 (⟨886157,1382400,by decide,by decide⟩ : ℚ) (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5031_0_0v (by simp) n5031_0_0t7
private theorem n5031_0_0j8 : SpanFeatureComponent (atomOwner ⟨5031,by decide⟩) 128 (⟨886157,1382400,by decide,by decide⟩ : ℚ) (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5031_0_0v (by simp) n5031_0_0t8
private theorem n5031_0_0j9 : SpanFeatureComponent (atomOwner ⟨5031,by decide⟩) 128 (⟨886157,1382400,by decide,by decide⟩ : ℚ) (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5031_0_0v (by simp) n5031_0_0t9
private theorem n5031_0_0j4 : SpanFeatureComponent (atomOwner ⟨5031,by decide⟩) 128 (⟨886157,1382400,by decide,by decide⟩ : ℚ) (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5031_valid endpointValue5032_valid endpointPass5031_4
private theorem n5031_0_0j10 : SpanFeatureComponent (atomOwner ⟨5031,by decide⟩) 128 (⟨886157,1382400,by decide,by decide⟩ : ℚ) (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5031_valid endpointValue5032_valid endpointPass5031_10
theorem atomReplay5031 : Numerics.SpanFeatureBounds (atomOwner ⟨5031,by decide⟩) (atomSpan ⟨5031,by decide⟩) (atomLeft ⟨5031,by decide⟩) (atomRight ⟨5031,by decide⟩) := by
  have hs : atomSpan ⟨5031,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5031,by decide⟩ = (⟨886157,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5031,by decide⟩ = (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5031_0_0j0
  · exact n5031_0_0j1
  · exact n5031_0_0j2
  · exact n5031_0_0j3
  · exact n5031_0_0j4
  · exact n5031_0_0j5
  · exact n5031_0_0j6
  · exact n5031_0_0j7
  · exact n5031_0_0j8
  · exact n5031_0_0j9
  · exact n5031_0_0j10
private theorem n5032_0_0j0 : SpanFeatureComponent (atomOwner ⟨5032,by decide⟩) 128 (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5032_0_0v (by simp) n5032_0_0t0
private theorem n5032_0_0j1 : SpanFeatureComponent (atomOwner ⟨5032,by decide⟩) 128 (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5032_0_0v (by simp) n5032_0_0t1
private theorem n5032_0_0j2 : SpanFeatureComponent (atomOwner ⟨5032,by decide⟩) 128 (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5032_0_0v (by simp) n5032_0_0t2
private theorem n5032_0_0j3 : SpanFeatureComponent (atomOwner ⟨5032,by decide⟩) 128 (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5032_0_0v (by simp) n5032_0_0t3
private theorem n5032_0_0j5 : SpanFeatureComponent (atomOwner ⟨5032,by decide⟩) 128 (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5032_0_0v (by simp) n5032_0_0t5
private theorem n5032_0_0j6 : SpanFeatureComponent (atomOwner ⟨5032,by decide⟩) 128 (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5032_0_0v (fun _ => activeSpan128) n5032_0_0t6
private theorem n5032_0_0j7 : SpanFeatureComponent (atomOwner ⟨5032,by decide⟩) 128 (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5032_0_0v (by simp) n5032_0_0t7
private theorem n5032_0_0j8 : SpanFeatureComponent (atomOwner ⟨5032,by decide⟩) 128 (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5032_0_0v (by simp) n5032_0_0t8
private theorem n5032_0_0j9 : SpanFeatureComponent (atomOwner ⟨5032,by decide⟩) 128 (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5032_0_0v (by simp) n5032_0_0t9
private theorem n5032_0_0j4 : SpanFeatureComponent (atomOwner ⟨5032,by decide⟩) 128 (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5032_valid endpointValue5033_valid endpointPass5032_4
private theorem n5032_0_0j10 : SpanFeatureComponent (atomOwner ⟨5032,by decide⟩) 128 (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5032_valid endpointValue5033_valid endpointPass5032_10
theorem atomReplay5032 : Numerics.SpanFeatureBounds (atomOwner ⟨5032,by decide⟩) (atomSpan ⟨5032,by decide⟩) (atomLeft ⟨5032,by decide⟩) (atomRight ⟨5032,by decide⟩) := by
  have hs : atomSpan ⟨5032,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5032,by decide⟩ = (⟨1075479949,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5032,by decide⟩ = (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5032_0_0j0
  · exact n5032_0_0j1
  · exact n5032_0_0j2
  · exact n5032_0_0j3
  · exact n5032_0_0j4
  · exact n5032_0_0j5
  · exact n5032_0_0j6
  · exact n5032_0_0j7
  · exact n5032_0_0j8
  · exact n5032_0_0j9
  · exact n5032_0_0j10
private theorem n5033_0_0j0 : SpanFeatureComponent (atomOwner ⟨5033,by decide⟩) 128 (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5033_0_0v (by simp) n5033_0_0t0
private theorem n5033_0_0j1 : SpanFeatureComponent (atomOwner ⟨5033,by decide⟩) 128 (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5033_0_0v (by simp) n5033_0_0t1
private theorem n5033_0_0j2 : SpanFeatureComponent (atomOwner ⟨5033,by decide⟩) 128 (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5033_0_0v (by simp) n5033_0_0t2
private theorem n5033_0_0j3 : SpanFeatureComponent (atomOwner ⟨5033,by decide⟩) 128 (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5033_0_0v (by simp) n5033_0_0t3
private theorem n5033_0_0j5 : SpanFeatureComponent (atomOwner ⟨5033,by decide⟩) 128 (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5033_0_0v (by simp) n5033_0_0t5
private theorem n5033_0_0j6 : SpanFeatureComponent (atomOwner ⟨5033,by decide⟩) 128 (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5033_0_0v (fun _ => activeSpan128) n5033_0_0t6
private theorem n5033_0_0j7 : SpanFeatureComponent (atomOwner ⟨5033,by decide⟩) 128 (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5033_0_0v (by simp) n5033_0_0t7
private theorem n5033_0_0j8 : SpanFeatureComponent (atomOwner ⟨5033,by decide⟩) 128 (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5033_0_0v (by simp) n5033_0_0t8
private theorem n5033_0_0j9 : SpanFeatureComponent (atomOwner ⟨5033,by decide⟩) 128 (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5033_0_0v (by simp) n5033_0_0t9
private theorem n5033_0_0j4 : SpanFeatureComponent (atomOwner ⟨5033,by decide⟩) 128 (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5033_valid endpointValue5034_valid endpointPass5033_4
private theorem n5033_0_0j10 : SpanFeatureComponent (atomOwner ⟨5033,by decide⟩) 128 (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5033_valid endpointValue5034_valid endpointPass5033_10
theorem atomReplay5033 : Numerics.SpanFeatureBounds (atomOwner ⟨5033,by decide⟩) (atomSpan ⟨5033,by decide⟩) (atomLeft ⟨5033,by decide⟩) (atomRight ⟨5033,by decide⟩) := by
  have hs : atomSpan ⟨5033,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5033,by decide⟩ = (⟨3629790703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5033,by decide⟩ = (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5033_0_0j0
  · exact n5033_0_0j1
  · exact n5033_0_0j2
  · exact n5033_0_0j3
  · exact n5033_0_0j4
  · exact n5033_0_0j5
  · exact n5033_0_0j6
  · exact n5033_0_0j7
  · exact n5033_0_0j8
  · exact n5033_0_0j9
  · exact n5033_0_0j10
private theorem n5034_0_0j0 : SpanFeatureComponent (atomOwner ⟨5034,by decide⟩) 128 (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) (⟨16805013,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5034_0_0v (by simp) n5034_0_0t0
private theorem n5034_0_0j1 : SpanFeatureComponent (atomOwner ⟨5034,by decide⟩) 128 (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) (⟨16805013,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5034_0_0v (by simp) n5034_0_0t1
private theorem n5034_0_0j2 : SpanFeatureComponent (atomOwner ⟨5034,by decide⟩) 128 (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) (⟨16805013,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5034_0_0v (by simp) n5034_0_0t2
private theorem n5034_0_0j3 : SpanFeatureComponent (atomOwner ⟨5034,by decide⟩) 128 (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) (⟨16805013,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5034_0_0v (by simp) n5034_0_0t3
private theorem n5034_0_0j5 : SpanFeatureComponent (atomOwner ⟨5034,by decide⟩) 128 (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) (⟨16805013,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5034_0_0v (by simp) n5034_0_0t5
private theorem n5034_0_0j6 : SpanFeatureComponent (atomOwner ⟨5034,by decide⟩) 128 (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) (⟨16805013,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5034_0_0v (fun _ => activeSpan128) n5034_0_0t6
private theorem n5034_0_0j7 : SpanFeatureComponent (atomOwner ⟨5034,by decide⟩) 128 (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) (⟨16805013,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5034_0_0v (by simp) n5034_0_0t7
private theorem n5034_0_0j8 : SpanFeatureComponent (atomOwner ⟨5034,by decide⟩) 128 (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) (⟨16805013,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5034_0_0v (by simp) n5034_0_0t8
private theorem n5034_0_0j9 : SpanFeatureComponent (atomOwner ⟨5034,by decide⟩) 128 (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) (⟨16805013,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5034_0_0v (by simp) n5034_0_0t9
private theorem n5034_0_0j4 : SpanFeatureComponent (atomOwner ⟨5034,by decide⟩) 128 (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) (⟨16805013,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5034_valid endpointValue5035_valid endpointPass5034_4
private theorem n5034_0_0j10 : SpanFeatureComponent (atomOwner ⟨5034,by decide⟩) 128 (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) (⟨16805013,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5034_valid endpointValue5035_valid endpointPass5034_10
theorem atomReplay5034 : Numerics.SpanFeatureBounds (atomOwner ⟨5034,by decide⟩) (atomSpan ⟨5034,by decide⟩) (atomLeft ⟨5034,by decide⟩) (atomRight ⟨5034,by decide⟩) := by
  have hs : atomSpan ⟨5034,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5034,by decide⟩ = (⟨29038693573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5034,by decide⟩ = (⟨16805013,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5034_0_0j0
  · exact n5034_0_0j1
  · exact n5034_0_0j2
  · exact n5034_0_0j3
  · exact n5034_0_0j4
  · exact n5034_0_0j5
  · exact n5034_0_0j6
  · exact n5034_0_0j7
  · exact n5034_0_0j8
  · exact n5034_0_0j9
  · exact n5034_0_0j10
private theorem n5035_0_0j0 : SpanFeatureComponent (atomOwner ⟨5035,by decide⟩) 128 (⟨16805013,26214400,by decide,by decide⟩ : ℚ) (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5035_0_0v (by simp) n5035_0_0t0
private theorem n5035_0_0j1 : SpanFeatureComponent (atomOwner ⟨5035,by decide⟩) 128 (⟨16805013,26214400,by decide,by decide⟩ : ℚ) (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5035_0_0v (by simp) n5035_0_0t1
private theorem n5035_0_0j2 : SpanFeatureComponent (atomOwner ⟨5035,by decide⟩) 128 (⟨16805013,26214400,by decide,by decide⟩ : ℚ) (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5035_0_0v (by simp) n5035_0_0t2
private theorem n5035_0_0j3 : SpanFeatureComponent (atomOwner ⟨5035,by decide⟩) 128 (⟨16805013,26214400,by decide,by decide⟩ : ℚ) (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5035_0_0v (by simp) n5035_0_0t3
private theorem n5035_0_0j5 : SpanFeatureComponent (atomOwner ⟨5035,by decide⟩) 128 (⟨16805013,26214400,by decide,by decide⟩ : ℚ) (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5035_0_0v (by simp) n5035_0_0t5
private theorem n5035_0_0j6 : SpanFeatureComponent (atomOwner ⟨5035,by decide⟩) 128 (⟨16805013,26214400,by decide,by decide⟩ : ℚ) (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5035_0_0v (fun _ => activeSpan128) n5035_0_0t6
private theorem n5035_0_0j7 : SpanFeatureComponent (atomOwner ⟨5035,by decide⟩) 128 (⟨16805013,26214400,by decide,by decide⟩ : ℚ) (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5035_0_0v (by simp) n5035_0_0t7
private theorem n5035_0_0j8 : SpanFeatureComponent (atomOwner ⟨5035,by decide⟩) 128 (⟨16805013,26214400,by decide,by decide⟩ : ℚ) (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5035_0_0v (by simp) n5035_0_0t8
private theorem n5035_0_0j9 : SpanFeatureComponent (atomOwner ⟨5035,by decide⟩) 128 (⟨16805013,26214400,by decide,by decide⟩ : ℚ) (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5035_0_0v (by simp) n5035_0_0t9
private theorem n5035_0_0j4 : SpanFeatureComponent (atomOwner ⟨5035,by decide⟩) 128 (⟨16805013,26214400,by decide,by decide⟩ : ℚ) (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5035_valid endpointValue5036_valid endpointPass5035_4
private theorem n5035_0_0j10 : SpanFeatureComponent (atomOwner ⟨5035,by decide⟩) 128 (⟨16805013,26214400,by decide,by decide⟩ : ℚ) (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5035_valid endpointValue5036_valid endpointPass5035_10
theorem atomReplay5035 : Numerics.SpanFeatureBounds (atomOwner ⟨5035,by decide⟩) (atomSpan ⟨5035,by decide⟩) (atomLeft ⟨5035,by decide⟩) (atomRight ⟨5035,by decide⟩) := by
  have hs : atomSpan ⟨5035,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5035,by decide⟩ = (⟨16805013,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5035,by decide⟩ = (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5035_0_0j0
  · exact n5035_0_0j1
  · exact n5035_0_0j2
  · exact n5035_0_0j3
  · exact n5035_0_0j4
  · exact n5035_0_0j5
  · exact n5035_0_0j6
  · exact n5035_0_0j7
  · exact n5035_0_0j8
  · exact n5035_0_0j9
  · exact n5035_0_0j10
private theorem n5036_0_0j0 : SpanFeatureComponent (atomOwner ⟨5036,by decide⟩) 128 (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5036_0_0v (by simp) n5036_0_0t0
private theorem n5036_0_0j1 : SpanFeatureComponent (atomOwner ⟨5036,by decide⟩) 128 (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5036_0_0v (by simp) n5036_0_0t1
private theorem n5036_0_0j2 : SpanFeatureComponent (atomOwner ⟨5036,by decide⟩) 128 (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5036_0_0v (by simp) n5036_0_0t2
private theorem n5036_0_0j3 : SpanFeatureComponent (atomOwner ⟨5036,by decide⟩) 128 (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5036_0_0v (by simp) n5036_0_0t3
private theorem n5036_0_0j5 : SpanFeatureComponent (atomOwner ⟨5036,by decide⟩) 128 (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5036_0_0v (by simp) n5036_0_0t5
private theorem n5036_0_0j6 : SpanFeatureComponent (atomOwner ⟨5036,by decide⟩) 128 (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5036_0_0v (fun _ => activeSpan128) n5036_0_0t6
private theorem n5036_0_0j7 : SpanFeatureComponent (atomOwner ⟨5036,by decide⟩) 128 (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5036_0_0v (by simp) n5036_0_0t7
private theorem n5036_0_0j8 : SpanFeatureComponent (atomOwner ⟨5036,by decide⟩) 128 (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5036_0_0v (by simp) n5036_0_0t8
private theorem n5036_0_0j9 : SpanFeatureComponent (atomOwner ⟨5036,by decide⟩) 128 (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5036_0_0v (by simp) n5036_0_0t9
private theorem n5036_0_0j4 : SpanFeatureComponent (atomOwner ⟨5036,by decide⟩) 128 (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5036_valid endpointValue5037_valid endpointPass5036_4
private theorem n5036_0_0j10 : SpanFeatureComponent (atomOwner ⟨5036,by decide⟩) 128 (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5036_valid endpointValue5037_valid endpointPass5036_10
theorem atomReplay5036 : Numerics.SpanFeatureBounds (atomOwner ⟨5036,by decide⟩) (atomSpan ⟨5036,by decide⟩) (atomLeft ⟨5036,by decide⟩) (atomRight ⟨5036,by decide⟩) := by
  have hs : atomSpan ⟨5036,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5036,by decide⟩ = (⟨29039432291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5036,by decide⟩ = (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5036_0_0j0
  · exact n5036_0_0j1
  · exact n5036_0_0j2
  · exact n5036_0_0j3
  · exact n5036_0_0j4
  · exact n5036_0_0j5
  · exact n5036_0_0j6
  · exact n5036_0_0j7
  · exact n5036_0_0j8
  · exact n5036_0_0j9
  · exact n5036_0_0j10
private theorem n5037_0_0j0 : SpanFeatureComponent (atomOwner ⟨5037,by decide⟩) 128 (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5037_0_0v (by simp) n5037_0_0t0
private theorem n5037_0_0j1 : SpanFeatureComponent (atomOwner ⟨5037,by decide⟩) 128 (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5037_0_0v (by simp) n5037_0_0t1
private theorem n5037_0_0j2 : SpanFeatureComponent (atomOwner ⟨5037,by decide⟩) 128 (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5037_0_0v (by simp) n5037_0_0t2
private theorem n5037_0_0j3 : SpanFeatureComponent (atomOwner ⟨5037,by decide⟩) 128 (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5037_0_0v (by simp) n5037_0_0t3
private theorem n5037_0_0j5 : SpanFeatureComponent (atomOwner ⟨5037,by decide⟩) 128 (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5037_0_0v (by simp) n5037_0_0t5
private theorem n5037_0_0j6 : SpanFeatureComponent (atomOwner ⟨5037,by decide⟩) 128 (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5037_0_0v (fun _ => activeSpan128) n5037_0_0t6
private theorem n5037_0_0j7 : SpanFeatureComponent (atomOwner ⟨5037,by decide⟩) 128 (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5037_0_0v (by simp) n5037_0_0t7
private theorem n5037_0_0j8 : SpanFeatureComponent (atomOwner ⟨5037,by decide⟩) 128 (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5037_0_0v (by simp) n5037_0_0t8
private theorem n5037_0_0j9 : SpanFeatureComponent (atomOwner ⟨5037,by decide⟩) 128 (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5037_0_0v (by simp) n5037_0_0t9
private theorem n5037_0_0j4 : SpanFeatureComponent (atomOwner ⟨5037,by decide⟩) 128 (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5037_valid endpointValue5038_valid endpointPass5037_4
private theorem n5037_0_0j10 : SpanFeatureComponent (atomOwner ⟨5037,by decide⟩) 128 (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5037_valid endpointValue5038_valid endpointPass5037_10
theorem atomReplay5037 : Numerics.SpanFeatureBounds (atomOwner ⟨5037,by decide⟩) (atomSpan ⟨5037,by decide⟩) (atomLeft ⟨5037,by decide⟩) (atomRight ⟨5037,by decide⟩) := by
  have hs : atomSpan ⟨5037,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5037,by decide⟩ = (⟨3629975381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5037,by decide⟩ = (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5037_0_0j0
  · exact n5037_0_0j1
  · exact n5037_0_0j2
  · exact n5037_0_0j3
  · exact n5037_0_0j4
  · exact n5037_0_0j5
  · exact n5037_0_0j6
  · exact n5037_0_0j7
  · exact n5037_0_0j8
  · exact n5037_0_0j9
  · exact n5037_0_0j10
private theorem n5038_0_0j0 : SpanFeatureComponent (atomOwner ⟨5038,by decide⟩) 128 (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) (⟨56719819,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5038_0_0v (by simp) n5038_0_0t0
private theorem n5038_0_0j1 : SpanFeatureComponent (atomOwner ⟨5038,by decide⟩) 128 (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) (⟨56719819,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5038_0_0v (by simp) n5038_0_0t1
private theorem n5038_0_0j2 : SpanFeatureComponent (atomOwner ⟨5038,by decide⟩) 128 (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) (⟨56719819,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5038_0_0v (by simp) n5038_0_0t2
private theorem n5038_0_0j3 : SpanFeatureComponent (atomOwner ⟨5038,by decide⟩) 128 (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) (⟨56719819,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5038_0_0v (by simp) n5038_0_0t3
private theorem n5038_0_0j5 : SpanFeatureComponent (atomOwner ⟨5038,by decide⟩) 128 (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) (⟨56719819,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5038_0_0v (by simp) n5038_0_0t5
private theorem n5038_0_0j6 : SpanFeatureComponent (atomOwner ⟨5038,by decide⟩) 128 (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) (⟨56719819,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5038_0_0v (fun _ => activeSpan128) n5038_0_0t6
private theorem n5038_0_0j7 : SpanFeatureComponent (atomOwner ⟨5038,by decide⟩) 128 (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) (⟨56719819,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5038_0_0v (by simp) n5038_0_0t7
private theorem n5038_0_0j8 : SpanFeatureComponent (atomOwner ⟨5038,by decide⟩) 128 (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) (⟨56719819,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5038_0_0v (by simp) n5038_0_0t8
private theorem n5038_0_0j9 : SpanFeatureComponent (atomOwner ⟨5038,by decide⟩) 128 (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) (⟨56719819,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5038_0_0v (by simp) n5038_0_0t9
private theorem n5038_0_0j4 : SpanFeatureComponent (atomOwner ⟨5038,by decide⟩) 128 (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) (⟨56719819,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5038_valid endpointValue5039_valid endpointPass5038_4
private theorem n5038_0_0j10 : SpanFeatureComponent (atomOwner ⟨5038,by decide⟩) 128 (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) (⟨56719819,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5038_valid endpointValue5039_valid endpointPass5038_10
theorem atomReplay5038 : Numerics.SpanFeatureBounds (atomOwner ⟨5038,by decide⟩) (atomSpan ⟨5038,by decide⟩) (atomLeft ⟨5038,by decide⟩) (atomRight ⟨5038,by decide⟩) := by
  have hs : atomSpan ⟨5038,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5038,by decide⟩ = (⟨1075562027,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5038,by decide⟩ = (⟨56719819,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5038_0_0j0
  · exact n5038_0_0j1
  · exact n5038_0_0j2
  · exact n5038_0_0j3
  · exact n5038_0_0j4
  · exact n5038_0_0j5
  · exact n5038_0_0j6
  · exact n5038_0_0j7
  · exact n5038_0_0j8
  · exact n5038_0_0j9
  · exact n5038_0_0j10
private theorem n5039_0_0j0 : SpanFeatureComponent (atomOwner ⟨5039,by decide⟩) 128 (⟨56719819,88473600,by decide,by decide⟩ : ℚ) (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5039_0_0v (by simp) n5039_0_0t0
private theorem n5039_0_0j1 : SpanFeatureComponent (atomOwner ⟨5039,by decide⟩) 128 (⟨56719819,88473600,by decide,by decide⟩ : ℚ) (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5039_0_0v (by simp) n5039_0_0t1
private theorem n5039_0_0j2 : SpanFeatureComponent (atomOwner ⟨5039,by decide⟩) 128 (⟨56719819,88473600,by decide,by decide⟩ : ℚ) (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5039_0_0v (by simp) n5039_0_0t2
private theorem n5039_0_0j3 : SpanFeatureComponent (atomOwner ⟨5039,by decide⟩) 128 (⟨56719819,88473600,by decide,by decide⟩ : ℚ) (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5039_0_0v (by simp) n5039_0_0t3
private theorem n5039_0_0j5 : SpanFeatureComponent (atomOwner ⟨5039,by decide⟩) 128 (⟨56719819,88473600,by decide,by decide⟩ : ℚ) (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5039_0_0v (by simp) n5039_0_0t5
private theorem n5039_0_0j6 : SpanFeatureComponent (atomOwner ⟨5039,by decide⟩) 128 (⟨56719819,88473600,by decide,by decide⟩ : ℚ) (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5039_0_0v (fun _ => activeSpan128) n5039_0_0t6
private theorem n5039_0_0j7 : SpanFeatureComponent (atomOwner ⟨5039,by decide⟩) 128 (⟨56719819,88473600,by decide,by decide⟩ : ℚ) (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5039_0_0v (by simp) n5039_0_0t7
private theorem n5039_0_0j8 : SpanFeatureComponent (atomOwner ⟨5039,by decide⟩) 128 (⟨56719819,88473600,by decide,by decide⟩ : ℚ) (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5039_0_0v (by simp) n5039_0_0t8
private theorem n5039_0_0j9 : SpanFeatureComponent (atomOwner ⟨5039,by decide⟩) 128 (⟨56719819,88473600,by decide,by decide⟩ : ℚ) (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5039_0_0v (by simp) n5039_0_0t9
private theorem n5039_0_0j4 : SpanFeatureComponent (atomOwner ⟨5039,by decide⟩) 128 (⟨56719819,88473600,by decide,by decide⟩ : ℚ) (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5039_valid endpointValue5040_valid endpointPass5039_4
private theorem n5039_0_0j10 : SpanFeatureComponent (atomOwner ⟨5039,by decide⟩) 128 (⟨56719819,88473600,by decide,by decide⟩ : ℚ) (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5039_valid endpointValue5040_valid endpointPass5039_10
theorem atomReplay5039 : Numerics.SpanFeatureBounds (atomOwner ⟨5039,by decide⟩) (atomSpan ⟨5039,by decide⟩) (atomLeft ⟨5039,by decide⟩) (atomRight ⟨5039,by decide⟩) := by
  have hs : atomSpan ⟨5039,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5039,by decide⟩ = (⟨56719819,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5039,by decide⟩ = (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5039_0_0j0
  · exact n5039_0_0j1
  · exact n5039_0_0j2
  · exact n5039_0_0j3
  · exact n5039_0_0j4
  · exact n5039_0_0j5
  · exact n5039_0_0j6
  · exact n5039_0_0j7
  · exact n5039_0_0j8
  · exact n5039_0_0j9
  · exact n5039_0_0j10
private theorem n5040_0_0j0 : SpanFeatureComponent (atomOwner ⟨5040,by decide⟩) 128 (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) (⟨134450441,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5040_0_0v (by simp) n5040_0_0t0
private theorem n5040_0_0j1 : SpanFeatureComponent (atomOwner ⟨5040,by decide⟩) 128 (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) (⟨134450441,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5040_0_0v (by simp) n5040_0_0t1
private theorem n5040_0_0j2 : SpanFeatureComponent (atomOwner ⟨5040,by decide⟩) 128 (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) (⟨134450441,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5040_0_0v (by simp) n5040_0_0t2
private theorem n5040_0_0j3 : SpanFeatureComponent (atomOwner ⟨5040,by decide⟩) 128 (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) (⟨134450441,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5040_0_0v (by simp) n5040_0_0t3
private theorem n5040_0_0j5 : SpanFeatureComponent (atomOwner ⟨5040,by decide⟩) 128 (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) (⟨134450441,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5040_0_0v (by simp) n5040_0_0t5
private theorem n5040_0_0j6 : SpanFeatureComponent (atomOwner ⟨5040,by decide⟩) 128 (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) (⟨134450441,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5040_0_0v (fun _ => activeSpan128) n5040_0_0t6
private theorem n5040_0_0j7 : SpanFeatureComponent (atomOwner ⟨5040,by decide⟩) 128 (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) (⟨134450441,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5040_0_0v (by simp) n5040_0_0t7
private theorem n5040_0_0j8 : SpanFeatureComponent (atomOwner ⟨5040,by decide⟩) 128 (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) (⟨134450441,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5040_0_0v (by simp) n5040_0_0t8
private theorem n5040_0_0j9 : SpanFeatureComponent (atomOwner ⟨5040,by decide⟩) 128 (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) (⟨134450441,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5040_0_0v (by simp) n5040_0_0t9
private theorem n5040_0_0j4 : SpanFeatureComponent (atomOwner ⟨5040,by decide⟩) 128 (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) (⟨134450441,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5040_valid endpointValue5041_valid endpointPass5040_4
private theorem n5040_0_0j10 : SpanFeatureComponent (atomOwner ⟨5040,by decide⟩) 128 (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) (⟨134450441,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5040_valid endpointValue5041_valid endpointPass5040_10
theorem atomReplay5040 : Numerics.SpanFeatureBounds (atomOwner ⟨5040,by decide⟩) (atomSpan ⟨5040,by decide⟩) (atomLeft ⟨5040,by decide⟩) (atomRight ⟨5040,by decide⟩) := by
  have hs : atomSpan ⟨5040,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5040,by decide⟩ = (⟨29040920839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5040,by decide⟩ = (⟨134450441,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5040_0_0j0
  · exact n5040_0_0j1
  · exact n5040_0_0j2
  · exact n5040_0_0j3
  · exact n5040_0_0j4
  · exact n5040_0_0j5
  · exact n5040_0_0j6
  · exact n5040_0_0j7
  · exact n5040_0_0j8
  · exact n5040_0_0j9
  · exact n5040_0_0j10
private theorem n5041_0_0j0 : SpanFeatureComponent (atomOwner ⟨5041,by decide⟩) 128 (⟨134450441,209715200,by decide,by decide⟩ : ℚ) (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5041_0_0v (by simp) n5041_0_0t0
private theorem n5041_0_0j1 : SpanFeatureComponent (atomOwner ⟨5041,by decide⟩) 128 (⟨134450441,209715200,by decide,by decide⟩ : ℚ) (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5041_0_0v (by simp) n5041_0_0t1
private theorem n5041_0_0j2 : SpanFeatureComponent (atomOwner ⟨5041,by decide⟩) 128 (⟨134450441,209715200,by decide,by decide⟩ : ℚ) (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5041_0_0v (by simp) n5041_0_0t2
private theorem n5041_0_0j3 : SpanFeatureComponent (atomOwner ⟨5041,by decide⟩) 128 (⟨134450441,209715200,by decide,by decide⟩ : ℚ) (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5041_0_0v (by simp) n5041_0_0t3
private theorem n5041_0_0j5 : SpanFeatureComponent (atomOwner ⟨5041,by decide⟩) 128 (⟨134450441,209715200,by decide,by decide⟩ : ℚ) (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5041_0_0v (by simp) n5041_0_0t5
private theorem n5041_0_0j6 : SpanFeatureComponent (atomOwner ⟨5041,by decide⟩) 128 (⟨134450441,209715200,by decide,by decide⟩ : ℚ) (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5041_0_0v (fun _ => activeSpan128) n5041_0_0t6
private theorem n5041_0_0j7 : SpanFeatureComponent (atomOwner ⟨5041,by decide⟩) 128 (⟨134450441,209715200,by decide,by decide⟩ : ℚ) (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5041_0_0v (by simp) n5041_0_0t7
private theorem n5041_0_0j8 : SpanFeatureComponent (atomOwner ⟨5041,by decide⟩) 128 (⟨134450441,209715200,by decide,by decide⟩ : ℚ) (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5041_0_0v (by simp) n5041_0_0t8
private theorem n5041_0_0j9 : SpanFeatureComponent (atomOwner ⟨5041,by decide⟩) 128 (⟨134450441,209715200,by decide,by decide⟩ : ℚ) (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5041_0_0v (by simp) n5041_0_0t9
private theorem n5041_0_0j4 : SpanFeatureComponent (atomOwner ⟨5041,by decide⟩) 128 (⟨134450441,209715200,by decide,by decide⟩ : ℚ) (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5041_valid endpointValue5042_valid endpointPass5041_4
private theorem n5041_0_0j10 : SpanFeatureComponent (atomOwner ⟨5041,by decide⟩) 128 (⟨134450441,209715200,by decide,by decide⟩ : ℚ) (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5041_valid endpointValue5042_valid endpointPass5041_10
theorem atomReplay5041 : Numerics.SpanFeatureBounds (atomOwner ⟨5041,by decide⟩) (atomSpan ⟨5041,by decide⟩) (atomLeft ⟨5041,by decide⟩) (atomRight ⟨5041,by decide⟩) := by
  have hs : atomSpan ⟨5041,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5041,by decide⟩ = (⟨134450441,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5041,by decide⟩ = (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5041_0_0j0
  · exact n5041_0_0j1
  · exact n5041_0_0j2
  · exact n5041_0_0j3
  · exact n5041_0_0j4
  · exact n5041_0_0j5
  · exact n5041_0_0j6
  · exact n5041_0_0j7
  · exact n5041_0_0j8
  · exact n5041_0_0j9
  · exact n5041_0_0j10
private theorem n5042_0_0j0 : SpanFeatureComponent (atomOwner ⟨5042,by decide⟩) 128 (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) (⟨453781981,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5042_0_0v (by simp) n5042_0_0t0
private theorem n5042_0_0j1 : SpanFeatureComponent (atomOwner ⟨5042,by decide⟩) 128 (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) (⟨453781981,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5042_0_0v (by simp) n5042_0_0t1
private theorem n5042_0_0j2 : SpanFeatureComponent (atomOwner ⟨5042,by decide⟩) 128 (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) (⟨453781981,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5042_0_0v (by simp) n5042_0_0t2
private theorem n5042_0_0j3 : SpanFeatureComponent (atomOwner ⟨5042,by decide⟩) 128 (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) (⟨453781981,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5042_0_0v (by simp) n5042_0_0t3
private theorem n5042_0_0j5 : SpanFeatureComponent (atomOwner ⟨5042,by decide⟩) 128 (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) (⟨453781981,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5042_0_0v (by simp) n5042_0_0t5
private theorem n5042_0_0j6 : SpanFeatureComponent (atomOwner ⟨5042,by decide⟩) 128 (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) (⟨453781981,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5042_0_0v (fun _ => activeSpan128) n5042_0_0t6
private theorem n5042_0_0j7 : SpanFeatureComponent (atomOwner ⟨5042,by decide⟩) 128 (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) (⟨453781981,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5042_0_0v (by simp) n5042_0_0t7
private theorem n5042_0_0j8 : SpanFeatureComponent (atomOwner ⟨5042,by decide⟩) 128 (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) (⟨453781981,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5042_0_0v (by simp) n5042_0_0t8
private theorem n5042_0_0j9 : SpanFeatureComponent (atomOwner ⟨5042,by decide⟩) 128 (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) (⟨453781981,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5042_0_0v (by simp) n5042_0_0t9
private theorem n5042_0_0j4 : SpanFeatureComponent (atomOwner ⟨5042,by decide⟩) 128 (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) (⟨453781981,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5042_valid endpointValue5043_valid endpointPass5042_4
private theorem n5042_0_0j10 : SpanFeatureComponent (atomOwner ⟨5042,by decide⟩) 128 (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) (⟨453781981,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5042_valid endpointValue5043_valid endpointPass5042_10
theorem atomReplay5042 : Numerics.SpanFeatureBounds (atomOwner ⟨5042,by decide⟩) (atomSpan ⟨5042,by decide⟩) (atomLeft ⟨5042,by decide⟩) (atomRight ⟨5042,by decide⟩) := by
  have hs : atomSpan ⟨5042,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5042,by decide⟩ = (⟨29041670573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5042,by decide⟩ = (⟨453781981,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5042_0_0j0
  · exact n5042_0_0j1
  · exact n5042_0_0j2
  · exact n5042_0_0j3
  · exact n5042_0_0j4
  · exact n5042_0_0j5
  · exact n5042_0_0j6
  · exact n5042_0_0j7
  · exact n5042_0_0j8
  · exact n5042_0_0j9
  · exact n5042_0_0j10
private theorem n5043_0_0j0 : SpanFeatureComponent (atomOwner ⟨5043,by decide⟩) 128 (⟨453781981,707788800,by decide,by decide⟩ : ℚ) (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5043_0_0v (by simp) n5043_0_0t0
private theorem n5043_0_0j1 : SpanFeatureComponent (atomOwner ⟨5043,by decide⟩) 128 (⟨453781981,707788800,by decide,by decide⟩ : ℚ) (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5043_0_0v (by simp) n5043_0_0t1
private theorem n5043_0_0j2 : SpanFeatureComponent (atomOwner ⟨5043,by decide⟩) 128 (⟨453781981,707788800,by decide,by decide⟩ : ℚ) (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5043_0_0v (by simp) n5043_0_0t2
private theorem n5043_0_0j3 : SpanFeatureComponent (atomOwner ⟨5043,by decide⟩) 128 (⟨453781981,707788800,by decide,by decide⟩ : ℚ) (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5043_0_0v (by simp) n5043_0_0t3
private theorem n5043_0_0j5 : SpanFeatureComponent (atomOwner ⟨5043,by decide⟩) 128 (⟨453781981,707788800,by decide,by decide⟩ : ℚ) (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5043_0_0v (by simp) n5043_0_0t5
private theorem n5043_0_0j6 : SpanFeatureComponent (atomOwner ⟨5043,by decide⟩) 128 (⟨453781981,707788800,by decide,by decide⟩ : ℚ) (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5043_0_0v (fun _ => activeSpan128) n5043_0_0t6
private theorem n5043_0_0j7 : SpanFeatureComponent (atomOwner ⟨5043,by decide⟩) 128 (⟨453781981,707788800,by decide,by decide⟩ : ℚ) (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5043_0_0v (by simp) n5043_0_0t7
private theorem n5043_0_0j8 : SpanFeatureComponent (atomOwner ⟨5043,by decide⟩) 128 (⟨453781981,707788800,by decide,by decide⟩ : ℚ) (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5043_0_0v (by simp) n5043_0_0t8
private theorem n5043_0_0j9 : SpanFeatureComponent (atomOwner ⟨5043,by decide⟩) 128 (⟨453781981,707788800,by decide,by decide⟩ : ℚ) (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5043_0_0v (by simp) n5043_0_0t9
private theorem n5043_0_0j4 : SpanFeatureComponent (atomOwner ⟨5043,by decide⟩) 128 (⟨453781981,707788800,by decide,by decide⟩ : ℚ) (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5043_valid endpointValue5044_valid endpointPass5043_4
private theorem n5043_0_0j10 : SpanFeatureComponent (atomOwner ⟨5043,by decide⟩) 128 (⟨453781981,707788800,by decide,by decide⟩ : ℚ) (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5043_valid endpointValue5044_valid endpointPass5043_10
theorem atomReplay5043 : Numerics.SpanFeatureBounds (atomOwner ⟨5043,by decide⟩) (atomSpan ⟨5043,by decide⟩) (atomLeft ⟨5043,by decide⟩) (atomRight ⟨5043,by decide⟩) := by
  have hs : atomSpan ⟨5043,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5043,by decide⟩ = (⟨453781981,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5043,by decide⟩ = (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5043_0_0j0
  · exact n5043_0_0j1
  · exact n5043_0_0j2
  · exact n5043_0_0j3
  · exact n5043_0_0j4
  · exact n5043_0_0j5
  · exact n5043_0_0j6
  · exact n5043_0_0j7
  · exact n5043_0_0j8
  · exact n5043_0_0j9
  · exact n5043_0_0j10
private theorem n5044_0_0j0 : SpanFeatureComponent (atomOwner ⟨5044,by decide⟩) 128 (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5044_0_0v (by simp) n5044_0_0t0
private theorem n5044_0_0j1 : SpanFeatureComponent (atomOwner ⟨5044,by decide⟩) 128 (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5044_0_0v (by simp) n5044_0_0t1
private theorem n5044_0_0j2 : SpanFeatureComponent (atomOwner ⟨5044,by decide⟩) 128 (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5044_0_0v (by simp) n5044_0_0t2
private theorem n5044_0_0j3 : SpanFeatureComponent (atomOwner ⟨5044,by decide⟩) 128 (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5044_0_0v (by simp) n5044_0_0t3
private theorem n5044_0_0j5 : SpanFeatureComponent (atomOwner ⟨5044,by decide⟩) 128 (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5044_0_0v (by simp) n5044_0_0t5
private theorem n5044_0_0j6 : SpanFeatureComponent (atomOwner ⟨5044,by decide⟩) 128 (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5044_0_0v (fun _ => activeSpan128) n5044_0_0t6
private theorem n5044_0_0j7 : SpanFeatureComponent (atomOwner ⟨5044,by decide⟩) 128 (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5044_0_0v (by simp) n5044_0_0t7
private theorem n5044_0_0j8 : SpanFeatureComponent (atomOwner ⟨5044,by decide⟩) 128 (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5044_0_0v (by simp) n5044_0_0t8
private theorem n5044_0_0j9 : SpanFeatureComponent (atomOwner ⟨5044,by decide⟩) 128 (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5044_0_0v (by simp) n5044_0_0t9
private theorem n5044_0_0j4 : SpanFeatureComponent (atomOwner ⟨5044,by decide⟩) 128 (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5044_valid endpointValue5045_valid endpointPass5044_4
private theorem n5044_0_0j10 : SpanFeatureComponent (atomOwner ⟨5044,by decide⟩) 128 (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5044_valid endpointValue5045_valid endpointPass5044_10
theorem atomReplay5044 : Numerics.SpanFeatureBounds (atomOwner ⟨5044,by decide⟩) (atomSpan ⟨5044,by decide⟩) (atomLeft ⟨5044,by decide⟩) (atomRight ⟨5044,by decide⟩) := by
  have hs : atomSpan ⟨5044,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5044,by decide⟩ = (⟨1075645329,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5044,by decide⟩ = (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5044_0_0j0
  · exact n5044_0_0j1
  · exact n5044_0_0j2
  · exact n5044_0_0j3
  · exact n5044_0_0j4
  · exact n5044_0_0j5
  · exact n5044_0_0j6
  · exact n5044_0_0j7
  · exact n5044_0_0j8
  · exact n5044_0_0j9
  · exact n5044_0_0j10
private theorem n5045_0_0j0 : SpanFeatureComponent (atomOwner ⟨5045,by decide⟩) 128 (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5045_0_0v (by simp) n5045_0_0t0
private theorem n5045_0_0j1 : SpanFeatureComponent (atomOwner ⟨5045,by decide⟩) 128 (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5045_0_0v (by simp) n5045_0_0t1
private theorem n5045_0_0j2 : SpanFeatureComponent (atomOwner ⟨5045,by decide⟩) 128 (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5045_0_0v (by simp) n5045_0_0t2
private theorem n5045_0_0j3 : SpanFeatureComponent (atomOwner ⟨5045,by decide⟩) 128 (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5045_0_0v (by simp) n5045_0_0t3
private theorem n5045_0_0j5 : SpanFeatureComponent (atomOwner ⟨5045,by decide⟩) 128 (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5045_0_0v (by simp) n5045_0_0t5
private theorem n5045_0_0j6 : SpanFeatureComponent (atomOwner ⟨5045,by decide⟩) 128 (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5045_0_0v (fun _ => activeSpan128) n5045_0_0t6
private theorem n5045_0_0j7 : SpanFeatureComponent (atomOwner ⟨5045,by decide⟩) 128 (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5045_0_0v (by simp) n5045_0_0t7
private theorem n5045_0_0j8 : SpanFeatureComponent (atomOwner ⟨5045,by decide⟩) 128 (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5045_0_0v (by simp) n5045_0_0t8
private theorem n5045_0_0j9 : SpanFeatureComponent (atomOwner ⟨5045,by decide⟩) 128 (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5045_0_0v (by simp) n5045_0_0t9
private theorem n5045_0_0j4 : SpanFeatureComponent (atomOwner ⟨5045,by decide⟩) 128 (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5045_valid endpointValue5046_valid endpointPass5045_4
private theorem n5045_0_0j10 : SpanFeatureComponent (atomOwner ⟨5045,by decide⟩) 128 (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5045_valid endpointValue5046_valid endpointPass5045_10
theorem atomReplay5045 : Numerics.SpanFeatureBounds (atomOwner ⟨5045,by decide⟩) (atomSpan ⟨5045,by decide⟩) (atomLeft ⟨5045,by decide⟩) (atomRight ⟨5045,by decide⟩) := by
  have hs : atomSpan ⟨5045,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5045,by decide⟩ = (⟨3630350233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5045,by decide⟩ = (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5045_0_0j0
  · exact n5045_0_0j1
  · exact n5045_0_0j2
  · exact n5045_0_0j3
  · exact n5045_0_0j4
  · exact n5045_0_0j5
  · exact n5045_0_0j6
  · exact n5045_0_0j7
  · exact n5045_0_0j8
  · exact n5045_0_0j9
  · exact n5045_0_0j10
private theorem n5046_0_0j0 : SpanFeatureComponent (atomOwner ⟨5046,by decide⟩) 128 (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) (⟨262619,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5046_0_0v (by simp) n5046_0_0t0
private theorem n5046_0_0j1 : SpanFeatureComponent (atomOwner ⟨5046,by decide⟩) 128 (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) (⟨262619,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5046_0_0v (by simp) n5046_0_0t1
private theorem n5046_0_0j2 : SpanFeatureComponent (atomOwner ⟨5046,by decide⟩) 128 (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) (⟨262619,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5046_0_0v (by simp) n5046_0_0t2
private theorem n5046_0_0j3 : SpanFeatureComponent (atomOwner ⟨5046,by decide⟩) 128 (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) (⟨262619,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5046_0_0v (by simp) n5046_0_0t3
private theorem n5046_0_0j5 : SpanFeatureComponent (atomOwner ⟨5046,by decide⟩) 128 (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) (⟨262619,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5046_0_0v (by simp) n5046_0_0t5
private theorem n5046_0_0j6 : SpanFeatureComponent (atomOwner ⟨5046,by decide⟩) 128 (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) (⟨262619,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5046_0_0v (fun _ => activeSpan128) n5046_0_0t6
private theorem n5046_0_0j7 : SpanFeatureComponent (atomOwner ⟨5046,by decide⟩) 128 (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) (⟨262619,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5046_0_0v (by simp) n5046_0_0t7
private theorem n5046_0_0j8 : SpanFeatureComponent (atomOwner ⟨5046,by decide⟩) 128 (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) (⟨262619,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5046_0_0v (by simp) n5046_0_0t8
private theorem n5046_0_0j9 : SpanFeatureComponent (atomOwner ⟨5046,by decide⟩) 128 (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) (⟨262619,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5046_0_0v (by simp) n5046_0_0t9
private theorem n5046_0_0j4 : SpanFeatureComponent (atomOwner ⟨5046,by decide⟩) 128 (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) (⟨262619,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5046_valid endpointValue5047_valid endpointPass5046_4
private theorem n5046_0_0j10 : SpanFeatureComponent (atomOwner ⟨5046,by decide⟩) 128 (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) (⟨262619,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5046_valid endpointValue5047_valid endpointPass5046_10
theorem atomReplay5046 : Numerics.SpanFeatureBounds (atomOwner ⟨5046,by decide⟩) (atomSpan ⟨5046,by decide⟩) (atomLeft ⟨5046,by decide⟩) (atomRight ⟨5046,by decide⟩) := by
  have hs : atomSpan ⟨5046,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5046,by decide⟩ = (⟨29043180721,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5046,by decide⟩ = (⟨262619,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5046_0_0j0
  · exact n5046_0_0j1
  · exact n5046_0_0j2
  · exact n5046_0_0j3
  · exact n5046_0_0j4
  · exact n5046_0_0j5
  · exact n5046_0_0j6
  · exact n5046_0_0j7
  · exact n5046_0_0j8
  · exact n5046_0_0j9
  · exact n5046_0_0j10
private theorem n5047_0_0j0 : SpanFeatureComponent (atomOwner ⟨5047,by decide⟩) 128 (⟨262619,409600,by decide,by decide⟩ : ℚ) (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5047_0_0v (by simp) n5047_0_0t0
private theorem n5047_0_0j1 : SpanFeatureComponent (atomOwner ⟨5047,by decide⟩) 128 (⟨262619,409600,by decide,by decide⟩ : ℚ) (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5047_0_0v (by simp) n5047_0_0t1
private theorem n5047_0_0j2 : SpanFeatureComponent (atomOwner ⟨5047,by decide⟩) 128 (⟨262619,409600,by decide,by decide⟩ : ℚ) (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5047_0_0v (by simp) n5047_0_0t2
private theorem n5047_0_0j3 : SpanFeatureComponent (atomOwner ⟨5047,by decide⟩) 128 (⟨262619,409600,by decide,by decide⟩ : ℚ) (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5047_0_0v (by simp) n5047_0_0t3
private theorem n5047_0_0j5 : SpanFeatureComponent (atomOwner ⟨5047,by decide⟩) 128 (⟨262619,409600,by decide,by decide⟩ : ℚ) (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5047_0_0v (by simp) n5047_0_0t5
private theorem n5047_0_0j6 : SpanFeatureComponent (atomOwner ⟨5047,by decide⟩) 128 (⟨262619,409600,by decide,by decide⟩ : ℚ) (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5047_0_0v (fun _ => activeSpan128) n5047_0_0t6
private theorem n5047_0_0j7 : SpanFeatureComponent (atomOwner ⟨5047,by decide⟩) 128 (⟨262619,409600,by decide,by decide⟩ : ℚ) (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5047_0_0v (by simp) n5047_0_0t7
private theorem n5047_0_0j8 : SpanFeatureComponent (atomOwner ⟨5047,by decide⟩) 128 (⟨262619,409600,by decide,by decide⟩ : ℚ) (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5047_0_0v (by simp) n5047_0_0t8
private theorem n5047_0_0j9 : SpanFeatureComponent (atomOwner ⟨5047,by decide⟩) 128 (⟨262619,409600,by decide,by decide⟩ : ℚ) (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5047_0_0v (by simp) n5047_0_0t9
private theorem n5047_0_0j4 : SpanFeatureComponent (atomOwner ⟨5047,by decide⟩) 128 (⟨262619,409600,by decide,by decide⟩ : ℚ) (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5047_valid endpointValue5048_valid endpointPass5047_4
private theorem n5047_0_0j10 : SpanFeatureComponent (atomOwner ⟨5047,by decide⟩) 128 (⟨262619,409600,by decide,by decide⟩ : ℚ) (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5047_valid endpointValue5048_valid endpointPass5047_10
theorem atomReplay5047 : Numerics.SpanFeatureBounds (atomOwner ⟨5047,by decide⟩) (atomSpan ⟨5047,by decide⟩) (atomLeft ⟨5047,by decide⟩) (atomRight ⟨5047,by decide⟩) := by
  have hs : atomSpan ⟨5047,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5047,by decide⟩ = (⟨262619,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5047,by decide⟩ = (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5047_0_0j0
  · exact n5047_0_0j1
  · exact n5047_0_0j2
  · exact n5047_0_0j3
  · exact n5047_0_0j4
  · exact n5047_0_0j5
  · exact n5047_0_0j6
  · exact n5047_0_0j7
  · exact n5047_0_0j8
  · exact n5047_0_0j9
  · exact n5047_0_0j10
private theorem n5048_0_0j0 : SpanFeatureComponent (atomOwner ⟨5048,by decide⟩) 128 (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5048_0_0v (by simp) n5048_0_0t0
private theorem n5048_0_0j1 : SpanFeatureComponent (atomOwner ⟨5048,by decide⟩) 128 (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5048_0_0v (by simp) n5048_0_0t1
private theorem n5048_0_0j2 : SpanFeatureComponent (atomOwner ⟨5048,by decide⟩) 128 (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5048_0_0v (by simp) n5048_0_0t2
private theorem n5048_0_0j3 : SpanFeatureComponent (atomOwner ⟨5048,by decide⟩) 128 (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5048_0_0v (by simp) n5048_0_0t3
private theorem n5048_0_0j5 : SpanFeatureComponent (atomOwner ⟨5048,by decide⟩) 128 (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5048_0_0v (by simp) n5048_0_0t5
private theorem n5048_0_0j6 : SpanFeatureComponent (atomOwner ⟨5048,by decide⟩) 128 (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5048_0_0v (fun _ => activeSpan128) n5048_0_0t6
private theorem n5048_0_0j7 : SpanFeatureComponent (atomOwner ⟨5048,by decide⟩) 128 (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5048_0_0v (by simp) n5048_0_0t7
private theorem n5048_0_0j8 : SpanFeatureComponent (atomOwner ⟨5048,by decide⟩) 128 (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5048_0_0v (by simp) n5048_0_0t8
private theorem n5048_0_0j9 : SpanFeatureComponent (atomOwner ⟨5048,by decide⟩) 128 (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5048_0_0v (by simp) n5048_0_0t9
private theorem n5048_0_0j4 : SpanFeatureComponent (atomOwner ⟨5048,by decide⟩) 128 (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5048_valid endpointValue5049_valid endpointPass5048_4
private theorem n5048_0_0j10 : SpanFeatureComponent (atomOwner ⟨5048,by decide⟩) 128 (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5048_valid endpointValue5049_valid endpointPass5048_10
theorem atomReplay5048 : Numerics.SpanFeatureBounds (atomOwner ⟨5048,by decide⟩) (atomSpan ⟨5048,by decide⟩) (atomLeft ⟨5048,by decide⟩) (atomRight ⟨5048,by decide⟩) := by
  have hs : atomSpan ⟨5048,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5048,by decide⟩ = (⟨29043941039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5048,by decide⟩ = (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5048_0_0j0
  · exact n5048_0_0j1
  · exact n5048_0_0j2
  · exact n5048_0_0j3
  · exact n5048_0_0j4
  · exact n5048_0_0j5
  · exact n5048_0_0j6
  · exact n5048_0_0j7
  · exact n5048_0_0j8
  · exact n5048_0_0j9
  · exact n5048_0_0j10
private theorem n5049_0_0j0 : SpanFeatureComponent (atomOwner ⟨5049,by decide⟩) 128 (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5049_0_0v (by simp) n5049_0_0t0
private theorem n5049_0_0j1 : SpanFeatureComponent (atomOwner ⟨5049,by decide⟩) 128 (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5049_0_0v (by simp) n5049_0_0t1
private theorem n5049_0_0j2 : SpanFeatureComponent (atomOwner ⟨5049,by decide⟩) 128 (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5049_0_0v (by simp) n5049_0_0t2
private theorem n5049_0_0j3 : SpanFeatureComponent (atomOwner ⟨5049,by decide⟩) 128 (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5049_0_0v (by simp) n5049_0_0t3
private theorem n5049_0_0j5 : SpanFeatureComponent (atomOwner ⟨5049,by decide⟩) 128 (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5049_0_0v (by simp) n5049_0_0t5
private theorem n5049_0_0j6 : SpanFeatureComponent (atomOwner ⟨5049,by decide⟩) 128 (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5049_0_0v (fun _ => activeSpan128) n5049_0_0t6
private theorem n5049_0_0j7 : SpanFeatureComponent (atomOwner ⟨5049,by decide⟩) 128 (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5049_0_0v (by simp) n5049_0_0t7
private theorem n5049_0_0j8 : SpanFeatureComponent (atomOwner ⟨5049,by decide⟩) 128 (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5049_0_0v (by simp) n5049_0_0t8
private theorem n5049_0_0j9 : SpanFeatureComponent (atomOwner ⟨5049,by decide⟩) 128 (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5049_0_0v (by simp) n5049_0_0t9
private theorem n5049_0_0j4 : SpanFeatureComponent (atomOwner ⟨5049,by decide⟩) 128 (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5049_valid endpointValue5050_valid endpointPass5049_4
private theorem n5049_0_0j10 : SpanFeatureComponent (atomOwner ⟨5049,by decide⟩) 128 (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5049_valid endpointValue5050_valid endpointPass5049_10
theorem atomReplay5049 : Numerics.SpanFeatureBounds (atomOwner ⟨5049,by decide⟩) (atomSpan ⟨5049,by decide⟩) (atomLeft ⟨5049,by decide⟩) (atomRight ⟨5049,by decide⟩) := by
  have hs : atomSpan ⟨5049,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5049,by decide⟩ = (⟨3630540311,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5049,by decide⟩ = (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5049_0_0j0
  · exact n5049_0_0j1
  · exact n5049_0_0j2
  · exact n5049_0_0j3
  · exact n5049_0_0j4
  · exact n5049_0_0j5
  · exact n5049_0_0j6
  · exact n5049_0_0j7
  · exact n5049_0_0j8
  · exact n5049_0_0j9
  · exact n5049_0_0j10
private theorem n5050_0_0j0 : SpanFeatureComponent (atomOwner ⟨5050,by decide⟩) 128 (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) (⟨453829499,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5050_0_0v (by simp) n5050_0_0t0
private theorem n5050_0_0j1 : SpanFeatureComponent (atomOwner ⟨5050,by decide⟩) 128 (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) (⟨453829499,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5050_0_0v (by simp) n5050_0_0t1
private theorem n5050_0_0j2 : SpanFeatureComponent (atomOwner ⟨5050,by decide⟩) 128 (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) (⟨453829499,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5050_0_0v (by simp) n5050_0_0t2
private theorem n5050_0_0j3 : SpanFeatureComponent (atomOwner ⟨5050,by decide⟩) 128 (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) (⟨453829499,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5050_0_0v (by simp) n5050_0_0t3
private theorem n5050_0_0j5 : SpanFeatureComponent (atomOwner ⟨5050,by decide⟩) 128 (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) (⟨453829499,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5050_0_0v (by simp) n5050_0_0t5
private theorem n5050_0_0j6 : SpanFeatureComponent (atomOwner ⟨5050,by decide⟩) 128 (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) (⟨453829499,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5050_0_0v (fun _ => activeSpan128) n5050_0_0t6
private theorem n5050_0_0j7 : SpanFeatureComponent (atomOwner ⟨5050,by decide⟩) 128 (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) (⟨453829499,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5050_0_0v (by simp) n5050_0_0t7
private theorem n5050_0_0j8 : SpanFeatureComponent (atomOwner ⟨5050,by decide⟩) 128 (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) (⟨453829499,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5050_0_0v (by simp) n5050_0_0t8
private theorem n5050_0_0j9 : SpanFeatureComponent (atomOwner ⟨5050,by decide⟩) 128 (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) (⟨453829499,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5050_0_0v (by simp) n5050_0_0t9
private theorem n5050_0_0j4 : SpanFeatureComponent (atomOwner ⟨5050,by decide⟩) 128 (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) (⟨453829499,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5050_valid endpointValue5051_valid endpointPass5050_4
private theorem n5050_0_0j10 : SpanFeatureComponent (atomOwner ⟨5050,by decide⟩) 128 (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) (⟨453829499,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5050_valid endpointValue5051_valid endpointPass5050_10
theorem atomReplay5050 : Numerics.SpanFeatureBounds (atomOwner ⟨5050,by decide⟩) (atomSpan ⟨5050,by decide⟩) (atomLeft ⟨5050,by decide⟩) (atomRight ⟨5050,by decide⟩) := by
  have hs : atomSpan ⟨5050,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5050,by decide⟩ = (⟨1075729807,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5050,by decide⟩ = (⟨453829499,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5050_0_0j0
  · exact n5050_0_0j1
  · exact n5050_0_0j2
  · exact n5050_0_0j3
  · exact n5050_0_0j4
  · exact n5050_0_0j5
  · exact n5050_0_0j6
  · exact n5050_0_0j7
  · exact n5050_0_0j8
  · exact n5050_0_0j9
  · exact n5050_0_0j10
private theorem n5051_0_0j0 : SpanFeatureComponent (atomOwner ⟨5051,by decide⟩) 128 (⟨453829499,707788800,by decide,by decide⟩ : ℚ) (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5051_0_0v (by simp) n5051_0_0t0
private theorem n5051_0_0j1 : SpanFeatureComponent (atomOwner ⟨5051,by decide⟩) 128 (⟨453829499,707788800,by decide,by decide⟩ : ℚ) (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5051_0_0v (by simp) n5051_0_0t1
private theorem n5051_0_0j2 : SpanFeatureComponent (atomOwner ⟨5051,by decide⟩) 128 (⟨453829499,707788800,by decide,by decide⟩ : ℚ) (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5051_0_0v (by simp) n5051_0_0t2
private theorem n5051_0_0j3 : SpanFeatureComponent (atomOwner ⟨5051,by decide⟩) 128 (⟨453829499,707788800,by decide,by decide⟩ : ℚ) (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5051_0_0v (by simp) n5051_0_0t3
private theorem n5051_0_0j5 : SpanFeatureComponent (atomOwner ⟨5051,by decide⟩) 128 (⟨453829499,707788800,by decide,by decide⟩ : ℚ) (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5051_0_0v (by simp) n5051_0_0t5
private theorem n5051_0_0j6 : SpanFeatureComponent (atomOwner ⟨5051,by decide⟩) 128 (⟨453829499,707788800,by decide,by decide⟩ : ℚ) (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5051_0_0v (fun _ => activeSpan128) n5051_0_0t6
private theorem n5051_0_0j7 : SpanFeatureComponent (atomOwner ⟨5051,by decide⟩) 128 (⟨453829499,707788800,by decide,by decide⟩ : ℚ) (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5051_0_0v (by simp) n5051_0_0t7
private theorem n5051_0_0j8 : SpanFeatureComponent (atomOwner ⟨5051,by decide⟩) 128 (⟨453829499,707788800,by decide,by decide⟩ : ℚ) (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5051_0_0v (by simp) n5051_0_0t8
private theorem n5051_0_0j9 : SpanFeatureComponent (atomOwner ⟨5051,by decide⟩) 128 (⟨453829499,707788800,by decide,by decide⟩ : ℚ) (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5051_0_0v (by simp) n5051_0_0t9
private theorem n5051_0_0j4 : SpanFeatureComponent (atomOwner ⟨5051,by decide⟩) 128 (⟨453829499,707788800,by decide,by decide⟩ : ℚ) (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5051_valid endpointValue5052_valid endpointPass5051_4
private theorem n5051_0_0j10 : SpanFeatureComponent (atomOwner ⟨5051,by decide⟩) 128 (⟨453829499,707788800,by decide,by decide⟩ : ℚ) (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5051_valid endpointValue5052_valid endpointPass5051_10
theorem atomReplay5051 : Numerics.SpanFeatureBounds (atomOwner ⟨5051,by decide⟩) (atomSpan ⟨5051,by decide⟩) (atomLeft ⟨5051,by decide⟩) (atomRight ⟨5051,by decide⟩) := by
  have hs : atomSpan ⟨5051,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5051,by decide⟩ = (⟨453829499,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5051,by decide⟩ = (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5051_0_0j0
  · exact n5051_0_0j1
  · exact n5051_0_0j2
  · exact n5051_0_0j3
  · exact n5051_0_0j4
  · exact n5051_0_0j5
  · exact n5051_0_0j6
  · exact n5051_0_0j7
  · exact n5051_0_0j8
  · exact n5051_0_0j9
  · exact n5051_0_0j10
private theorem n5052_0_0j0 : SpanFeatureComponent (atomOwner ⟨5052,by decide⟩) 128 (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) (⟨134471559,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5052_0_0v (by simp) n5052_0_0t0
private theorem n5052_0_0j1 : SpanFeatureComponent (atomOwner ⟨5052,by decide⟩) 128 (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) (⟨134471559,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5052_0_0v (by simp) n5052_0_0t1
private theorem n5052_0_0j2 : SpanFeatureComponent (atomOwner ⟨5052,by decide⟩) 128 (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) (⟨134471559,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5052_0_0v (by simp) n5052_0_0t2
private theorem n5052_0_0j3 : SpanFeatureComponent (atomOwner ⟨5052,by decide⟩) 128 (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) (⟨134471559,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5052_0_0v (by simp) n5052_0_0t3
private theorem n5052_0_0j5 : SpanFeatureComponent (atomOwner ⟨5052,by decide⟩) 128 (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) (⟨134471559,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5052_0_0v (by simp) n5052_0_0t5
private theorem n5052_0_0j6 : SpanFeatureComponent (atomOwner ⟨5052,by decide⟩) 128 (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) (⟨134471559,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5052_0_0v (fun _ => activeSpan128) n5052_0_0t6
private theorem n5052_0_0j7 : SpanFeatureComponent (atomOwner ⟨5052,by decide⟩) 128 (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) (⟨134471559,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5052_0_0v (by simp) n5052_0_0t7
private theorem n5052_0_0j8 : SpanFeatureComponent (atomOwner ⟨5052,by decide⟩) 128 (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) (⟨134471559,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5052_0_0v (by simp) n5052_0_0t8
private theorem n5052_0_0j9 : SpanFeatureComponent (atomOwner ⟨5052,by decide⟩) 128 (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) (⟨134471559,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5052_0_0v (by simp) n5052_0_0t9
private theorem n5052_0_0j4 : SpanFeatureComponent (atomOwner ⟨5052,by decide⟩) 128 (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) (⟨134471559,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5052_valid endpointValue5053_valid endpointPass5052_4
private theorem n5052_0_0j10 : SpanFeatureComponent (atomOwner ⟨5052,by decide⟩) 128 (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) (⟨134471559,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5052_valid endpointValue5053_valid endpointPass5052_10
theorem atomReplay5052 : Numerics.SpanFeatureBounds (atomOwner ⟨5052,by decide⟩) (atomSpan ⟨5052,by decide⟩) (atomLeft ⟨5052,by decide⟩) (atomRight ⟨5052,by decide⟩) := by
  have hs : atomSpan ⟨5052,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5052,by decide⟩ = (⟨29045471923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5052,by decide⟩ = (⟨134471559,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5052_0_0j0
  · exact n5052_0_0j1
  · exact n5052_0_0j2
  · exact n5052_0_0j3
  · exact n5052_0_0j4
  · exact n5052_0_0j5
  · exact n5052_0_0j6
  · exact n5052_0_0j7
  · exact n5052_0_0j8
  · exact n5052_0_0j9
  · exact n5052_0_0j10
private theorem n5053_0_0j0 : SpanFeatureComponent (atomOwner ⟨5053,by decide⟩) 128 (⟨134471559,209715200,by decide,by decide⟩ : ℚ) (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5053_0_0v (by simp) n5053_0_0t0
private theorem n5053_0_0j1 : SpanFeatureComponent (atomOwner ⟨5053,by decide⟩) 128 (⟨134471559,209715200,by decide,by decide⟩ : ℚ) (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5053_0_0v (by simp) n5053_0_0t1
private theorem n5053_0_0j2 : SpanFeatureComponent (atomOwner ⟨5053,by decide⟩) 128 (⟨134471559,209715200,by decide,by decide⟩ : ℚ) (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5053_0_0v (by simp) n5053_0_0t2
private theorem n5053_0_0j3 : SpanFeatureComponent (atomOwner ⟨5053,by decide⟩) 128 (⟨134471559,209715200,by decide,by decide⟩ : ℚ) (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5053_0_0v (by simp) n5053_0_0t3
private theorem n5053_0_0j5 : SpanFeatureComponent (atomOwner ⟨5053,by decide⟩) 128 (⟨134471559,209715200,by decide,by decide⟩ : ℚ) (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5053_0_0v (by simp) n5053_0_0t5
private theorem n5053_0_0j6 : SpanFeatureComponent (atomOwner ⟨5053,by decide⟩) 128 (⟨134471559,209715200,by decide,by decide⟩ : ℚ) (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5053_0_0v (fun _ => activeSpan128) n5053_0_0t6
private theorem n5053_0_0j7 : SpanFeatureComponent (atomOwner ⟨5053,by decide⟩) 128 (⟨134471559,209715200,by decide,by decide⟩ : ℚ) (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5053_0_0v (by simp) n5053_0_0t7
private theorem n5053_0_0j8 : SpanFeatureComponent (atomOwner ⟨5053,by decide⟩) 128 (⟨134471559,209715200,by decide,by decide⟩ : ℚ) (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5053_0_0v (by simp) n5053_0_0t8
private theorem n5053_0_0j9 : SpanFeatureComponent (atomOwner ⟨5053,by decide⟩) 128 (⟨134471559,209715200,by decide,by decide⟩ : ℚ) (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5053_0_0v (by simp) n5053_0_0t9
private theorem n5053_0_0j4 : SpanFeatureComponent (atomOwner ⟨5053,by decide⟩) 128 (⟨134471559,209715200,by decide,by decide⟩ : ℚ) (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5053_valid endpointValue5054_valid endpointPass5053_4
private theorem n5053_0_0j10 : SpanFeatureComponent (atomOwner ⟨5053,by decide⟩) 128 (⟨134471559,209715200,by decide,by decide⟩ : ℚ) (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5053_valid endpointValue5054_valid endpointPass5053_10
theorem atomReplay5053 : Numerics.SpanFeatureBounds (atomOwner ⟨5053,by decide⟩) (atomSpan ⟨5053,by decide⟩) (atomLeft ⟨5053,by decide⟩) (atomRight ⟨5053,by decide⟩) := by
  have hs : atomSpan ⟨5053,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5053,by decide⟩ = (⟨134471559,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5053,by decide⟩ = (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5053_0_0j0
  · exact n5053_0_0j1
  · exact n5053_0_0j2
  · exact n5053_0_0j3
  · exact n5053_0_0j4
  · exact n5053_0_0j5
  · exact n5053_0_0j6
  · exact n5053_0_0j7
  · exact n5053_0_0j8
  · exact n5053_0_0j9
  · exact n5053_0_0j10
private theorem n5054_0_0j0 : SpanFeatureComponent (atomOwner ⟨5054,by decide⟩) 128 (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) (⟨56731697,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5054_0_0v (by simp) n5054_0_0t0
private theorem n5054_0_0j1 : SpanFeatureComponent (atomOwner ⟨5054,by decide⟩) 128 (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) (⟨56731697,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5054_0_0v (by simp) n5054_0_0t1
private theorem n5054_0_0j2 : SpanFeatureComponent (atomOwner ⟨5054,by decide⟩) 128 (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) (⟨56731697,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5054_0_0v (by simp) n5054_0_0t2
private theorem n5054_0_0j3 : SpanFeatureComponent (atomOwner ⟨5054,by decide⟩) 128 (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) (⟨56731697,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5054_0_0v (by simp) n5054_0_0t3
private theorem n5054_0_0j5 : SpanFeatureComponent (atomOwner ⟨5054,by decide⟩) 128 (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) (⟨56731697,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5054_0_0v (by simp) n5054_0_0t5
private theorem n5054_0_0j6 : SpanFeatureComponent (atomOwner ⟨5054,by decide⟩) 128 (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) (⟨56731697,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5054_0_0v (fun _ => activeSpan128) n5054_0_0t6
private theorem n5054_0_0j7 : SpanFeatureComponent (atomOwner ⟨5054,by decide⟩) 128 (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) (⟨56731697,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5054_0_0v (by simp) n5054_0_0t7
private theorem n5054_0_0j8 : SpanFeatureComponent (atomOwner ⟨5054,by decide⟩) 128 (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) (⟨56731697,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5054_0_0v (by simp) n5054_0_0t8
private theorem n5054_0_0j9 : SpanFeatureComponent (atomOwner ⟨5054,by decide⟩) 128 (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) (⟨56731697,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5054_0_0v (by simp) n5054_0_0t9
private theorem n5054_0_0j4 : SpanFeatureComponent (atomOwner ⟨5054,by decide⟩) 128 (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) (⟨56731697,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5054_valid endpointValue5055_valid endpointPass5054_4
private theorem n5054_0_0j10 : SpanFeatureComponent (atomOwner ⟨5054,by decide⟩) 128 (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) (⟨56731697,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5054_valid endpointValue5055_valid endpointPass5054_10
theorem atomReplay5054 : Numerics.SpanFeatureBounds (atomOwner ⟨5054,by decide⟩) (atomSpan ⟨5054,by decide⟩) (atomLeft ⟨5054,by decide⟩) (atomRight ⟨5054,by decide⟩) := by
  have hs : atomSpan ⟨5054,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5054,by decide⟩ = (⟨29046242393,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5054,by decide⟩ = (⟨56731697,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5054_0_0j0
  · exact n5054_0_0j1
  · exact n5054_0_0j2
  · exact n5054_0_0j3
  · exact n5054_0_0j4
  · exact n5054_0_0j5
  · exact n5054_0_0j6
  · exact n5054_0_0j7
  · exact n5054_0_0j8
  · exact n5054_0_0j9
  · exact n5054_0_0j10
private theorem n5055_0_0j0 : SpanFeatureComponent (atomOwner ⟨5055,by decide⟩) 128 (⟨56731697,88473600,by decide,by decide⟩ : ℚ) (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5055_0_0v (by simp) n5055_0_0t0
private theorem n5055_0_0j1 : SpanFeatureComponent (atomOwner ⟨5055,by decide⟩) 128 (⟨56731697,88473600,by decide,by decide⟩ : ℚ) (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5055_0_0v (by simp) n5055_0_0t1
private theorem n5055_0_0j2 : SpanFeatureComponent (atomOwner ⟨5055,by decide⟩) 128 (⟨56731697,88473600,by decide,by decide⟩ : ℚ) (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5055_0_0v (by simp) n5055_0_0t2
private theorem n5055_0_0j3 : SpanFeatureComponent (atomOwner ⟨5055,by decide⟩) 128 (⟨56731697,88473600,by decide,by decide⟩ : ℚ) (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5055_0_0v (by simp) n5055_0_0t3
private theorem n5055_0_0j5 : SpanFeatureComponent (atomOwner ⟨5055,by decide⟩) 128 (⟨56731697,88473600,by decide,by decide⟩ : ℚ) (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5055_0_0v (by simp) n5055_0_0t5
private theorem n5055_0_0j6 : SpanFeatureComponent (atomOwner ⟨5055,by decide⟩) 128 (⟨56731697,88473600,by decide,by decide⟩ : ℚ) (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5055_0_0v (fun _ => activeSpan128) n5055_0_0t6
private theorem n5055_0_0j7 : SpanFeatureComponent (atomOwner ⟨5055,by decide⟩) 128 (⟨56731697,88473600,by decide,by decide⟩ : ℚ) (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5055_0_0v (by simp) n5055_0_0t7
private theorem n5055_0_0j8 : SpanFeatureComponent (atomOwner ⟨5055,by decide⟩) 128 (⟨56731697,88473600,by decide,by decide⟩ : ℚ) (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5055_0_0v (by simp) n5055_0_0t8
private theorem n5055_0_0j9 : SpanFeatureComponent (atomOwner ⟨5055,by decide⟩) 128 (⟨56731697,88473600,by decide,by decide⟩ : ℚ) (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5055_0_0v (by simp) n5055_0_0t9
private theorem n5055_0_0j4 : SpanFeatureComponent (atomOwner ⟨5055,by decide⟩) 128 (⟨56731697,88473600,by decide,by decide⟩ : ℚ) (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5055_valid endpointValue5056_valid endpointPass5055_4
private theorem n5055_0_0j10 : SpanFeatureComponent (atomOwner ⟨5055,by decide⟩) 128 (⟨56731697,88473600,by decide,by decide⟩ : ℚ) (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5055_valid endpointValue5056_valid endpointPass5055_10
theorem atomReplay5055 : Numerics.SpanFeatureBounds (atomOwner ⟨5055,by decide⟩) (atomSpan ⟨5055,by decide⟩) (atomLeft ⟨5055,by decide⟩) (atomRight ⟨5055,by decide⟩) := by
  have hs : atomSpan ⟨5055,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5055,by decide⟩ = (⟨56731697,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5055,by decide⟩ = (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5055_0_0j0
  · exact n5055_0_0j1
  · exact n5055_0_0j2
  · exact n5055_0_0j3
  · exact n5055_0_0j4
  · exact n5055_0_0j5
  · exact n5055_0_0j6
  · exact n5055_0_0j7
  · exact n5055_0_0j8
  · exact n5055_0_0j9
  · exact n5055_0_0j10

theorem replayPart157 : CoversIndices AtomReplayed 5024 5056 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5024 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5024
  · intro h
    exact atomReplay5025
  · intro h
    exact atomReplay5026
  · intro h
    exact atomReplay5027
  · intro h
    exact atomReplay5028
  · intro h
    exact atomReplay5029
  · intro h
    exact atomReplay5030
  · intro h
    exact atomReplay5031
  · intro h
    exact atomReplay5032
  · intro h
    exact atomReplay5033
  · intro h
    exact atomReplay5034
  · intro h
    exact atomReplay5035
  · intro h
    exact atomReplay5036
  · intro h
    exact atomReplay5037
  · intro h
    exact atomReplay5038
  · intro h
    exact atomReplay5039
  · intro h
    exact atomReplay5040
  · intro h
    exact atomReplay5041
  · intro h
    exact atomReplay5042
  · intro h
    exact atomReplay5043
  · intro h
    exact atomReplay5044
  · intro h
    exact atomReplay5045
  · intro h
    exact atomReplay5046
  · intro h
    exact atomReplay5047
  · intro h
    exact atomReplay5048
  · intro h
    exact atomReplay5049
  · intro h
    exact atomReplay5050
  · intro h
    exact atomReplay5051
  · intro h
    exact atomReplay5052
  · intro h
    exact atomReplay5053
  · intro h
    exact atomReplay5054
  · intro h
    exact atomReplay5055
end Frankl.CertificateFeature
