import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part186
import Frankl.CertificateFeatureReplay.Part184
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5952_0_0j0 : SpanFeatureComponent (atomOwner ⟨5952,by decide⟩) 129 (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) (⟨136061049,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5952_0_0v (by simp) n5952_0_0t0
private theorem n5952_0_0j1 : SpanFeatureComponent (atomOwner ⟨5952,by decide⟩) 129 (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) (⟨136061049,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5952_0_0v (by simp) n5952_0_0t1
private theorem n5952_0_0j2 : SpanFeatureComponent (atomOwner ⟨5952,by decide⟩) 129 (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) (⟨136061049,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5952_0_0v (by simp) n5952_0_0t2
private theorem n5952_0_0j3 : SpanFeatureComponent (atomOwner ⟨5952,by decide⟩) 129 (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) (⟨136061049,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5952_0_0v (by simp) n5952_0_0t3
private theorem n5952_0_0j5 : SpanFeatureComponent (atomOwner ⟨5952,by decide⟩) 129 (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) (⟨136061049,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5952_0_0v (by simp) n5952_0_0t5
private theorem n5952_0_0j6 : SpanFeatureComponent (atomOwner ⟨5952,by decide⟩) 129 (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) (⟨136061049,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5952_0_0v (fun _ => activeSpan129) n5952_0_0t6
private theorem n5952_0_0j7 : SpanFeatureComponent (atomOwner ⟨5952,by decide⟩) 129 (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) (⟨136061049,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5952_0_0v (by simp) n5952_0_0t7
private theorem n5952_0_0j8 : SpanFeatureComponent (atomOwner ⟨5952,by decide⟩) 129 (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) (⟨136061049,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5952_0_0v (by simp) n5952_0_0t8
private theorem n5952_0_0j9 : SpanFeatureComponent (atomOwner ⟨5952,by decide⟩) 129 (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) (⟨136061049,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5952_0_0v (by simp) n5952_0_0t9
private theorem n5952_0_0j4 : SpanFeatureComponent (atomOwner ⟨5952,by decide⟩) 129 (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) (⟨136061049,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5952_valid endpointValue5953_valid endpointPass5952_4
private theorem n5952_0_0j10 : SpanFeatureComponent (atomOwner ⟨5952,by decide⟩) 129 (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) (⟨136061049,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5952_valid endpointValue5953_valid endpointPass5952_10
theorem atomReplay5952 : Numerics.SpanFeatureBounds (atomOwner ⟨5952,by decide⟩) (atomSpan ⟨5952,by decide⟩) (atomLeft ⟨5952,by decide⟩) (atomRight ⟨5952,by decide⟩) := by
  have hs : atomSpan ⟨5952,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5952,by decide⟩ = (⟨5877760187,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5952,by decide⟩ = (⟨136061049,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5952_0_0j0
  · exact n5952_0_0j1
  · exact n5952_0_0j2
  · exact n5952_0_0j3
  · exact n5952_0_0j4
  · exact n5952_0_0j5
  · exact n5952_0_0j6
  · exact n5952_0_0j7
  · exact n5952_0_0j8
  · exact n5952_0_0j9
  · exact n5952_0_0j10
private theorem n5953_0_0j0 : SpanFeatureComponent (atomOwner ⟨5953,by decide⟩) 129 (⟨136061049,209715200,by decide,by decide⟩ : ℚ) (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5953_0_0v (by simp) n5953_0_0t0
private theorem n5953_0_0j1 : SpanFeatureComponent (atomOwner ⟨5953,by decide⟩) 129 (⟨136061049,209715200,by decide,by decide⟩ : ℚ) (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5953_0_0v (by simp) n5953_0_0t1
private theorem n5953_0_0j2 : SpanFeatureComponent (atomOwner ⟨5953,by decide⟩) 129 (⟨136061049,209715200,by decide,by decide⟩ : ℚ) (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5953_0_0v (by simp) n5953_0_0t2
private theorem n5953_0_0j3 : SpanFeatureComponent (atomOwner ⟨5953,by decide⟩) 129 (⟨136061049,209715200,by decide,by decide⟩ : ℚ) (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5953_0_0v (by simp) n5953_0_0t3
private theorem n5953_0_0j5 : SpanFeatureComponent (atomOwner ⟨5953,by decide⟩) 129 (⟨136061049,209715200,by decide,by decide⟩ : ℚ) (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5953_0_0v (by simp) n5953_0_0t5
private theorem n5953_0_0j6 : SpanFeatureComponent (atomOwner ⟨5953,by decide⟩) 129 (⟨136061049,209715200,by decide,by decide⟩ : ℚ) (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5953_0_0v (fun _ => activeSpan129) n5953_0_0t6
private theorem n5953_0_0j7 : SpanFeatureComponent (atomOwner ⟨5953,by decide⟩) 129 (⟨136061049,209715200,by decide,by decide⟩ : ℚ) (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5953_0_0v (by simp) n5953_0_0t7
private theorem n5953_0_0j8 : SpanFeatureComponent (atomOwner ⟨5953,by decide⟩) 129 (⟨136061049,209715200,by decide,by decide⟩ : ℚ) (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5953_0_0v (by simp) n5953_0_0t8
private theorem n5953_0_0j9 : SpanFeatureComponent (atomOwner ⟨5953,by decide⟩) 129 (⟨136061049,209715200,by decide,by decide⟩ : ℚ) (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5953_0_0v (by simp) n5953_0_0t9
private theorem n5953_0_0j4 : SpanFeatureComponent (atomOwner ⟨5953,by decide⟩) 129 (⟨136061049,209715200,by decide,by decide⟩ : ℚ) (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5953_valid endpointValue5954_valid endpointPass5953_4
private theorem n5953_0_0j10 : SpanFeatureComponent (atomOwner ⟨5953,by decide⟩) 129 (⟨136061049,209715200,by decide,by decide⟩ : ℚ) (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5953_valid endpointValue5954_valid endpointPass5953_10
theorem atomReplay5953 : Numerics.SpanFeatureBounds (atomOwner ⟨5953,by decide⟩) (atomSpan ⟨5953,by decide⟩) (atomLeft ⟨5953,by decide⟩) (atomRight ⟨5953,by decide⟩) := by
  have hs : atomSpan ⟨5953,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5953,by decide⟩ = (⟨136061049,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5953,by decide⟩ = (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5953_0_0j0
  · exact n5953_0_0j1
  · exact n5953_0_0j2
  · exact n5953_0_0j3
  · exact n5953_0_0j4
  · exact n5953_0_0j5
  · exact n5953_0_0j6
  · exact n5953_0_0j7
  · exact n5953_0_0j8
  · exact n5953_0_0j9
  · exact n5953_0_0j10
private theorem n5954_0_0j0 : SpanFeatureComponent (atomOwner ⟨5954,by decide⟩) 129 (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) (⟨459218053,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5954_0_0v (by simp) n5954_0_0t0
private theorem n5954_0_0j1 : SpanFeatureComponent (atomOwner ⟨5954,by decide⟩) 129 (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) (⟨459218053,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5954_0_0v (by simp) n5954_0_0t1
private theorem n5954_0_0j2 : SpanFeatureComponent (atomOwner ⟨5954,by decide⟩) 129 (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) (⟨459218053,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5954_0_0v (by simp) n5954_0_0t2
private theorem n5954_0_0j3 : SpanFeatureComponent (atomOwner ⟨5954,by decide⟩) 129 (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) (⟨459218053,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5954_0_0v (by simp) n5954_0_0t3
private theorem n5954_0_0j5 : SpanFeatureComponent (atomOwner ⟨5954,by decide⟩) 129 (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) (⟨459218053,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5954_0_0v (by simp) n5954_0_0t5
private theorem n5954_0_0j6 : SpanFeatureComponent (atomOwner ⟨5954,by decide⟩) 129 (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) (⟨459218053,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5954_0_0v (fun _ => activeSpan129) n5954_0_0t6
private theorem n5954_0_0j7 : SpanFeatureComponent (atomOwner ⟨5954,by decide⟩) 129 (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) (⟨459218053,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5954_0_0v (by simp) n5954_0_0t7
private theorem n5954_0_0j8 : SpanFeatureComponent (atomOwner ⟨5954,by decide⟩) 129 (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) (⟨459218053,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5954_0_0v (by simp) n5954_0_0t8
private theorem n5954_0_0j9 : SpanFeatureComponent (atomOwner ⟨5954,by decide⟩) 129 (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) (⟨459218053,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5954_0_0v (by simp) n5954_0_0t9
private theorem n5954_0_0j4 : SpanFeatureComponent (atomOwner ⟨5954,by decide⟩) 129 (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) (⟨459218053,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5954_valid endpointValue5955_valid endpointPass5954_4
private theorem n5954_0_0j10 : SpanFeatureComponent (atomOwner ⟨5954,by decide⟩) 129 (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) (⟨459218053,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5954_valid endpointValue5955_valid endpointPass5954_10
theorem atomReplay5954 : Numerics.SpanFeatureBounds (atomOwner ⟨5954,by decide⟩) (atomSpan ⟨5954,by decide⟩) (atomLeft ⟨5954,by decide⟩) (atomRight ⟨5954,by decide⟩) := by
  have hs : atomSpan ⟨5954,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5954,by decide⟩ = (⟨5877914281,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5954,by decide⟩ = (⟨459218053,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5954_0_0j0
  · exact n5954_0_0j1
  · exact n5954_0_0j2
  · exact n5954_0_0j3
  · exact n5954_0_0j4
  · exact n5954_0_0j5
  · exact n5954_0_0j6
  · exact n5954_0_0j7
  · exact n5954_0_0j8
  · exact n5954_0_0j9
  · exact n5954_0_0j10
private theorem n5955_0_0j0 : SpanFeatureComponent (atomOwner ⟨5955,by decide⟩) 129 (⟨459218053,707788800,by decide,by decide⟩ : ℚ) (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5955_0_0v (by simp) n5955_0_0t0
private theorem n5955_0_0j1 : SpanFeatureComponent (atomOwner ⟨5955,by decide⟩) 129 (⟨459218053,707788800,by decide,by decide⟩ : ℚ) (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5955_0_0v (by simp) n5955_0_0t1
private theorem n5955_0_0j2 : SpanFeatureComponent (atomOwner ⟨5955,by decide⟩) 129 (⟨459218053,707788800,by decide,by decide⟩ : ℚ) (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5955_0_0v (by simp) n5955_0_0t2
private theorem n5955_0_0j3 : SpanFeatureComponent (atomOwner ⟨5955,by decide⟩) 129 (⟨459218053,707788800,by decide,by decide⟩ : ℚ) (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5955_0_0v (by simp) n5955_0_0t3
private theorem n5955_0_0j5 : SpanFeatureComponent (atomOwner ⟨5955,by decide⟩) 129 (⟨459218053,707788800,by decide,by decide⟩ : ℚ) (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5955_0_0v (by simp) n5955_0_0t5
private theorem n5955_0_0j6 : SpanFeatureComponent (atomOwner ⟨5955,by decide⟩) 129 (⟨459218053,707788800,by decide,by decide⟩ : ℚ) (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5955_0_0v (fun _ => activeSpan129) n5955_0_0t6
private theorem n5955_0_0j7 : SpanFeatureComponent (atomOwner ⟨5955,by decide⟩) 129 (⟨459218053,707788800,by decide,by decide⟩ : ℚ) (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5955_0_0v (by simp) n5955_0_0t7
private theorem n5955_0_0j8 : SpanFeatureComponent (atomOwner ⟨5955,by decide⟩) 129 (⟨459218053,707788800,by decide,by decide⟩ : ℚ) (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5955_0_0v (by simp) n5955_0_0t8
private theorem n5955_0_0j9 : SpanFeatureComponent (atomOwner ⟨5955,by decide⟩) 129 (⟨459218053,707788800,by decide,by decide⟩ : ℚ) (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5955_0_0v (by simp) n5955_0_0t9
private theorem n5955_0_0j4 : SpanFeatureComponent (atomOwner ⟨5955,by decide⟩) 129 (⟨459218053,707788800,by decide,by decide⟩ : ℚ) (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5955_valid endpointValue5956_valid endpointPass5955_4
private theorem n5955_0_0j10 : SpanFeatureComponent (atomOwner ⟨5955,by decide⟩) 129 (⟨459218053,707788800,by decide,by decide⟩ : ℚ) (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5955_valid endpointValue5956_valid endpointPass5955_10
theorem atomReplay5955 : Numerics.SpanFeatureBounds (atomOwner ⟨5955,by decide⟩) (atomSpan ⟨5955,by decide⟩) (atomLeft ⟨5955,by decide⟩) (atomRight ⟨5955,by decide⟩) := by
  have hs : atomSpan ⟨5955,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5955,by decide⟩ = (⟨459218053,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5955,by decide⟩ = (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5955_0_0j0
  · exact n5955_0_0j1
  · exact n5955_0_0j2
  · exact n5955_0_0j3
  · exact n5955_0_0j4
  · exact n5955_0_0j5
  · exact n5955_0_0j6
  · exact n5955_0_0j7
  · exact n5955_0_0j8
  · exact n5955_0_0j9
  · exact n5955_0_0j10
private theorem n5956_0_0j0 : SpanFeatureComponent (atomOwner ⟨5956,by decide⟩) 129 (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5956_0_0v (by simp) n5956_0_0t0
private theorem n5956_0_0j1 : SpanFeatureComponent (atomOwner ⟨5956,by decide⟩) 129 (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5956_0_0v (by simp) n5956_0_0t1
private theorem n5956_0_0j2 : SpanFeatureComponent (atomOwner ⟨5956,by decide⟩) 129 (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5956_0_0v (by simp) n5956_0_0t2
private theorem n5956_0_0j3 : SpanFeatureComponent (atomOwner ⟨5956,by decide⟩) 129 (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5956_0_0v (by simp) n5956_0_0t3
private theorem n5956_0_0j5 : SpanFeatureComponent (atomOwner ⟨5956,by decide⟩) 129 (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5956_0_0v (by simp) n5956_0_0t5
private theorem n5956_0_0j6 : SpanFeatureComponent (atomOwner ⟨5956,by decide⟩) 129 (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5956_0_0v (fun _ => activeSpan129) n5956_0_0t6
private theorem n5956_0_0j7 : SpanFeatureComponent (atomOwner ⟨5956,by decide⟩) 129 (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5956_0_0v (by simp) n5956_0_0t7
private theorem n5956_0_0j8 : SpanFeatureComponent (atomOwner ⟨5956,by decide⟩) 129 (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5956_0_0v (by simp) n5956_0_0t8
private theorem n5956_0_0j9 : SpanFeatureComponent (atomOwner ⟨5956,by decide⟩) 129 (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5956_0_0v (by simp) n5956_0_0t9
private theorem n5956_0_0j4 : SpanFeatureComponent (atomOwner ⟨5956,by decide⟩) 129 (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5956_valid endpointValue5957_valid endpointPass5956_4
private theorem n5956_0_0j10 : SpanFeatureComponent (atomOwner ⟨5956,by decide⟩) 129 (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5956_valid endpointValue5957_valid endpointPass5956_10
theorem atomReplay5956 : Numerics.SpanFeatureBounds (atomOwner ⟨5956,by decide⟩) (atomSpan ⟨5956,by decide⟩) (atomLeft ⟨5956,by decide⟩) (atomRight ⟨5956,by decide⟩) := by
  have hs : atomSpan ⟨5956,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5956,by decide⟩ = (⟨1088531057,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5956,by decide⟩ = (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5956_0_0j0
  · exact n5956_0_0j1
  · exact n5956_0_0j2
  · exact n5956_0_0j3
  · exact n5956_0_0j4
  · exact n5956_0_0j5
  · exact n5956_0_0j6
  · exact n5956_0_0j7
  · exact n5956_0_0j8
  · exact n5956_0_0j9
  · exact n5956_0_0j10
private theorem n5957_0_0j0 : SpanFeatureComponent (atomOwner ⟨5957,by decide⟩) 129 (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5957_0_0v (by simp) n5957_0_0t0
private theorem n5957_0_0j1 : SpanFeatureComponent (atomOwner ⟨5957,by decide⟩) 129 (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5957_0_0v (by simp) n5957_0_0t1
private theorem n5957_0_0j2 : SpanFeatureComponent (atomOwner ⟨5957,by decide⟩) 129 (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5957_0_0v (by simp) n5957_0_0t2
private theorem n5957_0_0j3 : SpanFeatureComponent (atomOwner ⟨5957,by decide⟩) 129 (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5957_0_0v (by simp) n5957_0_0t3
private theorem n5957_0_0j5 : SpanFeatureComponent (atomOwner ⟨5957,by decide⟩) 129 (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5957_0_0v (by simp) n5957_0_0t5
private theorem n5957_0_0j6 : SpanFeatureComponent (atomOwner ⟨5957,by decide⟩) 129 (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5957_0_0v (fun _ => activeSpan129) n5957_0_0t6
private theorem n5957_0_0j7 : SpanFeatureComponent (atomOwner ⟨5957,by decide⟩) 129 (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5957_0_0v (by simp) n5957_0_0t7
private theorem n5957_0_0j8 : SpanFeatureComponent (atomOwner ⟨5957,by decide⟩) 129 (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5957_0_0v (by simp) n5957_0_0t8
private theorem n5957_0_0j9 : SpanFeatureComponent (atomOwner ⟨5957,by decide⟩) 129 (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5957_0_0v (by simp) n5957_0_0t9
private theorem n5957_0_0j4 : SpanFeatureComponent (atomOwner ⟨5957,by decide⟩) 129 (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5957_valid endpointValue5958_valid endpointPass5957_4
private theorem n5957_0_0j10 : SpanFeatureComponent (atomOwner ⟨5957,by decide⟩) 129 (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5957_valid endpointValue5958_valid endpointPass5957_10
theorem atomReplay5957 : Numerics.SpanFeatureBounds (atomOwner ⟨5957,by decide⟩) (atomSpan ⟨5957,by decide⟩) (atomLeft ⟨5957,by decide⟩) (atomRight ⟨5957,by decide⟩) := by
  have hs : atomSpan ⟨5957,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5957,by decide⟩ = (⟨734768021,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5957,by decide⟩ = (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5957_0_0j0
  · exact n5957_0_0j1
  · exact n5957_0_0j2
  · exact n5957_0_0j3
  · exact n5957_0_0j4
  · exact n5957_0_0j5
  · exact n5957_0_0j6
  · exact n5957_0_0j7
  · exact n5957_0_0j8
  · exact n5957_0_0j9
  · exact n5957_0_0j10
private theorem n5958_0_0j0 : SpanFeatureComponent (atomOwner ⟨5958,by decide⟩) 129 (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) (⟨53153,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5958_0_0v (by simp) n5958_0_0t0
private theorem n5958_0_0j1 : SpanFeatureComponent (atomOwner ⟨5958,by decide⟩) 129 (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) (⟨53153,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5958_0_0v (by simp) n5958_0_0t1
private theorem n5958_0_0j2 : SpanFeatureComponent (atomOwner ⟨5958,by decide⟩) 129 (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) (⟨53153,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5958_0_0v (by simp) n5958_0_0t2
private theorem n5958_0_0j3 : SpanFeatureComponent (atomOwner ⟨5958,by decide⟩) 129 (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) (⟨53153,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5958_0_0v (by simp) n5958_0_0t3
private theorem n5958_0_0j5 : SpanFeatureComponent (atomOwner ⟨5958,by decide⟩) 129 (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) (⟨53153,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5958_0_0v (by simp) n5958_0_0t5
private theorem n5958_0_0j6 : SpanFeatureComponent (atomOwner ⟨5958,by decide⟩) 129 (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) (⟨53153,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5958_0_0v (fun _ => activeSpan129) n5958_0_0t6
private theorem n5958_0_0j7 : SpanFeatureComponent (atomOwner ⟨5958,by decide⟩) 129 (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) (⟨53153,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5958_0_0v (by simp) n5958_0_0t7
private theorem n5958_0_0j8 : SpanFeatureComponent (atomOwner ⟨5958,by decide⟩) 129 (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) (⟨53153,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5958_0_0v (by simp) n5958_0_0t8
private theorem n5958_0_0j9 : SpanFeatureComponent (atomOwner ⟨5958,by decide⟩) 129 (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) (⟨53153,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5958_0_0v (by simp) n5958_0_0t9
private theorem n5958_0_0j4 : SpanFeatureComponent (atomOwner ⟨5958,by decide⟩) 129 (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) (⟨53153,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5958_valid endpointValue5959_valid endpointPass5958_4
private theorem n5958_0_0j10 : SpanFeatureComponent (atomOwner ⟨5958,by decide⟩) 129 (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) (⟨53153,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5958_valid endpointValue5959_valid endpointPass5958_10
theorem atomReplay5958 : Numerics.SpanFeatureBounds (atomOwner ⟨5958,by decide⟩) (atomSpan ⟨5958,by decide⟩) (atomLeft ⟨5958,by decide⟩) (atomRight ⟨5958,by decide⟩) := by
  have hs : atomSpan ⟨5958,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5958,by decide⟩ = (⟨29391102289,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5958,by decide⟩ = (⟨53153,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5958_0_0j0
  · exact n5958_0_0j1
  · exact n5958_0_0j2
  · exact n5958_0_0j3
  · exact n5958_0_0j4
  · exact n5958_0_0j5
  · exact n5958_0_0j6
  · exact n5958_0_0j7
  · exact n5958_0_0j8
  · exact n5958_0_0j9
  · exact n5958_0_0j10
private theorem n5959_0_0j0 : SpanFeatureComponent (atomOwner ⟨5959,by decide⟩) 129 (⟨53153,81920,by decide,by decide⟩ : ℚ) (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5959_0_0v (by simp) n5959_0_0t0
private theorem n5959_0_0j1 : SpanFeatureComponent (atomOwner ⟨5959,by decide⟩) 129 (⟨53153,81920,by decide,by decide⟩ : ℚ) (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5959_0_0v (by simp) n5959_0_0t1
private theorem n5959_0_0j2 : SpanFeatureComponent (atomOwner ⟨5959,by decide⟩) 129 (⟨53153,81920,by decide,by decide⟩ : ℚ) (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5959_0_0v (by simp) n5959_0_0t2
private theorem n5959_0_0j3 : SpanFeatureComponent (atomOwner ⟨5959,by decide⟩) 129 (⟨53153,81920,by decide,by decide⟩ : ℚ) (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5959_0_0v (by simp) n5959_0_0t3
private theorem n5959_0_0j5 : SpanFeatureComponent (atomOwner ⟨5959,by decide⟩) 129 (⟨53153,81920,by decide,by decide⟩ : ℚ) (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5959_0_0v (by simp) n5959_0_0t5
private theorem n5959_0_0j6 : SpanFeatureComponent (atomOwner ⟨5959,by decide⟩) 129 (⟨53153,81920,by decide,by decide⟩ : ℚ) (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5959_0_0v (fun _ => activeSpan129) n5959_0_0t6
private theorem n5959_0_0j7 : SpanFeatureComponent (atomOwner ⟨5959,by decide⟩) 129 (⟨53153,81920,by decide,by decide⟩ : ℚ) (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5959_0_0v (by simp) n5959_0_0t7
private theorem n5959_0_0j8 : SpanFeatureComponent (atomOwner ⟨5959,by decide⟩) 129 (⟨53153,81920,by decide,by decide⟩ : ℚ) (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5959_0_0v (by simp) n5959_0_0t8
private theorem n5959_0_0j9 : SpanFeatureComponent (atomOwner ⟨5959,by decide⟩) 129 (⟨53153,81920,by decide,by decide⟩ : ℚ) (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5959_0_0v (by simp) n5959_0_0t9
private theorem n5959_0_0j4 : SpanFeatureComponent (atomOwner ⟨5959,by decide⟩) 129 (⟨53153,81920,by decide,by decide⟩ : ℚ) (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5959_valid endpointValue5960_valid endpointPass5959_4
private theorem n5959_0_0j10 : SpanFeatureComponent (atomOwner ⟨5959,by decide⟩) 129 (⟨53153,81920,by decide,by decide⟩ : ℚ) (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5959_valid endpointValue5960_valid endpointPass5959_10
theorem atomReplay5959 : Numerics.SpanFeatureBounds (atomOwner ⟨5959,by decide⟩) (atomSpan ⟨5959,by decide⟩) (atomLeft ⟨5959,by decide⟩) (atomRight ⟨5959,by decide⟩) := by
  have hs : atomSpan ⟨5959,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5959,by decide⟩ = (⟨53153,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5959,by decide⟩ = (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5959_0_0j0
  · exact n5959_0_0j1
  · exact n5959_0_0j2
  · exact n5959_0_0j3
  · exact n5959_0_0j4
  · exact n5959_0_0j5
  · exact n5959_0_0j6
  · exact n5959_0_0j7
  · exact n5959_0_0j8
  · exact n5959_0_0j9
  · exact n5959_0_0j10
private theorem n5960_0_0j0 : SpanFeatureComponent (atomOwner ⟨5960,by decide⟩) 129 (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5960_0_0v (by simp) n5960_0_0t0
private theorem n5960_0_0j1 : SpanFeatureComponent (atomOwner ⟨5960,by decide⟩) 129 (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5960_0_0v (by simp) n5960_0_0t1
private theorem n5960_0_0j2 : SpanFeatureComponent (atomOwner ⟨5960,by decide⟩) 129 (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5960_0_0v (by simp) n5960_0_0t2
private theorem n5960_0_0j3 : SpanFeatureComponent (atomOwner ⟨5960,by decide⟩) 129 (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5960_0_0v (by simp) n5960_0_0t3
private theorem n5960_0_0j5 : SpanFeatureComponent (atomOwner ⟨5960,by decide⟩) 129 (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5960_0_0v (by simp) n5960_0_0t5
private theorem n5960_0_0j6 : SpanFeatureComponent (atomOwner ⟨5960,by decide⟩) 129 (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5960_0_0v (fun _ => activeSpan129) n5960_0_0t6
private theorem n5960_0_0j7 : SpanFeatureComponent (atomOwner ⟨5960,by decide⟩) 129 (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5960_0_0v (by simp) n5960_0_0t7
private theorem n5960_0_0j8 : SpanFeatureComponent (atomOwner ⟨5960,by decide⟩) 129 (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5960_0_0v (by simp) n5960_0_0t8
private theorem n5960_0_0j9 : SpanFeatureComponent (atomOwner ⟨5960,by decide⟩) 129 (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5960_0_0v (by simp) n5960_0_0t9
private theorem n5960_0_0j4 : SpanFeatureComponent (atomOwner ⟨5960,by decide⟩) 129 (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5960_valid endpointValue5961_valid endpointPass5960_4
private theorem n5960_0_0j10 : SpanFeatureComponent (atomOwner ⟨5960,by decide⟩) 129 (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5960_valid endpointValue5961_valid endpointPass5960_10
theorem atomReplay5960 : Numerics.SpanFeatureBounds (atomOwner ⟨5960,by decide⟩) (atomSpan ⟨5960,by decide⟩) (atomLeft ⟨5960,by decide⟩) (atomRight ⟨5960,by decide⟩) := by
  have hs : atomSpan ⟨5960,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5960,by decide⟩ = (⟨29391862607,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5960,by decide⟩ = (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5960_0_0j0
  · exact n5960_0_0j1
  · exact n5960_0_0j2
  · exact n5960_0_0j3
  · exact n5960_0_0j4
  · exact n5960_0_0j5
  · exact n5960_0_0j6
  · exact n5960_0_0j7
  · exact n5960_0_0j8
  · exact n5960_0_0j9
  · exact n5960_0_0j10
private theorem n5961_0_0j0 : SpanFeatureComponent (atomOwner ⟨5961,by decide⟩) 129 (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) (⟨217723107,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5961_0_0v (by simp) n5961_0_0t0
private theorem n5961_0_0j1 : SpanFeatureComponent (atomOwner ⟨5961,by decide⟩) 129 (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) (⟨217723107,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5961_0_0v (by simp) n5961_0_0t1
private theorem n5961_0_0j2 : SpanFeatureComponent (atomOwner ⟨5961,by decide⟩) 129 (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) (⟨217723107,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5961_0_0v (by simp) n5961_0_0t2
private theorem n5961_0_0j3 : SpanFeatureComponent (atomOwner ⟨5961,by decide⟩) 129 (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) (⟨217723107,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5961_0_0v (by simp) n5961_0_0t3
private theorem n5961_0_0j5 : SpanFeatureComponent (atomOwner ⟨5961,by decide⟩) 129 (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) (⟨217723107,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5961_0_0v (by simp) n5961_0_0t5
private theorem n5961_0_0j6 : SpanFeatureComponent (atomOwner ⟨5961,by decide⟩) 129 (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) (⟨217723107,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5961_0_0v (fun _ => activeSpan129) n5961_0_0t6
private theorem n5961_0_0j7 : SpanFeatureComponent (atomOwner ⟨5961,by decide⟩) 129 (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) (⟨217723107,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5961_0_0v (by simp) n5961_0_0t7
private theorem n5961_0_0j8 : SpanFeatureComponent (atomOwner ⟨5961,by decide⟩) 129 (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) (⟨217723107,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5961_0_0v (by simp) n5961_0_0t8
private theorem n5961_0_0j9 : SpanFeatureComponent (atomOwner ⟨5961,by decide⟩) 129 (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) (⟨217723107,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5961_0_0v (by simp) n5961_0_0t9
private theorem n5961_0_0j4 : SpanFeatureComponent (atomOwner ⟨5961,by decide⟩) 129 (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) (⟨217723107,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5961_valid endpointValue5962_valid endpointPass5961_4
private theorem n5961_0_0j10 : SpanFeatureComponent (atomOwner ⟨5961,by decide⟩) 129 (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) (⟨217723107,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5961_valid endpointValue5962_valid endpointPass5961_10
theorem atomReplay5961 : Numerics.SpanFeatureBounds (atomOwner ⟨5961,by decide⟩) (atomSpan ⟨5961,by decide⟩) (atomLeft ⟨5961,by decide⟩) (atomRight ⟨5961,by decide⟩) := by
  have hs : atomSpan ⟨5961,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5961,by decide⟩ = (⟨3674030183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5961,by decide⟩ = (⟨217723107,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5961_0_0j0
  · exact n5961_0_0j1
  · exact n5961_0_0j2
  · exact n5961_0_0j3
  · exact n5961_0_0j4
  · exact n5961_0_0j5
  · exact n5961_0_0j6
  · exact n5961_0_0j7
  · exact n5961_0_0j8
  · exact n5961_0_0j9
  · exact n5961_0_0j10
private theorem n5962_0_0j0 : SpanFeatureComponent (atomOwner ⟨5962,by decide⟩) 129 (⟨217723107,335544320,by decide,by decide⟩ : ℚ) (⟨459265571,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5962_0_0v (by simp) n5962_0_0t0
private theorem n5962_0_0j1 : SpanFeatureComponent (atomOwner ⟨5962,by decide⟩) 129 (⟨217723107,335544320,by decide,by decide⟩ : ℚ) (⟨459265571,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5962_0_0v (by simp) n5962_0_0t1
private theorem n5962_0_0j2 : SpanFeatureComponent (atomOwner ⟨5962,by decide⟩) 129 (⟨217723107,335544320,by decide,by decide⟩ : ℚ) (⟨459265571,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5962_0_0v (by simp) n5962_0_0t2
private theorem n5962_0_0j3 : SpanFeatureComponent (atomOwner ⟨5962,by decide⟩) 129 (⟨217723107,335544320,by decide,by decide⟩ : ℚ) (⟨459265571,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5962_0_0v (by simp) n5962_0_0t3
private theorem n5962_0_0j5 : SpanFeatureComponent (atomOwner ⟨5962,by decide⟩) 129 (⟨217723107,335544320,by decide,by decide⟩ : ℚ) (⟨459265571,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5962_0_0v (by simp) n5962_0_0t5
private theorem n5962_0_0j6 : SpanFeatureComponent (atomOwner ⟨5962,by decide⟩) 129 (⟨217723107,335544320,by decide,by decide⟩ : ℚ) (⟨459265571,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5962_0_0v (fun _ => activeSpan129) n5962_0_0t6
private theorem n5962_0_0j7 : SpanFeatureComponent (atomOwner ⟨5962,by decide⟩) 129 (⟨217723107,335544320,by decide,by decide⟩ : ℚ) (⟨459265571,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5962_0_0v (by simp) n5962_0_0t7
private theorem n5962_0_0j8 : SpanFeatureComponent (atomOwner ⟨5962,by decide⟩) 129 (⟨217723107,335544320,by decide,by decide⟩ : ℚ) (⟨459265571,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5962_0_0v (by simp) n5962_0_0t8
private theorem n5962_0_0j9 : SpanFeatureComponent (atomOwner ⟨5962,by decide⟩) 129 (⟨217723107,335544320,by decide,by decide⟩ : ℚ) (⟨459265571,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5962_0_0v (by simp) n5962_0_0t9
private theorem n5962_0_0j4 : SpanFeatureComponent (atomOwner ⟨5962,by decide⟩) 129 (⟨217723107,335544320,by decide,by decide⟩ : ℚ) (⟨459265571,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5962_valid endpointValue5963_valid endpointPass5962_4
private theorem n5962_0_0j10 : SpanFeatureComponent (atomOwner ⟨5962,by decide⟩) 129 (⟨217723107,335544320,by decide,by decide⟩ : ℚ) (⟨459265571,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5962_valid endpointValue5963_valid endpointPass5962_10
theorem atomReplay5962 : Numerics.SpanFeatureBounds (atomOwner ⟨5962,by decide⟩) (atomSpan ⟨5962,by decide⟩) (atomLeft ⟨5962,by decide⟩) (atomRight ⟨5962,by decide⟩) := by
  have hs : atomSpan ⟨5962,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5962,by decide⟩ = (⟨217723107,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5962,by decide⟩ = (⟨459265571,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5962_0_0j0
  · exact n5962_0_0j1
  · exact n5962_0_0j2
  · exact n5962_0_0j3
  · exact n5962_0_0j4
  · exact n5962_0_0j5
  · exact n5962_0_0j6
  · exact n5962_0_0j7
  · exact n5962_0_0j8
  · exact n5962_0_0j9
  · exact n5962_0_0j10
private theorem n5963_0_0j0 : SpanFeatureComponent (atomOwner ⟨5963,by decide⟩) 129 (⟨459265571,707788800,by decide,by decide⟩ : ℚ) (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5963_0_0v (by simp) n5963_0_0t0
private theorem n5963_0_0j1 : SpanFeatureComponent (atomOwner ⟨5963,by decide⟩) 129 (⟨459265571,707788800,by decide,by decide⟩ : ℚ) (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5963_0_0v (by simp) n5963_0_0t1
private theorem n5963_0_0j2 : SpanFeatureComponent (atomOwner ⟨5963,by decide⟩) 129 (⟨459265571,707788800,by decide,by decide⟩ : ℚ) (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5963_0_0v (by simp) n5963_0_0t2
private theorem n5963_0_0j3 : SpanFeatureComponent (atomOwner ⟨5963,by decide⟩) 129 (⟨459265571,707788800,by decide,by decide⟩ : ℚ) (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5963_0_0v (by simp) n5963_0_0t3
private theorem n5963_0_0j5 : SpanFeatureComponent (atomOwner ⟨5963,by decide⟩) 129 (⟨459265571,707788800,by decide,by decide⟩ : ℚ) (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5963_0_0v (by simp) n5963_0_0t5
private theorem n5963_0_0j6 : SpanFeatureComponent (atomOwner ⟨5963,by decide⟩) 129 (⟨459265571,707788800,by decide,by decide⟩ : ℚ) (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5963_0_0v (fun _ => activeSpan129) n5963_0_0t6
private theorem n5963_0_0j7 : SpanFeatureComponent (atomOwner ⟨5963,by decide⟩) 129 (⟨459265571,707788800,by decide,by decide⟩ : ℚ) (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5963_0_0v (by simp) n5963_0_0t7
private theorem n5963_0_0j8 : SpanFeatureComponent (atomOwner ⟨5963,by decide⟩) 129 (⟨459265571,707788800,by decide,by decide⟩ : ℚ) (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5963_0_0v (by simp) n5963_0_0t8
private theorem n5963_0_0j9 : SpanFeatureComponent (atomOwner ⟨5963,by decide⟩) 129 (⟨459265571,707788800,by decide,by decide⟩ : ℚ) (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5963_0_0v (by simp) n5963_0_0t9
private theorem n5963_0_0j4 : SpanFeatureComponent (atomOwner ⟨5963,by decide⟩) 129 (⟨459265571,707788800,by decide,by decide⟩ : ℚ) (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5963_valid endpointValue5964_valid endpointPass5963_4
private theorem n5963_0_0j10 : SpanFeatureComponent (atomOwner ⟨5963,by decide⟩) 129 (⟨459265571,707788800,by decide,by decide⟩ : ℚ) (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5963_valid endpointValue5964_valid endpointPass5963_10
theorem atomReplay5963 : Numerics.SpanFeatureBounds (atomOwner ⟨5963,by decide⟩) (atomSpan ⟨5963,by decide⟩) (atomLeft ⟨5963,by decide⟩) (atomRight ⟨5963,by decide⟩) := by
  have hs : atomSpan ⟨5963,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5963,by decide⟩ = (⟨459265571,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5963,by decide⟩ = (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5963_0_0j0
  · exact n5963_0_0j1
  · exact n5963_0_0j2
  · exact n5963_0_0j3
  · exact n5963_0_0j4
  · exact n5963_0_0j5
  · exact n5963_0_0j6
  · exact n5963_0_0j7
  · exact n5963_0_0j8
  · exact n5963_0_0j9
  · exact n5963_0_0j10
private theorem n5964_0_0j0 : SpanFeatureComponent (atomOwner ⟨5964,by decide⟩) 129 (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) (⟨136082167,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5964_0_0v (by simp) n5964_0_0t0
private theorem n5964_0_0j1 : SpanFeatureComponent (atomOwner ⟨5964,by decide⟩) 129 (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) (⟨136082167,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5964_0_0v (by simp) n5964_0_0t1
private theorem n5964_0_0j2 : SpanFeatureComponent (atomOwner ⟨5964,by decide⟩) 129 (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) (⟨136082167,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5964_0_0v (by simp) n5964_0_0t2
private theorem n5964_0_0j3 : SpanFeatureComponent (atomOwner ⟨5964,by decide⟩) 129 (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) (⟨136082167,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5964_0_0v (by simp) n5964_0_0t3
private theorem n5964_0_0j5 : SpanFeatureComponent (atomOwner ⟨5964,by decide⟩) 129 (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) (⟨136082167,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5964_0_0v (by simp) n5964_0_0t5
private theorem n5964_0_0j6 : SpanFeatureComponent (atomOwner ⟨5964,by decide⟩) 129 (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) (⟨136082167,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5964_0_0v (fun _ => activeSpan129) n5964_0_0t6
private theorem n5964_0_0j7 : SpanFeatureComponent (atomOwner ⟨5964,by decide⟩) 129 (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) (⟨136082167,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5964_0_0v (by simp) n5964_0_0t7
private theorem n5964_0_0j8 : SpanFeatureComponent (atomOwner ⟨5964,by decide⟩) 129 (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) (⟨136082167,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5964_0_0v (by simp) n5964_0_0t8
private theorem n5964_0_0j9 : SpanFeatureComponent (atomOwner ⟨5964,by decide⟩) 129 (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) (⟨136082167,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5964_0_0v (by simp) n5964_0_0t9
private theorem n5964_0_0j4 : SpanFeatureComponent (atomOwner ⟨5964,by decide⟩) 129 (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) (⟨136082167,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5964_valid endpointValue5965_valid endpointPass5964_4
private theorem n5964_0_0j10 : SpanFeatureComponent (atomOwner ⟨5964,by decide⟩) 129 (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) (⟨136082167,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5964_valid endpointValue5965_valid endpointPass5964_10
theorem atomReplay5964 : Numerics.SpanFeatureBounds (atomOwner ⟨5964,by decide⟩) (atomSpan ⟨5964,by decide⟩) (atomLeft ⟨5964,by decide⟩) (atomRight ⟨5964,by decide⟩) := by
  have hs : atomSpan ⟨5964,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5964,by decide⟩ = (⟨5878674551,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5964,by decide⟩ = (⟨136082167,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5964_0_0j0
  · exact n5964_0_0j1
  · exact n5964_0_0j2
  · exact n5964_0_0j3
  · exact n5964_0_0j4
  · exact n5964_0_0j5
  · exact n5964_0_0j6
  · exact n5964_0_0j7
  · exact n5964_0_0j8
  · exact n5964_0_0j9
  · exact n5964_0_0j10
private theorem n5965_0_0j0 : SpanFeatureComponent (atomOwner ⟨5965,by decide⟩) 129 (⟨136082167,209715200,by decide,by decide⟩ : ℚ) (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5965_0_0v (by simp) n5965_0_0t0
private theorem n5965_0_0j1 : SpanFeatureComponent (atomOwner ⟨5965,by decide⟩) 129 (⟨136082167,209715200,by decide,by decide⟩ : ℚ) (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5965_0_0v (by simp) n5965_0_0t1
private theorem n5965_0_0j2 : SpanFeatureComponent (atomOwner ⟨5965,by decide⟩) 129 (⟨136082167,209715200,by decide,by decide⟩ : ℚ) (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5965_0_0v (by simp) n5965_0_0t2
private theorem n5965_0_0j3 : SpanFeatureComponent (atomOwner ⟨5965,by decide⟩) 129 (⟨136082167,209715200,by decide,by decide⟩ : ℚ) (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5965_0_0v (by simp) n5965_0_0t3
private theorem n5965_0_0j5 : SpanFeatureComponent (atomOwner ⟨5965,by decide⟩) 129 (⟨136082167,209715200,by decide,by decide⟩ : ℚ) (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5965_0_0v (by simp) n5965_0_0t5
private theorem n5965_0_0j6 : SpanFeatureComponent (atomOwner ⟨5965,by decide⟩) 129 (⟨136082167,209715200,by decide,by decide⟩ : ℚ) (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5965_0_0v (fun _ => activeSpan129) n5965_0_0t6
private theorem n5965_0_0j7 : SpanFeatureComponent (atomOwner ⟨5965,by decide⟩) 129 (⟨136082167,209715200,by decide,by decide⟩ : ℚ) (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5965_0_0v (by simp) n5965_0_0t7
private theorem n5965_0_0j8 : SpanFeatureComponent (atomOwner ⟨5965,by decide⟩) 129 (⟨136082167,209715200,by decide,by decide⟩ : ℚ) (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5965_0_0v (by simp) n5965_0_0t8
private theorem n5965_0_0j9 : SpanFeatureComponent (atomOwner ⟨5965,by decide⟩) 129 (⟨136082167,209715200,by decide,by decide⟩ : ℚ) (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5965_0_0v (by simp) n5965_0_0t9
private theorem n5965_0_0j4 : SpanFeatureComponent (atomOwner ⟨5965,by decide⟩) 129 (⟨136082167,209715200,by decide,by decide⟩ : ℚ) (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5965_valid endpointValue5966_valid endpointPass5965_4
private theorem n5965_0_0j10 : SpanFeatureComponent (atomOwner ⟨5965,by decide⟩) 129 (⟨136082167,209715200,by decide,by decide⟩ : ℚ) (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5965_valid endpointValue5966_valid endpointPass5965_10
theorem atomReplay5965 : Numerics.SpanFeatureBounds (atomOwner ⟨5965,by decide⟩) (atomSpan ⟨5965,by decide⟩) (atomLeft ⟨5965,by decide⟩) (atomRight ⟨5965,by decide⟩) := by
  have hs : atomSpan ⟨5965,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5965,by decide⟩ = (⟨136082167,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5965,by decide⟩ = (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5965_0_0j0
  · exact n5965_0_0j1
  · exact n5965_0_0j2
  · exact n5965_0_0j3
  · exact n5965_0_0j4
  · exact n5965_0_0j5
  · exact n5965_0_0j6
  · exact n5965_0_0j7
  · exact n5965_0_0j8
  · exact n5965_0_0j9
  · exact n5965_0_0j10
private theorem n5966_0_0j0 : SpanFeatureComponent (atomOwner ⟨5966,by decide⟩) 129 (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) (⟨2296445,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5966_0_0v (by simp) n5966_0_0t0
private theorem n5966_0_0j1 : SpanFeatureComponent (atomOwner ⟨5966,by decide⟩) 129 (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) (⟨2296445,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5966_0_0v (by simp) n5966_0_0t1
private theorem n5966_0_0j2 : SpanFeatureComponent (atomOwner ⟨5966,by decide⟩) 129 (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) (⟨2296445,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5966_0_0v (by simp) n5966_0_0t2
private theorem n5966_0_0j3 : SpanFeatureComponent (atomOwner ⟨5966,by decide⟩) 129 (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) (⟨2296445,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5966_0_0v (by simp) n5966_0_0t3
private theorem n5966_0_0j5 : SpanFeatureComponent (atomOwner ⟨5966,by decide⟩) 129 (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) (⟨2296445,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5966_0_0v (by simp) n5966_0_0t5
private theorem n5966_0_0j6 : SpanFeatureComponent (atomOwner ⟨5966,by decide⟩) 129 (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) (⟨2296445,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5966_0_0v (fun _ => activeSpan129) n5966_0_0t6
private theorem n5966_0_0j7 : SpanFeatureComponent (atomOwner ⟨5966,by decide⟩) 129 (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) (⟨2296445,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5966_0_0v (by simp) n5966_0_0t7
private theorem n5966_0_0j8 : SpanFeatureComponent (atomOwner ⟨5966,by decide⟩) 129 (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) (⟨2296445,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5966_0_0v (by simp) n5966_0_0t8
private theorem n5966_0_0j9 : SpanFeatureComponent (atomOwner ⟨5966,by decide⟩) 129 (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) (⟨2296445,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5966_0_0v (by simp) n5966_0_0t9
private theorem n5966_0_0j4 : SpanFeatureComponent (atomOwner ⟨5966,by decide⟩) 129 (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) (⟨2296445,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5966_valid endpointValue5967_valid endpointPass5966_4
private theorem n5966_0_0j10 : SpanFeatureComponent (atomOwner ⟨5966,by decide⟩) 129 (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) (⟨2296445,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5966_valid endpointValue5967_valid endpointPass5966_10
theorem atomReplay5966 : Numerics.SpanFeatureBounds (atomOwner ⟨5966,by decide⟩) (atomSpan ⟨5966,by decide⟩) (atomLeft ⟨5966,by decide⟩) (atomRight ⟨5966,by decide⟩) := by
  have hs : atomSpan ⟨5966,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5966,by decide⟩ = (⟨29394122489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5966,by decide⟩ = (⟨2296445,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5966_0_0j0
  · exact n5966_0_0j1
  · exact n5966_0_0j2
  · exact n5966_0_0j3
  · exact n5966_0_0j4
  · exact n5966_0_0j5
  · exact n5966_0_0j6
  · exact n5966_0_0j7
  · exact n5966_0_0j8
  · exact n5966_0_0j9
  · exact n5966_0_0j10
private theorem n5967_0_0j0 : SpanFeatureComponent (atomOwner ⟨5967,by decide⟩) 129 (⟨2296445,3538944,by decide,by decide⟩ : ℚ) (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5967_0_0v (by simp) n5967_0_0t0
private theorem n5967_0_0j1 : SpanFeatureComponent (atomOwner ⟨5967,by decide⟩) 129 (⟨2296445,3538944,by decide,by decide⟩ : ℚ) (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5967_0_0v (by simp) n5967_0_0t1
private theorem n5967_0_0j2 : SpanFeatureComponent (atomOwner ⟨5967,by decide⟩) 129 (⟨2296445,3538944,by decide,by decide⟩ : ℚ) (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5967_0_0v (by simp) n5967_0_0t2
private theorem n5967_0_0j3 : SpanFeatureComponent (atomOwner ⟨5967,by decide⟩) 129 (⟨2296445,3538944,by decide,by decide⟩ : ℚ) (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5967_0_0v (by simp) n5967_0_0t3
private theorem n5967_0_0j5 : SpanFeatureComponent (atomOwner ⟨5967,by decide⟩) 129 (⟨2296445,3538944,by decide,by decide⟩ : ℚ) (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5967_0_0v (by simp) n5967_0_0t5
private theorem n5967_0_0j6 : SpanFeatureComponent (atomOwner ⟨5967,by decide⟩) 129 (⟨2296445,3538944,by decide,by decide⟩ : ℚ) (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5967_0_0v (fun _ => activeSpan129) n5967_0_0t6
private theorem n5967_0_0j7 : SpanFeatureComponent (atomOwner ⟨5967,by decide⟩) 129 (⟨2296445,3538944,by decide,by decide⟩ : ℚ) (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5967_0_0v (by simp) n5967_0_0t7
private theorem n5967_0_0j8 : SpanFeatureComponent (atomOwner ⟨5967,by decide⟩) 129 (⟨2296445,3538944,by decide,by decide⟩ : ℚ) (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5967_0_0v (by simp) n5967_0_0t8
private theorem n5967_0_0j9 : SpanFeatureComponent (atomOwner ⟨5967,by decide⟩) 129 (⟨2296445,3538944,by decide,by decide⟩ : ℚ) (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5967_0_0v (by simp) n5967_0_0t9
private theorem n5967_0_0j4 : SpanFeatureComponent (atomOwner ⟨5967,by decide⟩) 129 (⟨2296445,3538944,by decide,by decide⟩ : ℚ) (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5967_valid endpointValue5968_valid endpointPass5967_4
private theorem n5967_0_0j10 : SpanFeatureComponent (atomOwner ⟨5967,by decide⟩) 129 (⟨2296445,3538944,by decide,by decide⟩ : ℚ) (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5967_valid endpointValue5968_valid endpointPass5967_10
theorem atomReplay5967 : Numerics.SpanFeatureBounds (atomOwner ⟨5967,by decide⟩) (atomSpan ⟨5967,by decide⟩) (atomLeft ⟨5967,by decide⟩) (atomRight ⟨5967,by decide⟩) := by
  have hs : atomSpan ⟨5967,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5967,by decide⟩ = (⟨2296445,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5967,by decide⟩ = (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5967_0_0j0
  · exact n5967_0_0j1
  · exact n5967_0_0j2
  · exact n5967_0_0j3
  · exact n5967_0_0j4
  · exact n5967_0_0j5
  · exact n5967_0_0j6
  · exact n5967_0_0j7
  · exact n5967_0_0j8
  · exact n5967_0_0j9
  · exact n5967_0_0j10
private theorem n5968_0_0j0 : SpanFeatureComponent (atomOwner ⟨5968,by decide⟩) 129 (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5968_0_0v (by simp) n5968_0_0t0
private theorem n5968_0_0j1 : SpanFeatureComponent (atomOwner ⟨5968,by decide⟩) 129 (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5968_0_0v (by simp) n5968_0_0t1
private theorem n5968_0_0j2 : SpanFeatureComponent (atomOwner ⟨5968,by decide⟩) 129 (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5968_0_0v (by simp) n5968_0_0t2
private theorem n5968_0_0j3 : SpanFeatureComponent (atomOwner ⟨5968,by decide⟩) 129 (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5968_0_0v (by simp) n5968_0_0t3
private theorem n5968_0_0j5 : SpanFeatureComponent (atomOwner ⟨5968,by decide⟩) 129 (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5968_0_0v (by simp) n5968_0_0t5
private theorem n5968_0_0j6 : SpanFeatureComponent (atomOwner ⟨5968,by decide⟩) 129 (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5968_0_0v (fun _ => activeSpan129) n5968_0_0t6
private theorem n5968_0_0j7 : SpanFeatureComponent (atomOwner ⟨5968,by decide⟩) 129 (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5968_0_0v (by simp) n5968_0_0t7
private theorem n5968_0_0j8 : SpanFeatureComponent (atomOwner ⟨5968,by decide⟩) 129 (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5968_0_0v (by simp) n5968_0_0t8
private theorem n5968_0_0j9 : SpanFeatureComponent (atomOwner ⟨5968,by decide⟩) 129 (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5968_0_0v (by simp) n5968_0_0t9
private theorem n5968_0_0j4 : SpanFeatureComponent (atomOwner ⟨5968,by decide⟩) 129 (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5968_valid endpointValue5969_valid endpointPass5968_4
private theorem n5968_0_0j10 : SpanFeatureComponent (atomOwner ⟨5968,by decide⟩) 129 (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5968_valid endpointValue5969_valid endpointPass5968_10
theorem atomReplay5968 : Numerics.SpanFeatureBounds (atomOwner ⟨5968,by decide⟩) (atomSpan ⟨5968,by decide⟩) (atomLeft ⟨5968,by decide⟩) (atomRight ⟨5968,by decide⟩) := by
  have hs : atomSpan ⟨5968,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5968,by decide⟩ = (⟨1088698837,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5968,by decide⟩ = (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5968_0_0j0
  · exact n5968_0_0j1
  · exact n5968_0_0j2
  · exact n5968_0_0j3
  · exact n5968_0_0j4
  · exact n5968_0_0j5
  · exact n5968_0_0j6
  · exact n5968_0_0j7
  · exact n5968_0_0j8
  · exact n5968_0_0j9
  · exact n5968_0_0j10
private theorem n5969_0_0j0 : SpanFeatureComponent (atomOwner ⟨5969,by decide⟩) 129 (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5969_0_0v (by simp) n5969_0_0t0
private theorem n5969_0_0j1 : SpanFeatureComponent (atomOwner ⟨5969,by decide⟩) 129 (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5969_0_0v (by simp) n5969_0_0t1
private theorem n5969_0_0j2 : SpanFeatureComponent (atomOwner ⟨5969,by decide⟩) 129 (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5969_0_0v (by simp) n5969_0_0t2
private theorem n5969_0_0j3 : SpanFeatureComponent (atomOwner ⟨5969,by decide⟩) 129 (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5969_0_0v (by simp) n5969_0_0t3
private theorem n5969_0_0j5 : SpanFeatureComponent (atomOwner ⟨5969,by decide⟩) 129 (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5969_0_0v (by simp) n5969_0_0t5
private theorem n5969_0_0j6 : SpanFeatureComponent (atomOwner ⟨5969,by decide⟩) 129 (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5969_0_0v (fun _ => activeSpan129) n5969_0_0t6
private theorem n5969_0_0j7 : SpanFeatureComponent (atomOwner ⟨5969,by decide⟩) 129 (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5969_0_0v (by simp) n5969_0_0t7
private theorem n5969_0_0j8 : SpanFeatureComponent (atomOwner ⟨5969,by decide⟩) 129 (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5969_0_0v (by simp) n5969_0_0t8
private theorem n5969_0_0j9 : SpanFeatureComponent (atomOwner ⟨5969,by decide⟩) 129 (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5969_0_0v (by simp) n5969_0_0t9
private theorem n5969_0_0j4 : SpanFeatureComponent (atomOwner ⟨5969,by decide⟩) 129 (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5969_valid endpointValue5970_valid endpointPass5969_4
private theorem n5969_0_0j10 : SpanFeatureComponent (atomOwner ⟨5969,by decide⟩) 129 (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5969_valid endpointValue5970_valid endpointPass5969_10
theorem atomReplay5969 : Numerics.SpanFeatureBounds (atomOwner ⟨5969,by decide⟩) (atomSpan ⟨5969,by decide⟩) (atomLeft ⟨5969,by decide⟩) (atomRight ⟨5969,by decide⟩) := by
  have hs : atomSpan ⟨5969,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5969,by decide⟩ = (⟨734881007,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5969,by decide⟩ = (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5969_0_0j0
  · exact n5969_0_0j1
  · exact n5969_0_0j2
  · exact n5969_0_0j3
  · exact n5969_0_0j4
  · exact n5969_0_0j5
  · exact n5969_0_0j6
  · exact n5969_0_0j7
  · exact n5969_0_0j8
  · exact n5969_0_0j9
  · exact n5969_0_0j10
private theorem n5970_0_0j0 : SpanFeatureComponent (atomOwner ⟨5970,by decide⟩) 129 (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) (⟨17011563,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5970_0_0v (by simp) n5970_0_0t0
private theorem n5970_0_0j1 : SpanFeatureComponent (atomOwner ⟨5970,by decide⟩) 129 (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) (⟨17011563,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5970_0_0v (by simp) n5970_0_0t1
private theorem n5970_0_0j2 : SpanFeatureComponent (atomOwner ⟨5970,by decide⟩) 129 (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) (⟨17011563,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5970_0_0v (by simp) n5970_0_0t2
private theorem n5970_0_0j3 : SpanFeatureComponent (atomOwner ⟨5970,by decide⟩) 129 (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) (⟨17011563,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5970_0_0v (by simp) n5970_0_0t3
private theorem n5970_0_0j5 : SpanFeatureComponent (atomOwner ⟨5970,by decide⟩) 129 (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) (⟨17011563,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5970_0_0v (by simp) n5970_0_0t5
private theorem n5970_0_0j6 : SpanFeatureComponent (atomOwner ⟨5970,by decide⟩) 129 (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) (⟨17011563,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5970_0_0v (fun _ => activeSpan129) n5970_0_0t6
private theorem n5970_0_0j7 : SpanFeatureComponent (atomOwner ⟨5970,by decide⟩) 129 (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) (⟨17011563,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5970_0_0v (by simp) n5970_0_0t7
private theorem n5970_0_0j8 : SpanFeatureComponent (atomOwner ⟨5970,by decide⟩) 129 (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) (⟨17011563,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5970_0_0v (by simp) n5970_0_0t8
private theorem n5970_0_0j9 : SpanFeatureComponent (atomOwner ⟨5970,by decide⟩) 129 (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) (⟨17011563,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5970_0_0v (by simp) n5970_0_0t9
private theorem n5970_0_0j4 : SpanFeatureComponent (atomOwner ⟨5970,by decide⟩) 129 (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) (⟨17011563,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5970_valid endpointValue5971_valid endpointPass5970_4
private theorem n5970_0_0j10 : SpanFeatureComponent (atomOwner ⟨5970,by decide⟩) 129 (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) (⟨17011563,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5970_valid endpointValue5971_valid endpointPass5970_10
theorem atomReplay5970 : Numerics.SpanFeatureBounds (atomOwner ⟨5970,by decide⟩) (atomSpan ⟨5970,by decide⟩) (atomLeft ⟨5970,by decide⟩) (atomRight ⟨5970,by decide⟩) := by
  have hs : atomSpan ⟨5970,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5970,by decide⟩ = (⟨29395611037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5970,by decide⟩ = (⟨17011563,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5970_0_0j0
  · exact n5970_0_0j1
  · exact n5970_0_0j2
  · exact n5970_0_0j3
  · exact n5970_0_0j4
  · exact n5970_0_0j5
  · exact n5970_0_0j6
  · exact n5970_0_0j7
  · exact n5970_0_0j8
  · exact n5970_0_0j9
  · exact n5970_0_0j10
private theorem n5971_0_0j0 : SpanFeatureComponent (atomOwner ⟨5971,by decide⟩) 129 (⟨17011563,26214400,by decide,by decide⟩ : ℚ) (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5971_0_0v (by simp) n5971_0_0t0
private theorem n5971_0_0j1 : SpanFeatureComponent (atomOwner ⟨5971,by decide⟩) 129 (⟨17011563,26214400,by decide,by decide⟩ : ℚ) (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5971_0_0v (by simp) n5971_0_0t1
private theorem n5971_0_0j2 : SpanFeatureComponent (atomOwner ⟨5971,by decide⟩) 129 (⟨17011563,26214400,by decide,by decide⟩ : ℚ) (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5971_0_0v (by simp) n5971_0_0t2
private theorem n5971_0_0j3 : SpanFeatureComponent (atomOwner ⟨5971,by decide⟩) 129 (⟨17011563,26214400,by decide,by decide⟩ : ℚ) (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5971_0_0v (by simp) n5971_0_0t3
private theorem n5971_0_0j5 : SpanFeatureComponent (atomOwner ⟨5971,by decide⟩) 129 (⟨17011563,26214400,by decide,by decide⟩ : ℚ) (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5971_0_0v (by simp) n5971_0_0t5
private theorem n5971_0_0j6 : SpanFeatureComponent (atomOwner ⟨5971,by decide⟩) 129 (⟨17011563,26214400,by decide,by decide⟩ : ℚ) (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5971_0_0v (fun _ => activeSpan129) n5971_0_0t6
private theorem n5971_0_0j7 : SpanFeatureComponent (atomOwner ⟨5971,by decide⟩) 129 (⟨17011563,26214400,by decide,by decide⟩ : ℚ) (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5971_0_0v (by simp) n5971_0_0t7
private theorem n5971_0_0j8 : SpanFeatureComponent (atomOwner ⟨5971,by decide⟩) 129 (⟨17011563,26214400,by decide,by decide⟩ : ℚ) (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5971_0_0v (by simp) n5971_0_0t8
private theorem n5971_0_0j9 : SpanFeatureComponent (atomOwner ⟨5971,by decide⟩) 129 (⟨17011563,26214400,by decide,by decide⟩ : ℚ) (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5971_0_0v (by simp) n5971_0_0t9
private theorem n5971_0_0j4 : SpanFeatureComponent (atomOwner ⟨5971,by decide⟩) 129 (⟨17011563,26214400,by decide,by decide⟩ : ℚ) (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5971_valid endpointValue5972_valid endpointPass5971_4
private theorem n5971_0_0j10 : SpanFeatureComponent (atomOwner ⟨5971,by decide⟩) 129 (⟨17011563,26214400,by decide,by decide⟩ : ℚ) (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5971_valid endpointValue5972_valid endpointPass5971_10
theorem atomReplay5971 : Numerics.SpanFeatureBounds (atomOwner ⟨5971,by decide⟩) (atomSpan ⟨5971,by decide⟩) (atomLeft ⟨5971,by decide⟩) (atomRight ⟨5971,by decide⟩) := by
  have hs : atomSpan ⟨5971,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5971,by decide⟩ = (⟨17011563,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5971,by decide⟩ = (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5971_0_0j0
  · exact n5971_0_0j1
  · exact n5971_0_0j2
  · exact n5971_0_0j3
  · exact n5971_0_0j4
  · exact n5971_0_0j5
  · exact n5971_0_0j6
  · exact n5971_0_0j7
  · exact n5971_0_0j8
  · exact n5971_0_0j9
  · exact n5971_0_0j10
private theorem n5972_0_0j0 : SpanFeatureComponent (atomOwner ⟨5972,by decide⟩) 129 (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5972_0_0v (by simp) n5972_0_0t0
private theorem n5972_0_0j1 : SpanFeatureComponent (atomOwner ⟨5972,by decide⟩) 129 (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5972_0_0v (by simp) n5972_0_0t1
private theorem n5972_0_0j2 : SpanFeatureComponent (atomOwner ⟨5972,by decide⟩) 129 (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5972_0_0v (by simp) n5972_0_0t2
private theorem n5972_0_0j3 : SpanFeatureComponent (atomOwner ⟨5972,by decide⟩) 129 (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5972_0_0v (by simp) n5972_0_0t3
private theorem n5972_0_0j5 : SpanFeatureComponent (atomOwner ⟨5972,by decide⟩) 129 (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5972_0_0v (by simp) n5972_0_0t5
private theorem n5972_0_0j6 : SpanFeatureComponent (atomOwner ⟨5972,by decide⟩) 129 (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5972_0_0v (fun _ => activeSpan129) n5972_0_0t6
private theorem n5972_0_0j7 : SpanFeatureComponent (atomOwner ⟨5972,by decide⟩) 129 (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5972_0_0v (by simp) n5972_0_0t7
private theorem n5972_0_0j8 : SpanFeatureComponent (atomOwner ⟨5972,by decide⟩) 129 (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5972_0_0v (by simp) n5972_0_0t8
private theorem n5972_0_0j9 : SpanFeatureComponent (atomOwner ⟨5972,by decide⟩) 129 (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5972_0_0v (by simp) n5972_0_0t9
private theorem n5972_0_0j4 : SpanFeatureComponent (atomOwner ⟨5972,by decide⟩) 129 (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5972_valid endpointValue5973_valid endpointPass5972_4
private theorem n5972_0_0j10 : SpanFeatureComponent (atomOwner ⟨5972,by decide⟩) 129 (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5972_valid endpointValue5973_valid endpointPass5972_10
theorem atomReplay5972 : Numerics.SpanFeatureBounds (atomOwner ⟨5972,by decide⟩) (atomSpan ⟨5972,by decide⟩) (atomLeft ⟨5972,by decide⟩) (atomRight ⟨5972,by decide⟩) := by
  have hs : atomSpan ⟨5972,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5972,by decide⟩ = (⟨5879269951,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5972,by decide⟩ = (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5972_0_0j0
  · exact n5972_0_0j1
  · exact n5972_0_0j2
  · exact n5972_0_0j3
  · exact n5972_0_0j4
  · exact n5972_0_0j5
  · exact n5972_0_0j6
  · exact n5972_0_0j7
  · exact n5972_0_0j8
  · exact n5972_0_0j9
  · exact n5972_0_0j10
private theorem n5973_0_0j0 : SpanFeatureComponent (atomOwner ⟨5973,by decide⟩) 129 (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) (⟨217756183,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5973_0_0v (by simp) n5973_0_0t0
private theorem n5973_0_0j1 : SpanFeatureComponent (atomOwner ⟨5973,by decide⟩) 129 (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) (⟨217756183,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5973_0_0v (by simp) n5973_0_0t1
private theorem n5973_0_0j2 : SpanFeatureComponent (atomOwner ⟨5973,by decide⟩) 129 (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) (⟨217756183,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5973_0_0v (by simp) n5973_0_0t2
private theorem n5973_0_0j3 : SpanFeatureComponent (atomOwner ⟨5973,by decide⟩) 129 (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) (⟨217756183,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5973_0_0v (by simp) n5973_0_0t3
private theorem n5973_0_0j5 : SpanFeatureComponent (atomOwner ⟨5973,by decide⟩) 129 (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) (⟨217756183,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5973_0_0v (by simp) n5973_0_0t5
private theorem n5973_0_0j6 : SpanFeatureComponent (atomOwner ⟨5973,by decide⟩) 129 (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) (⟨217756183,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5973_0_0v (fun _ => activeSpan129) n5973_0_0t6
private theorem n5973_0_0j7 : SpanFeatureComponent (atomOwner ⟨5973,by decide⟩) 129 (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) (⟨217756183,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5973_0_0v (by simp) n5973_0_0t7
private theorem n5973_0_0j8 : SpanFeatureComponent (atomOwner ⟨5973,by decide⟩) 129 (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) (⟨217756183,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5973_0_0v (by simp) n5973_0_0t8
private theorem n5973_0_0j9 : SpanFeatureComponent (atomOwner ⟨5973,by decide⟩) 129 (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) (⟨217756183,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5973_0_0v (by simp) n5973_0_0t9
private theorem n5973_0_0j4 : SpanFeatureComponent (atomOwner ⟨5973,by decide⟩) 129 (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) (⟨217756183,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5973_valid endpointValue5974_valid endpointPass5973_4
private theorem n5973_0_0j10 : SpanFeatureComponent (atomOwner ⟨5973,by decide⟩) 129 (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) (⟨217756183,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5973_valid endpointValue5974_valid endpointPass5973_10
theorem atomReplay5973 : Numerics.SpanFeatureBounds (atomOwner ⟨5973,by decide⟩) (atomSpan ⟨5973,by decide⟩) (atomLeft ⟨5973,by decide⟩) (atomRight ⟨5973,by decide⟩) := by
  have hs : atomSpan ⟨5973,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5973,by decide⟩ = (⟨3674589713,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5973,by decide⟩ = (⟨217756183,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5973_0_0j0
  · exact n5973_0_0j1
  · exact n5973_0_0j2
  · exact n5973_0_0j3
  · exact n5973_0_0j4
  · exact n5973_0_0j5
  · exact n5973_0_0j6
  · exact n5973_0_0j7
  · exact n5973_0_0j8
  · exact n5973_0_0j9
  · exact n5973_0_0j10
private theorem n5974_0_0j0 : SpanFeatureComponent (atomOwner ⟨5974,by decide⟩) 129 (⟨217756183,335544320,by decide,by decide⟩ : ℚ) (⟨897139,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5974_0_0v (by simp) n5974_0_0t0
private theorem n5974_0_0j1 : SpanFeatureComponent (atomOwner ⟨5974,by decide⟩) 129 (⟨217756183,335544320,by decide,by decide⟩ : ℚ) (⟨897139,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5974_0_0v (by simp) n5974_0_0t1
private theorem n5974_0_0j2 : SpanFeatureComponent (atomOwner ⟨5974,by decide⟩) 129 (⟨217756183,335544320,by decide,by decide⟩ : ℚ) (⟨897139,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5974_0_0v (by simp) n5974_0_0t2
private theorem n5974_0_0j3 : SpanFeatureComponent (atomOwner ⟨5974,by decide⟩) 129 (⟨217756183,335544320,by decide,by decide⟩ : ℚ) (⟨897139,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5974_0_0v (by simp) n5974_0_0t3
private theorem n5974_0_0j5 : SpanFeatureComponent (atomOwner ⟨5974,by decide⟩) 129 (⟨217756183,335544320,by decide,by decide⟩ : ℚ) (⟨897139,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5974_0_0v (by simp) n5974_0_0t5
private theorem n5974_0_0j6 : SpanFeatureComponent (atomOwner ⟨5974,by decide⟩) 129 (⟨217756183,335544320,by decide,by decide⟩ : ℚ) (⟨897139,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5974_0_0v (fun _ => activeSpan129) n5974_0_0t6
private theorem n5974_0_0j7 : SpanFeatureComponent (atomOwner ⟨5974,by decide⟩) 129 (⟨217756183,335544320,by decide,by decide⟩ : ℚ) (⟨897139,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5974_0_0v (by simp) n5974_0_0t7
private theorem n5974_0_0j8 : SpanFeatureComponent (atomOwner ⟨5974,by decide⟩) 129 (⟨217756183,335544320,by decide,by decide⟩ : ℚ) (⟨897139,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5974_0_0v (by simp) n5974_0_0t8
private theorem n5974_0_0j9 : SpanFeatureComponent (atomOwner ⟨5974,by decide⟩) 129 (⟨217756183,335544320,by decide,by decide⟩ : ℚ) (⟨897139,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5974_0_0v (by simp) n5974_0_0t9
private theorem n5974_0_0j4 : SpanFeatureComponent (atomOwner ⟨5974,by decide⟩) 129 (⟨217756183,335544320,by decide,by decide⟩ : ℚ) (⟨897139,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5974_valid endpointValue5975_valid endpointPass5974_4
private theorem n5974_0_0j10 : SpanFeatureComponent (atomOwner ⟨5974,by decide⟩) 129 (⟨217756183,335544320,by decide,by decide⟩ : ℚ) (⟨897139,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5974_valid endpointValue5975_valid endpointPass5974_10
theorem atomReplay5974 : Numerics.SpanFeatureBounds (atomOwner ⟨5974,by decide⟩) (atomSpan ⟨5974,by decide⟩) (atomLeft ⟨5974,by decide⟩) (atomRight ⟨5974,by decide⟩) := by
  have hs : atomSpan ⟨5974,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5974,by decide⟩ = (⟨217756183,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5974,by decide⟩ = (⟨897139,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5974_0_0j0
  · exact n5974_0_0j1
  · exact n5974_0_0j2
  · exact n5974_0_0j3
  · exact n5974_0_0j4
  · exact n5974_0_0j5
  · exact n5974_0_0j6
  · exact n5974_0_0j7
  · exact n5974_0_0j8
  · exact n5974_0_0j9
  · exact n5974_0_0j10
private theorem n5975_0_0j0 : SpanFeatureComponent (atomOwner ⟨5975,by decide⟩) 129 (⟨897139,1382400,by decide,by decide⟩ : ℚ) (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5975_0_0v (by simp) n5975_0_0t0
private theorem n5975_0_0j1 : SpanFeatureComponent (atomOwner ⟨5975,by decide⟩) 129 (⟨897139,1382400,by decide,by decide⟩ : ℚ) (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5975_0_0v (by simp) n5975_0_0t1
private theorem n5975_0_0j2 : SpanFeatureComponent (atomOwner ⟨5975,by decide⟩) 129 (⟨897139,1382400,by decide,by decide⟩ : ℚ) (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5975_0_0v (by simp) n5975_0_0t2
private theorem n5975_0_0j3 : SpanFeatureComponent (atomOwner ⟨5975,by decide⟩) 129 (⟨897139,1382400,by decide,by decide⟩ : ℚ) (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5975_0_0v (by simp) n5975_0_0t3
private theorem n5975_0_0j5 : SpanFeatureComponent (atomOwner ⟨5975,by decide⟩) 129 (⟨897139,1382400,by decide,by decide⟩ : ℚ) (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5975_0_0v (by simp) n5975_0_0t5
private theorem n5975_0_0j6 : SpanFeatureComponent (atomOwner ⟨5975,by decide⟩) 129 (⟨897139,1382400,by decide,by decide⟩ : ℚ) (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5975_0_0v (fun _ => activeSpan129) n5975_0_0t6
private theorem n5975_0_0j7 : SpanFeatureComponent (atomOwner ⟨5975,by decide⟩) 129 (⟨897139,1382400,by decide,by decide⟩ : ℚ) (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5975_0_0v (by simp) n5975_0_0t7
private theorem n5975_0_0j8 : SpanFeatureComponent (atomOwner ⟨5975,by decide⟩) 129 (⟨897139,1382400,by decide,by decide⟩ : ℚ) (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5975_0_0v (by simp) n5975_0_0t8
private theorem n5975_0_0j9 : SpanFeatureComponent (atomOwner ⟨5975,by decide⟩) 129 (⟨897139,1382400,by decide,by decide⟩ : ℚ) (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5975_0_0v (by simp) n5975_0_0t9
private theorem n5975_0_0j4 : SpanFeatureComponent (atomOwner ⟨5975,by decide⟩) 129 (⟨897139,1382400,by decide,by decide⟩ : ℚ) (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5975_valid endpointValue5976_valid endpointPass5975_4
private theorem n5975_0_0j10 : SpanFeatureComponent (atomOwner ⟨5975,by decide⟩) 129 (⟨897139,1382400,by decide,by decide⟩ : ℚ) (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5975_valid endpointValue5976_valid endpointPass5975_10
theorem atomReplay5975 : Numerics.SpanFeatureBounds (atomOwner ⟨5975,by decide⟩) (atomSpan ⟨5975,by decide⟩) (atomLeft ⟨5975,by decide⟩) (atomRight ⟨5975,by decide⟩) := by
  have hs : atomSpan ⟨5975,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5975,by decide⟩ = (⟨897139,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5975,by decide⟩ = (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5975_0_0j0
  · exact n5975_0_0j1
  · exact n5975_0_0j2
  · exact n5975_0_0j3
  · exact n5975_0_0j4
  · exact n5975_0_0j5
  · exact n5975_0_0j6
  · exact n5975_0_0j7
  · exact n5975_0_0j8
  · exact n5975_0_0j9
  · exact n5975_0_0j10
private theorem n5976_0_0j0 : SpanFeatureComponent (atomOwner ⟨5976,by decide⟩) 129 (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) (⟨27220537,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5976_0_0v (by simp) n5976_0_0t0
private theorem n5976_0_0j1 : SpanFeatureComponent (atomOwner ⟨5976,by decide⟩) 129 (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) (⟨27220537,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5976_0_0v (by simp) n5976_0_0t1
private theorem n5976_0_0j2 : SpanFeatureComponent (atomOwner ⟨5976,by decide⟩) 129 (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) (⟨27220537,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5976_0_0v (by simp) n5976_0_0t2
private theorem n5976_0_0j3 : SpanFeatureComponent (atomOwner ⟨5976,by decide⟩) 129 (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) (⟨27220537,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5976_0_0v (by simp) n5976_0_0t3
private theorem n5976_0_0j5 : SpanFeatureComponent (atomOwner ⟨5976,by decide⟩) 129 (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) (⟨27220537,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5976_0_0v (by simp) n5976_0_0t5
private theorem n5976_0_0j6 : SpanFeatureComponent (atomOwner ⟨5976,by decide⟩) 129 (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) (⟨27220537,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5976_0_0v (fun _ => activeSpan129) n5976_0_0t6
private theorem n5976_0_0j7 : SpanFeatureComponent (atomOwner ⟨5976,by decide⟩) 129 (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) (⟨27220537,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5976_0_0v (by simp) n5976_0_0t7
private theorem n5976_0_0j8 : SpanFeatureComponent (atomOwner ⟨5976,by decide⟩) 129 (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) (⟨27220537,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5976_0_0v (by simp) n5976_0_0t8
private theorem n5976_0_0j9 : SpanFeatureComponent (atomOwner ⟨5976,by decide⟩) 129 (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) (⟨27220537,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5976_0_0v (by simp) n5976_0_0t9
private theorem n5976_0_0j4 : SpanFeatureComponent (atomOwner ⟨5976,by decide⟩) 129 (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) (⟨27220537,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5976_valid endpointValue5977_valid endpointPass5976_4
private theorem n5976_0_0j10 : SpanFeatureComponent (atomOwner ⟨5976,by decide⟩) 129 (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) (⟨27220537,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5976_valid endpointValue5977_valid endpointPass5976_10
theorem atomReplay5976 : Numerics.SpanFeatureBounds (atomOwner ⟨5976,by decide⟩) (atomSpan ⟨5976,by decide⟩) (atomLeft ⟨5976,by decide⟩) (atomRight ⟨5976,by decide⟩) := by
  have hs : atomSpan ⟨5976,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5976,by decide⟩ = (⟨29397815839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5976,by decide⟩ = (⟨27220537,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5976_0_0j0
  · exact n5976_0_0j1
  · exact n5976_0_0j2
  · exact n5976_0_0j3
  · exact n5976_0_0j4
  · exact n5976_0_0j5
  · exact n5976_0_0j6
  · exact n5976_0_0j7
  · exact n5976_0_0j8
  · exact n5976_0_0j9
  · exact n5976_0_0j10
private theorem n5977_0_0j0 : SpanFeatureComponent (atomOwner ⟨5977,by decide⟩) 129 (⟨27220537,41943040,by decide,by decide⟩ : ℚ) (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5977_0_0v (by simp) n5977_0_0t0
private theorem n5977_0_0j1 : SpanFeatureComponent (atomOwner ⟨5977,by decide⟩) 129 (⟨27220537,41943040,by decide,by decide⟩ : ℚ) (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5977_0_0v (by simp) n5977_0_0t1
private theorem n5977_0_0j2 : SpanFeatureComponent (atomOwner ⟨5977,by decide⟩) 129 (⟨27220537,41943040,by decide,by decide⟩ : ℚ) (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5977_0_0v (by simp) n5977_0_0t2
private theorem n5977_0_0j3 : SpanFeatureComponent (atomOwner ⟨5977,by decide⟩) 129 (⟨27220537,41943040,by decide,by decide⟩ : ℚ) (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5977_0_0v (by simp) n5977_0_0t3
private theorem n5977_0_0j5 : SpanFeatureComponent (atomOwner ⟨5977,by decide⟩) 129 (⟨27220537,41943040,by decide,by decide⟩ : ℚ) (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5977_0_0v (by simp) n5977_0_0t5
private theorem n5977_0_0j6 : SpanFeatureComponent (atomOwner ⟨5977,by decide⟩) 129 (⟨27220537,41943040,by decide,by decide⟩ : ℚ) (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5977_0_0v (fun _ => activeSpan129) n5977_0_0t6
private theorem n5977_0_0j7 : SpanFeatureComponent (atomOwner ⟨5977,by decide⟩) 129 (⟨27220537,41943040,by decide,by decide⟩ : ℚ) (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5977_0_0v (by simp) n5977_0_0t7
private theorem n5977_0_0j8 : SpanFeatureComponent (atomOwner ⟨5977,by decide⟩) 129 (⟨27220537,41943040,by decide,by decide⟩ : ℚ) (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5977_0_0v (by simp) n5977_0_0t8
private theorem n5977_0_0j9 : SpanFeatureComponent (atomOwner ⟨5977,by decide⟩) 129 (⟨27220537,41943040,by decide,by decide⟩ : ℚ) (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5977_0_0v (by simp) n5977_0_0t9
private theorem n5977_0_0j4 : SpanFeatureComponent (atomOwner ⟨5977,by decide⟩) 129 (⟨27220537,41943040,by decide,by decide⟩ : ℚ) (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5977_valid endpointValue5978_valid endpointPass5977_4
private theorem n5977_0_0j10 : SpanFeatureComponent (atomOwner ⟨5977,by decide⟩) 129 (⟨27220537,41943040,by decide,by decide⟩ : ℚ) (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5977_valid endpointValue5978_valid endpointPass5977_10
theorem atomReplay5977 : Numerics.SpanFeatureBounds (atomOwner ⟨5977,by decide⟩) (atomSpan ⟨5977,by decide⟩) (atomLeft ⟨5977,by decide⟩) (atomRight ⟨5977,by decide⟩) := by
  have hs : atomSpan ⟨5977,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5977,by decide⟩ = (⟨27220537,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5977,by decide⟩ = (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5977_0_0j0
  · exact n5977_0_0j1
  · exact n5977_0_0j2
  · exact n5977_0_0j3
  · exact n5977_0_0j4
  · exact n5977_0_0j5
  · exact n5977_0_0j6
  · exact n5977_0_0j7
  · exact n5977_0_0j8
  · exact n5977_0_0j9
  · exact n5977_0_0j10
private theorem n5978_0_0j0 : SpanFeatureComponent (atomOwner ⟨5978,by decide⟩) 129 (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) (⟨91871579,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5978_0_0v (by simp) n5978_0_0t0
private theorem n5978_0_0j1 : SpanFeatureComponent (atomOwner ⟨5978,by decide⟩) 129 (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) (⟨91871579,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5978_0_0v (by simp) n5978_0_0t1
private theorem n5978_0_0j2 : SpanFeatureComponent (atomOwner ⟨5978,by decide⟩) 129 (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) (⟨91871579,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5978_0_0v (by simp) n5978_0_0t2
private theorem n5978_0_0j3 : SpanFeatureComponent (atomOwner ⟨5978,by decide⟩) 129 (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) (⟨91871579,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5978_0_0v (by simp) n5978_0_0t3
private theorem n5978_0_0j5 : SpanFeatureComponent (atomOwner ⟨5978,by decide⟩) 129 (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) (⟨91871579,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5978_0_0v (by simp) n5978_0_0t5
private theorem n5978_0_0j6 : SpanFeatureComponent (atomOwner ⟨5978,by decide⟩) 129 (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) (⟨91871579,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5978_0_0v (fun _ => activeSpan129) n5978_0_0t6
private theorem n5978_0_0j7 : SpanFeatureComponent (atomOwner ⟨5978,by decide⟩) 129 (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) (⟨91871579,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5978_0_0v (by simp) n5978_0_0t7
private theorem n5978_0_0j8 : SpanFeatureComponent (atomOwner ⟨5978,by decide⟩) 129 (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) (⟨91871579,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5978_0_0v (by simp) n5978_0_0t8
private theorem n5978_0_0j9 : SpanFeatureComponent (atomOwner ⟨5978,by decide⟩) 129 (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) (⟨91871579,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5978_0_0v (by simp) n5978_0_0t9
private theorem n5978_0_0j4 : SpanFeatureComponent (atomOwner ⟨5978,by decide⟩) 129 (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) (⟨91871579,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5978_valid endpointValue5979_valid endpointPass5978_4
private theorem n5978_0_0j10 : SpanFeatureComponent (atomOwner ⟨5978,by decide⟩) 129 (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) (⟨91871579,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5978_valid endpointValue5979_valid endpointPass5978_10
theorem atomReplay5978 : Numerics.SpanFeatureBounds (atomOwner ⟨5978,by decide⟩) (atomSpan ⟨5978,by decide⟩) (atomLeft ⟨5978,by decide⟩) (atomRight ⟨5978,by decide⟩) := by
  have hs : atomSpan ⟨5978,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5978,by decide⟩ = (⟨29398543109,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5978,by decide⟩ = (⟨91871579,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5978_0_0j0
  · exact n5978_0_0j1
  · exact n5978_0_0j2
  · exact n5978_0_0j3
  · exact n5978_0_0j4
  · exact n5978_0_0j5
  · exact n5978_0_0j6
  · exact n5978_0_0j7
  · exact n5978_0_0j8
  · exact n5978_0_0j9
  · exact n5978_0_0j10
private theorem n5979_0_0j0 : SpanFeatureComponent (atomOwner ⟨5979,by decide⟩) 129 (⟨91871579,141557760,by decide,by decide⟩ : ℚ) (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5979_0_0v (by simp) n5979_0_0t0
private theorem n5979_0_0j1 : SpanFeatureComponent (atomOwner ⟨5979,by decide⟩) 129 (⟨91871579,141557760,by decide,by decide⟩ : ℚ) (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5979_0_0v (by simp) n5979_0_0t1
private theorem n5979_0_0j2 : SpanFeatureComponent (atomOwner ⟨5979,by decide⟩) 129 (⟨91871579,141557760,by decide,by decide⟩ : ℚ) (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5979_0_0v (by simp) n5979_0_0t2
private theorem n5979_0_0j3 : SpanFeatureComponent (atomOwner ⟨5979,by decide⟩) 129 (⟨91871579,141557760,by decide,by decide⟩ : ℚ) (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5979_0_0v (by simp) n5979_0_0t3
private theorem n5979_0_0j5 : SpanFeatureComponent (atomOwner ⟨5979,by decide⟩) 129 (⟨91871579,141557760,by decide,by decide⟩ : ℚ) (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5979_0_0v (by simp) n5979_0_0t5
private theorem n5979_0_0j6 : SpanFeatureComponent (atomOwner ⟨5979,by decide⟩) 129 (⟨91871579,141557760,by decide,by decide⟩ : ℚ) (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5979_0_0v (fun _ => activeSpan129) n5979_0_0t6
private theorem n5979_0_0j7 : SpanFeatureComponent (atomOwner ⟨5979,by decide⟩) 129 (⟨91871579,141557760,by decide,by decide⟩ : ℚ) (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5979_0_0v (by simp) n5979_0_0t7
private theorem n5979_0_0j8 : SpanFeatureComponent (atomOwner ⟨5979,by decide⟩) 129 (⟨91871579,141557760,by decide,by decide⟩ : ℚ) (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5979_0_0v (by simp) n5979_0_0t8
private theorem n5979_0_0j9 : SpanFeatureComponent (atomOwner ⟨5979,by decide⟩) 129 (⟨91871579,141557760,by decide,by decide⟩ : ℚ) (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5979_0_0v (by simp) n5979_0_0t9
private theorem n5979_0_0j4 : SpanFeatureComponent (atomOwner ⟨5979,by decide⟩) 129 (⟨91871579,141557760,by decide,by decide⟩ : ℚ) (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5979_valid endpointValue5980_valid endpointPass5979_4
private theorem n5979_0_0j10 : SpanFeatureComponent (atomOwner ⟨5979,by decide⟩) 129 (⟨91871579,141557760,by decide,by decide⟩ : ℚ) (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5979_valid endpointValue5980_valid endpointPass5979_10
theorem atomReplay5979 : Numerics.SpanFeatureBounds (atomOwner ⟨5979,by decide⟩) (atomSpan ⟨5979,by decide⟩) (atomLeft ⟨5979,by decide⟩) (atomRight ⟨5979,by decide⟩) := by
  have hs : atomSpan ⟨5979,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5979,by decide⟩ = (⟨91871579,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5979,by decide⟩ = (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5979_0_0j0
  · exact n5979_0_0j1
  · exact n5979_0_0j2
  · exact n5979_0_0j3
  · exact n5979_0_0j4
  · exact n5979_0_0j5
  · exact n5979_0_0j6
  · exact n5979_0_0j7
  · exact n5979_0_0j8
  · exact n5979_0_0j9
  · exact n5979_0_0j10
private theorem n5980_0_0j0 : SpanFeatureComponent (atomOwner ⟨5980,by decide⟩) 129 (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5980_0_0v (by simp) n5980_0_0t0
private theorem n5980_0_0j1 : SpanFeatureComponent (atomOwner ⟨5980,by decide⟩) 129 (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5980_0_0v (by simp) n5980_0_0t1
private theorem n5980_0_0j2 : SpanFeatureComponent (atomOwner ⟨5980,by decide⟩) 129 (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5980_0_0v (by simp) n5980_0_0t2
private theorem n5980_0_0j3 : SpanFeatureComponent (atomOwner ⟨5980,by decide⟩) 129 (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5980_0_0v (by simp) n5980_0_0t3
private theorem n5980_0_0j5 : SpanFeatureComponent (atomOwner ⟨5980,by decide⟩) 129 (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5980_0_0v (by simp) n5980_0_0t5
private theorem n5980_0_0j6 : SpanFeatureComponent (atomOwner ⟨5980,by decide⟩) 129 (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5980_0_0v (fun _ => activeSpan129) n5980_0_0t6
private theorem n5980_0_0j7 : SpanFeatureComponent (atomOwner ⟨5980,by decide⟩) 129 (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5980_0_0v (by simp) n5980_0_0t7
private theorem n5980_0_0j8 : SpanFeatureComponent (atomOwner ⟨5980,by decide⟩) 129 (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5980_0_0v (by simp) n5980_0_0t8
private theorem n5980_0_0j9 : SpanFeatureComponent (atomOwner ⟨5980,by decide⟩) 129 (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5980_0_0v (by simp) n5980_0_0t9
private theorem n5980_0_0j4 : SpanFeatureComponent (atomOwner ⟨5980,by decide⟩) 129 (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5980_valid endpointValue5981_valid endpointPass5980_4
private theorem n5980_0_0j10 : SpanFeatureComponent (atomOwner ⟨5980,by decide⟩) 129 (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5980_valid endpointValue5981_valid endpointPass5980_10
theorem atomReplay5980 : Numerics.SpanFeatureBounds (atomOwner ⟨5980,by decide⟩) (atomSpan ⟨5980,by decide⟩) (atomLeft ⟨5980,by decide⟩) (atomRight ⟨5980,by decide⟩) := by
  have hs : atomSpan ⟨5980,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5980,by decide⟩ = (⟨1088861721,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5980,by decide⟩ = (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5980_0_0j0
  · exact n5980_0_0j1
  · exact n5980_0_0j2
  · exact n5980_0_0j3
  · exact n5980_0_0j4
  · exact n5980_0_0j5
  · exact n5980_0_0j6
  · exact n5980_0_0j7
  · exact n5980_0_0j8
  · exact n5980_0_0j9
  · exact n5980_0_0j10
private theorem n5981_0_0j0 : SpanFeatureComponent (atomOwner ⟨5981,by decide⟩) 129 (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5981_0_0v (by simp) n5981_0_0t0
private theorem n5981_0_0j1 : SpanFeatureComponent (atomOwner ⟨5981,by decide⟩) 129 (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5981_0_0v (by simp) n5981_0_0t1
private theorem n5981_0_0j2 : SpanFeatureComponent (atomOwner ⟨5981,by decide⟩) 129 (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5981_0_0v (by simp) n5981_0_0t2
private theorem n5981_0_0j3 : SpanFeatureComponent (atomOwner ⟨5981,by decide⟩) 129 (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5981_0_0v (by simp) n5981_0_0t3
private theorem n5981_0_0j5 : SpanFeatureComponent (atomOwner ⟨5981,by decide⟩) 129 (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5981_0_0v (by simp) n5981_0_0t5
private theorem n5981_0_0j6 : SpanFeatureComponent (atomOwner ⟨5981,by decide⟩) 129 (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5981_0_0v (fun _ => activeSpan129) n5981_0_0t6
private theorem n5981_0_0j7 : SpanFeatureComponent (atomOwner ⟨5981,by decide⟩) 129 (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5981_0_0v (by simp) n5981_0_0t7
private theorem n5981_0_0j8 : SpanFeatureComponent (atomOwner ⟨5981,by decide⟩) 129 (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5981_0_0v (by simp) n5981_0_0t8
private theorem n5981_0_0j9 : SpanFeatureComponent (atomOwner ⟨5981,by decide⟩) 129 (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5981_0_0v (by simp) n5981_0_0t9
private theorem n5981_0_0j4 : SpanFeatureComponent (atomOwner ⟨5981,by decide⟩) 129 (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5981_valid endpointValue5982_valid endpointPass5981_4
private theorem n5981_0_0j10 : SpanFeatureComponent (atomOwner ⟨5981,by decide⟩) 129 (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5981_valid endpointValue5982_valid endpointPass5981_10
theorem atomReplay5981 : Numerics.SpanFeatureBounds (atomOwner ⟨5981,by decide⟩) (atomSpan ⟨5981,by decide⟩) (atomLeft ⟨5981,by decide⟩) (atomRight ⟨5981,by decide⟩) := by
  have hs : atomSpan ⟨5981,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5981,by decide⟩ = (⟨3674953333,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5981,by decide⟩ = (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5981_0_0j0
  · exact n5981_0_0j1
  · exact n5981_0_0j2
  · exact n5981_0_0j3
  · exact n5981_0_0j4
  · exact n5981_0_0j5
  · exact n5981_0_0j6
  · exact n5981_0_0j7
  · exact n5981_0_0j8
  · exact n5981_0_0j9
  · exact n5981_0_0j10
private theorem n5982_0_0j0 : SpanFeatureComponent (atomOwner ⟨5982,by decide⟩) 129 (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) (⟨2126761,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5982_0_0v (by simp) n5982_0_0t0
private theorem n5982_0_0j1 : SpanFeatureComponent (atomOwner ⟨5982,by decide⟩) 129 (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) (⟨2126761,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5982_0_0v (by simp) n5982_0_0t1
private theorem n5982_0_0j2 : SpanFeatureComponent (atomOwner ⟨5982,by decide⟩) 129 (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) (⟨2126761,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5982_0_0v (by simp) n5982_0_0t2
private theorem n5982_0_0j3 : SpanFeatureComponent (atomOwner ⟨5982,by decide⟩) 129 (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) (⟨2126761,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5982_0_0v (by simp) n5982_0_0t3
private theorem n5982_0_0j5 : SpanFeatureComponent (atomOwner ⟨5982,by decide⟩) 129 (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) (⟨2126761,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5982_0_0v (by simp) n5982_0_0t5
private theorem n5982_0_0j6 : SpanFeatureComponent (atomOwner ⟨5982,by decide⟩) 129 (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) (⟨2126761,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5982_0_0v (fun _ => activeSpan129) n5982_0_0t6
private theorem n5982_0_0j7 : SpanFeatureComponent (atomOwner ⟨5982,by decide⟩) 129 (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) (⟨2126761,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5982_0_0v (by simp) n5982_0_0t7
private theorem n5982_0_0j8 : SpanFeatureComponent (atomOwner ⟨5982,by decide⟩) 129 (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) (⟨2126761,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5982_0_0v (by simp) n5982_0_0t8
private theorem n5982_0_0j9 : SpanFeatureComponent (atomOwner ⟨5982,by decide⟩) 129 (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) (⟨2126761,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5982_0_0v (by simp) n5982_0_0t9
private theorem n5982_0_0j4 : SpanFeatureComponent (atomOwner ⟨5982,by decide⟩) 129 (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) (⟨2126761,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5982_valid endpointValue5983_valid endpointPass5982_4
private theorem n5982_0_0j10 : SpanFeatureComponent (atomOwner ⟨5982,by decide⟩) 129 (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) (⟨2126761,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5982_valid endpointValue5983_valid endpointPass5982_10
theorem atomReplay5982 : Numerics.SpanFeatureBounds (atomOwner ⟨5982,by decide⟩) (atomSpan ⟨5982,by decide⟩) (atomLeft ⟨5982,by decide⟩) (atomRight ⟨5982,by decide⟩) := by
  have hs : atomSpan ⟨5982,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5982,by decide⟩ = (⟨5879997173,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5982,by decide⟩ = (⟨2126761,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5982_0_0j0
  · exact n5982_0_0j1
  · exact n5982_0_0j2
  · exact n5982_0_0j3
  · exact n5982_0_0j4
  · exact n5982_0_0j5
  · exact n5982_0_0j6
  · exact n5982_0_0j7
  · exact n5982_0_0j8
  · exact n5982_0_0j9
  · exact n5982_0_0j10
private theorem n5983_0_0j0 : SpanFeatureComponent (atomOwner ⟨5983,by decide⟩) 129 (⟨2126761,3276800,by decide,by decide⟩ : ℚ) (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5983_0_0v (by simp) n5983_0_0t0
private theorem n5983_0_0j1 : SpanFeatureComponent (atomOwner ⟨5983,by decide⟩) 129 (⟨2126761,3276800,by decide,by decide⟩ : ℚ) (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5983_0_0v (by simp) n5983_0_0t1
private theorem n5983_0_0j2 : SpanFeatureComponent (atomOwner ⟨5983,by decide⟩) 129 (⟨2126761,3276800,by decide,by decide⟩ : ℚ) (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5983_0_0v (by simp) n5983_0_0t2
private theorem n5983_0_0j3 : SpanFeatureComponent (atomOwner ⟨5983,by decide⟩) 129 (⟨2126761,3276800,by decide,by decide⟩ : ℚ) (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5983_0_0v (by simp) n5983_0_0t3
private theorem n5983_0_0j5 : SpanFeatureComponent (atomOwner ⟨5983,by decide⟩) 129 (⟨2126761,3276800,by decide,by decide⟩ : ℚ) (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5983_0_0v (by simp) n5983_0_0t5
private theorem n5983_0_0j6 : SpanFeatureComponent (atomOwner ⟨5983,by decide⟩) 129 (⟨2126761,3276800,by decide,by decide⟩ : ℚ) (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5983_0_0v (fun _ => activeSpan129) n5983_0_0t6
private theorem n5983_0_0j7 : SpanFeatureComponent (atomOwner ⟨5983,by decide⟩) 129 (⟨2126761,3276800,by decide,by decide⟩ : ℚ) (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5983_0_0v (by simp) n5983_0_0t7
private theorem n5983_0_0j8 : SpanFeatureComponent (atomOwner ⟨5983,by decide⟩) 129 (⟨2126761,3276800,by decide,by decide⟩ : ℚ) (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5983_0_0v (by simp) n5983_0_0t8
private theorem n5983_0_0j9 : SpanFeatureComponent (atomOwner ⟨5983,by decide⟩) 129 (⟨2126761,3276800,by decide,by decide⟩ : ℚ) (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5983_0_0v (by simp) n5983_0_0t9
private theorem n5983_0_0j4 : SpanFeatureComponent (atomOwner ⟨5983,by decide⟩) 129 (⟨2126761,3276800,by decide,by decide⟩ : ℚ) (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5983_valid endpointValue5984_valid endpointPass5983_4
private theorem n5983_0_0j10 : SpanFeatureComponent (atomOwner ⟨5983,by decide⟩) 129 (⟨2126761,3276800,by decide,by decide⟩ : ℚ) (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5983_valid endpointValue5984_valid endpointPass5983_10
theorem atomReplay5983 : Numerics.SpanFeatureBounds (atomOwner ⟨5983,by decide⟩) (atomSpan ⟨5983,by decide⟩) (atomLeft ⟨5983,by decide⟩) (atomRight ⟨5983,by decide⟩) := by
  have hs : atomSpan ⟨5983,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5983,by decide⟩ = (⟨2126761,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5983,by decide⟩ = (⟨5880140251,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5983_0_0j0
  · exact n5983_0_0j1
  · exact n5983_0_0j2
  · exact n5983_0_0j3
  · exact n5983_0_0j4
  · exact n5983_0_0j5
  · exact n5983_0_0j6
  · exact n5983_0_0j7
  · exact n5983_0_0j8
  · exact n5983_0_0j9
  · exact n5983_0_0j10

theorem replayPart186 : CoversIndices AtomReplayed 5952 5984 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5952 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5952
  · intro h
    exact atomReplay5953
  · intro h
    exact atomReplay5954
  · intro h
    exact atomReplay5955
  · intro h
    exact atomReplay5956
  · intro h
    exact atomReplay5957
  · intro h
    exact atomReplay5958
  · intro h
    exact atomReplay5959
  · intro h
    exact atomReplay5960
  · intro h
    exact atomReplay5961
  · intro h
    exact atomReplay5962
  · intro h
    exact atomReplay5963
  · intro h
    exact atomReplay5964
  · intro h
    exact atomReplay5965
  · intro h
    exact atomReplay5966
  · intro h
    exact atomReplay5967
  · intro h
    exact atomReplay5968
  · intro h
    exact atomReplay5969
  · intro h
    exact atomReplay5970
  · intro h
    exact atomReplay5971
  · intro h
    exact atomReplay5972
  · intro h
    exact atomReplay5973
  · intro h
    exact atomReplay5974
  · intro h
    exact atomReplay5975
  · intro h
    exact atomReplay5976
  · intro h
    exact atomReplay5977
  · intro h
    exact atomReplay5978
  · intro h
    exact atomReplay5979
  · intro h
    exact atomReplay5980
  · intro h
    exact atomReplay5981
  · intro h
    exact atomReplay5982
  · intro h
    exact atomReplay5983
end Frankl.CertificateFeature
