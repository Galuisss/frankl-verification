import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part002
import Frankl.CertificateFeatureReplay.Part000
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeRegions.Part027
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n64_0_0j0 : SpanFeatureComponent (atomOwner ⟨64,by decide⟩) 0 (⟨183703,1811939328,by decide,by decide⟩ : ℚ) (⟨21901,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n64_0_0v (by simp) n64_0_0t0
private theorem n64_0_0j1 : SpanFeatureComponent (atomOwner ⟨64,by decide⟩) 0 (⟨183703,1811939328,by decide,by decide⟩ : ℚ) (⟨21901,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n64_0_0v (by simp) n64_0_0t1
private theorem n64_0_0j2 : SpanFeatureComponent (atomOwner ⟨64,by decide⟩) 0 (⟨183703,1811939328,by decide,by decide⟩ : ℚ) (⟨21901,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n64_0_0v (by simp) n64_0_0t2
private theorem n64_0_0j3 : SpanFeatureComponent (atomOwner ⟨64,by decide⟩) 0 (⟨183703,1811939328,by decide,by decide⟩ : ℚ) (⟨21901,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n64_0_0v (by simp) n64_0_0t3
private theorem n64_0_0j4 : SpanFeatureComponent (atomOwner ⟨64,by decide⟩) 0 (⟨183703,1811939328,by decide,by decide⟩ : ℚ) (⟨21901,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n64_0_0v (by simp) n64_0_0t4
private theorem n64_0_0j5 : SpanFeatureComponent (atomOwner ⟨64,by decide⟩) 0 (⟨183703,1811939328,by decide,by decide⟩ : ℚ) (⟨21901,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n64_0_0v (by simp) n64_0_0t5
private theorem n64_0_0j6 : SpanFeatureComponent (atomOwner ⟨64,by decide⟩) 0 (⟨183703,1811939328,by decide,by decide⟩ : ℚ) (⟨21901,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n64_0_0v (fun _ => activeSpan0) n64_0_0t6
private theorem n64_0_0j7 : SpanFeatureComponent (atomOwner ⟨64,by decide⟩) 0 (⟨183703,1811939328,by decide,by decide⟩ : ℚ) (⟨21901,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n64_0_0v (by simp) n64_0_0t7
private theorem n64_0_0j8 : SpanFeatureComponent (atomOwner ⟨64,by decide⟩) 0 (⟨183703,1811939328,by decide,by decide⟩ : ℚ) (⟨21901,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n64_0_0v (by simp) n64_0_0t8
private theorem n64_0_0j9 : SpanFeatureComponent (atomOwner ⟨64,by decide⟩) 0 (⟨183703,1811939328,by decide,by decide⟩ : ℚ) (⟨21901,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n64_0_0v (by simp) n64_0_0t9
private theorem n64_0_0j10 : SpanFeatureComponent (atomOwner ⟨64,by decide⟩) 0 (⟨183703,1811939328,by decide,by decide⟩ : ℚ) (⟨21901,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue64_valid endpointValue65_valid endpointPass64_10
theorem atomReplay64 : Numerics.SpanFeatureBounds (atomOwner ⟨64,by decide⟩) (atomSpan ⟨64,by decide⟩) (atomLeft ⟨64,by decide⟩) (atomRight ⟨64,by decide⟩) := by
  have hs : atomSpan ⟨64,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨64,by decide⟩ = (⟨183703,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨64,by decide⟩ = (⟨21901,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n64_0_0j0
  · exact n64_0_0j1
  · exact n64_0_0j2
  · exact n64_0_0j3
  · exact n64_0_0j4
  · exact n64_0_0j5
  · exact n64_0_0j6
  · exact n64_0_0j7
  · exact n64_0_0j8
  · exact n64_0_0j9
  · exact n64_0_0j10
private theorem n65_0_0j0 : SpanFeatureComponent (atomOwner ⟨65,by decide⟩) 0 (⟨21901,209715200,by decide,by decide⟩ : ℚ) (⟨974113,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n65_0_0v (by simp) n65_0_0t0
private theorem n65_0_0j1 : SpanFeatureComponent (atomOwner ⟨65,by decide⟩) 0 (⟨21901,209715200,by decide,by decide⟩ : ℚ) (⟨974113,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n65_0_0v (by simp) n65_0_0t1
private theorem n65_0_0j2 : SpanFeatureComponent (atomOwner ⟨65,by decide⟩) 0 (⟨21901,209715200,by decide,by decide⟩ : ℚ) (⟨974113,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n65_0_0v (by simp) n65_0_0t2
private theorem n65_0_0j3 : SpanFeatureComponent (atomOwner ⟨65,by decide⟩) 0 (⟨21901,209715200,by decide,by decide⟩ : ℚ) (⟨974113,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n65_0_0v (by simp) n65_0_0t3
private theorem n65_0_0j4 : SpanFeatureComponent (atomOwner ⟨65,by decide⟩) 0 (⟨21901,209715200,by decide,by decide⟩ : ℚ) (⟨974113,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n65_0_0v (by simp) n65_0_0t4
private theorem n65_0_0j5 : SpanFeatureComponent (atomOwner ⟨65,by decide⟩) 0 (⟨21901,209715200,by decide,by decide⟩ : ℚ) (⟨974113,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n65_0_0v (by simp) n65_0_0t5
private theorem n65_0_0j6 : SpanFeatureComponent (atomOwner ⟨65,by decide⟩) 0 (⟨21901,209715200,by decide,by decide⟩ : ℚ) (⟨974113,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n65_0_0v (fun _ => activeSpan0) n65_0_0t6
private theorem n65_0_0j7 : SpanFeatureComponent (atomOwner ⟨65,by decide⟩) 0 (⟨21901,209715200,by decide,by decide⟩ : ℚ) (⟨974113,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n65_0_0v (by simp) n65_0_0t7
private theorem n65_0_0j8 : SpanFeatureComponent (atomOwner ⟨65,by decide⟩) 0 (⟨21901,209715200,by decide,by decide⟩ : ℚ) (⟨974113,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n65_0_0v (by simp) n65_0_0t8
private theorem n65_0_0j9 : SpanFeatureComponent (atomOwner ⟨65,by decide⟩) 0 (⟨21901,209715200,by decide,by decide⟩ : ℚ) (⟨974113,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n65_0_0v (by simp) n65_0_0t9
private theorem n65_0_0j10 : SpanFeatureComponent (atomOwner ⟨65,by decide⟩) 0 (⟨21901,209715200,by decide,by decide⟩ : ℚ) (⟨974113,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue65_valid endpointValue66_valid endpointPass65_10
theorem atomReplay65 : Numerics.SpanFeatureBounds (atomOwner ⟨65,by decide⟩) (atomSpan ⟨65,by decide⟩) (atomLeft ⟨65,by decide⟩) (atomRight ⟨65,by decide⟩) := by
  have hs : atomSpan ⟨65,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨65,by decide⟩ = (⟨21901,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨65,by decide⟩ = (⟨974113,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n65_0_0j0
  · exact n65_0_0j1
  · exact n65_0_0j2
  · exact n65_0_0j3
  · exact n65_0_0j4
  · exact n65_0_0j5
  · exact n65_0_0j6
  · exact n65_0_0j7
  · exact n65_0_0j8
  · exact n65_0_0j9
  · exact n65_0_0j10
private theorem n66_0_0j0 : SpanFeatureComponent (atomOwner ⟨66,by decide⟩) 0 (⟨974113,9059696640,by decide,by decide⟩ : ℚ) (⟨78319,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n66_0_0v (by simp) n66_0_0t0
private theorem n66_0_0j1 : SpanFeatureComponent (atomOwner ⟨66,by decide⟩) 0 (⟨974113,9059696640,by decide,by decide⟩ : ℚ) (⟨78319,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n66_0_0v (by simp) n66_0_0t1
private theorem n66_0_0j2 : SpanFeatureComponent (atomOwner ⟨66,by decide⟩) 0 (⟨974113,9059696640,by decide,by decide⟩ : ℚ) (⟨78319,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n66_0_0v (by simp) n66_0_0t2
private theorem n66_0_0j3 : SpanFeatureComponent (atomOwner ⟨66,by decide⟩) 0 (⟨974113,9059696640,by decide,by decide⟩ : ℚ) (⟨78319,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n66_0_0v (by simp) n66_0_0t3
private theorem n66_0_0j4 : SpanFeatureComponent (atomOwner ⟨66,by decide⟩) 0 (⟨974113,9059696640,by decide,by decide⟩ : ℚ) (⟨78319,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n66_0_0v (by simp) n66_0_0t4
private theorem n66_0_0j5 : SpanFeatureComponent (atomOwner ⟨66,by decide⟩) 0 (⟨974113,9059696640,by decide,by decide⟩ : ℚ) (⟨78319,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n66_0_0v (by simp) n66_0_0t5
private theorem n66_0_0j6 : SpanFeatureComponent (atomOwner ⟨66,by decide⟩) 0 (⟨974113,9059696640,by decide,by decide⟩ : ℚ) (⟨78319,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n66_0_0v (fun _ => activeSpan0) n66_0_0t6
private theorem n66_0_0j7 : SpanFeatureComponent (atomOwner ⟨66,by decide⟩) 0 (⟨974113,9059696640,by decide,by decide⟩ : ℚ) (⟨78319,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n66_0_0v (by simp) n66_0_0t7
private theorem n66_0_0j8 : SpanFeatureComponent (atomOwner ⟨66,by decide⟩) 0 (⟨974113,9059696640,by decide,by decide⟩ : ℚ) (⟨78319,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n66_0_0v (by simp) n66_0_0t8
private theorem n66_0_0j9 : SpanFeatureComponent (atomOwner ⟨66,by decide⟩) 0 (⟨974113,9059696640,by decide,by decide⟩ : ℚ) (⟨78319,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n66_0_0v (by simp) n66_0_0t9
private theorem n66_0_0j10 : SpanFeatureComponent (atomOwner ⟨66,by decide⟩) 0 (⟨974113,9059696640,by decide,by decide⟩ : ℚ) (⟨78319,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue66_valid endpointValue67_valid endpointPass66_10
theorem atomReplay66 : Numerics.SpanFeatureBounds (atomOwner ⟨66,by decide⟩) (atomSpan ⟨66,by decide⟩) (atomLeft ⟨66,by decide⟩) (atomRight ⟨66,by decide⟩) := by
  have hs : atomSpan ⟨66,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨66,by decide⟩ = (⟨974113,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨66,by decide⟩ = (⟨78319,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n66_0_0j0
  · exact n66_0_0j1
  · exact n66_0_0j2
  · exact n66_0_0j3
  · exact n66_0_0j4
  · exact n66_0_0j5
  · exact n66_0_0j6
  · exact n66_0_0j7
  · exact n66_0_0j8
  · exact n66_0_0j9
  · exact n66_0_0j10
private theorem n67_0_0j0 : SpanFeatureComponent (atomOwner ⟨67,by decide⟩) 0 (⟨78319,707788800,by decide,by decide⟩ : ℚ) (⟨190969,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n67_0_0v (by simp) n67_0_0t0
private theorem n67_0_0j1 : SpanFeatureComponent (atomOwner ⟨67,by decide⟩) 0 (⟨78319,707788800,by decide,by decide⟩ : ℚ) (⟨190969,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n67_0_0v (by simp) n67_0_0t1
private theorem n67_0_0j2 : SpanFeatureComponent (atomOwner ⟨67,by decide⟩) 0 (⟨78319,707788800,by decide,by decide⟩ : ℚ) (⟨190969,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n67_0_0v (by simp) n67_0_0t2
private theorem n67_0_0j3 : SpanFeatureComponent (atomOwner ⟨67,by decide⟩) 0 (⟨78319,707788800,by decide,by decide⟩ : ℚ) (⟨190969,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n67_0_0v (by simp) n67_0_0t3
private theorem n67_0_0j4 : SpanFeatureComponent (atomOwner ⟨67,by decide⟩) 0 (⟨78319,707788800,by decide,by decide⟩ : ℚ) (⟨190969,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n67_0_0v (by simp) n67_0_0t4
private theorem n67_0_0j5 : SpanFeatureComponent (atomOwner ⟨67,by decide⟩) 0 (⟨78319,707788800,by decide,by decide⟩ : ℚ) (⟨190969,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n67_0_0v (by simp) n67_0_0t5
private theorem n67_0_0j6 : SpanFeatureComponent (atomOwner ⟨67,by decide⟩) 0 (⟨78319,707788800,by decide,by decide⟩ : ℚ) (⟨190969,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n67_0_0v (fun _ => activeSpan0) n67_0_0t6
private theorem n67_0_0j7 : SpanFeatureComponent (atomOwner ⟨67,by decide⟩) 0 (⟨78319,707788800,by decide,by decide⟩ : ℚ) (⟨190969,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n67_0_0v (by simp) n67_0_0t7
private theorem n67_0_0j8 : SpanFeatureComponent (atomOwner ⟨67,by decide⟩) 0 (⟨78319,707788800,by decide,by decide⟩ : ℚ) (⟨190969,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n67_0_0v (by simp) n67_0_0t8
private theorem n67_0_0j9 : SpanFeatureComponent (atomOwner ⟨67,by decide⟩) 0 (⟨78319,707788800,by decide,by decide⟩ : ℚ) (⟨190969,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n67_0_0v (by simp) n67_0_0t9
private theorem n67_0_0j10 : SpanFeatureComponent (atomOwner ⟨67,by decide⟩) 0 (⟨78319,707788800,by decide,by decide⟩ : ℚ) (⟨190969,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue67_valid endpointValue68_valid endpointPass67_10
theorem atomReplay67 : Numerics.SpanFeatureBounds (atomOwner ⟨67,by decide⟩) (atomSpan ⟨67,by decide⟩) (atomLeft ⟨67,by decide⟩) (atomRight ⟨67,by decide⟩) := by
  have hs : atomSpan ⟨67,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨67,by decide⟩ = (⟨78319,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨67,by decide⟩ = (⟨190969,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n67_0_0j0
  · exact n67_0_0j1
  · exact n67_0_0j2
  · exact n67_0_0j3
  · exact n67_0_0j4
  · exact n67_0_0j5
  · exact n67_0_0j6
  · exact n67_0_0j7
  · exact n67_0_0j8
  · exact n67_0_0j9
  · exact n67_0_0j10
private theorem n68_0_0j0 : SpanFeatureComponent (atomOwner ⟨68,by decide⟩) 0 (⟨190969,1677721600,by decide,by decide⟩ : ℚ) (⟨26509,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n68_0_0v (by simp) n68_0_0t0
private theorem n68_0_0j1 : SpanFeatureComponent (atomOwner ⟨68,by decide⟩) 0 (⟨190969,1677721600,by decide,by decide⟩ : ℚ) (⟨26509,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n68_0_0v (by simp) n68_0_0t1
private theorem n68_0_0j2 : SpanFeatureComponent (atomOwner ⟨68,by decide⟩) 0 (⟨190969,1677721600,by decide,by decide⟩ : ℚ) (⟨26509,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n68_0_0v (by simp) n68_0_0t2
private theorem n68_0_0j3 : SpanFeatureComponent (atomOwner ⟨68,by decide⟩) 0 (⟨190969,1677721600,by decide,by decide⟩ : ℚ) (⟨26509,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n68_0_0v (by simp) n68_0_0t3
private theorem n68_0_0j4 : SpanFeatureComponent (atomOwner ⟨68,by decide⟩) 0 (⟨190969,1677721600,by decide,by decide⟩ : ℚ) (⟨26509,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n68_0_0v (by simp) n68_0_0t4
private theorem n68_0_0j5 : SpanFeatureComponent (atomOwner ⟨68,by decide⟩) 0 (⟨190969,1677721600,by decide,by decide⟩ : ℚ) (⟨26509,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n68_0_0v (by simp) n68_0_0t5
private theorem n68_0_0j6 : SpanFeatureComponent (atomOwner ⟨68,by decide⟩) 0 (⟨190969,1677721600,by decide,by decide⟩ : ℚ) (⟨26509,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n68_0_0v (fun _ => activeSpan0) n68_0_0t6
private theorem n68_0_0j7 : SpanFeatureComponent (atomOwner ⟨68,by decide⟩) 0 (⟨190969,1677721600,by decide,by decide⟩ : ℚ) (⟨26509,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n68_0_0v (by simp) n68_0_0t7
private theorem n68_0_0j8 : SpanFeatureComponent (atomOwner ⟨68,by decide⟩) 0 (⟨190969,1677721600,by decide,by decide⟩ : ℚ) (⟨26509,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n68_0_0v (by simp) n68_0_0t8
private theorem n68_0_0j9 : SpanFeatureComponent (atomOwner ⟨68,by decide⟩) 0 (⟨190969,1677721600,by decide,by decide⟩ : ℚ) (⟨26509,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n68_0_0v (by simp) n68_0_0t9
private theorem n68_0_0j10 : SpanFeatureComponent (atomOwner ⟨68,by decide⟩) 0 (⟨190969,1677721600,by decide,by decide⟩ : ℚ) (⟨26509,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue68_valid endpointValue69_valid endpointPass68_10
theorem atomReplay68 : Numerics.SpanFeatureBounds (atomOwner ⟨68,by decide⟩) (atomSpan ⟨68,by decide⟩) (atomLeft ⟨68,by decide⟩) (atomRight ⟨68,by decide⟩) := by
  have hs : atomSpan ⟨68,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨68,by decide⟩ = (⟨190969,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨68,by decide⟩ = (⟨26509,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n68_0_0j0
  · exact n68_0_0j1
  · exact n68_0_0j2
  · exact n68_0_0j3
  · exact n68_0_0j4
  · exact n68_0_0j5
  · exact n68_0_0j6
  · exact n68_0_0j7
  · exact n68_0_0j8
  · exact n68_0_0j9
  · exact n68_0_0j10
private theorem n69_0_0j0 : SpanFeatureComponent (atomOwner ⟨69,by decide⟩) 0 (⟨26509,226492416,by decide,by decide⟩ : ℚ) (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n69_0_0v (by simp) n69_0_0t0
private theorem n69_0_0j1 : SpanFeatureComponent (atomOwner ⟨69,by decide⟩) 0 (⟨26509,226492416,by decide,by decide⟩ : ℚ) (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n69_0_0v (by simp) n69_0_0t1
private theorem n69_0_0j2 : SpanFeatureComponent (atomOwner ⟨69,by decide⟩) 0 (⟨26509,226492416,by decide,by decide⟩ : ℚ) (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n69_0_0v (by simp) n69_0_0t2
private theorem n69_0_0j3 : SpanFeatureComponent (atomOwner ⟨69,by decide⟩) 0 (⟨26509,226492416,by decide,by decide⟩ : ℚ) (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n69_0_0v (by simp) n69_0_0t3
private theorem n69_0_0j4 : SpanFeatureComponent (atomOwner ⟨69,by decide⟩) 0 (⟨26509,226492416,by decide,by decide⟩ : ℚ) (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n69_0_0v (by simp) n69_0_0t4
private theorem n69_0_0j5 : SpanFeatureComponent (atomOwner ⟨69,by decide⟩) 0 (⟨26509,226492416,by decide,by decide⟩ : ℚ) (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n69_0_0v (by simp) n69_0_0t5
private theorem n69_0_0j6 : SpanFeatureComponent (atomOwner ⟨69,by decide⟩) 0 (⟨26509,226492416,by decide,by decide⟩ : ℚ) (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n69_0_0v (fun _ => activeSpan0) n69_0_0t6
private theorem n69_0_0j7 : SpanFeatureComponent (atomOwner ⟨69,by decide⟩) 0 (⟨26509,226492416,by decide,by decide⟩ : ℚ) (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n69_0_0v (by simp) n69_0_0t7
private theorem n69_0_0j8 : SpanFeatureComponent (atomOwner ⟨69,by decide⟩) 0 (⟨26509,226492416,by decide,by decide⟩ : ℚ) (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n69_0_0v (by simp) n69_0_0t8
private theorem n69_0_0j9 : SpanFeatureComponent (atomOwner ⟨69,by decide⟩) 0 (⟨26509,226492416,by decide,by decide⟩ : ℚ) (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n69_0_0v (by simp) n69_0_0t9
private theorem n69_0_0j10 : SpanFeatureComponent (atomOwner ⟨69,by decide⟩) 0 (⟨26509,226492416,by decide,by decide⟩ : ℚ) (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue69_valid endpointValue70_valid endpointPass69_10
theorem atomReplay69 : Numerics.SpanFeatureBounds (atomOwner ⟨69,by decide⟩) (atomSpan ⟨69,by decide⟩) (atomLeft ⟨69,by decide⟩) (atomRight ⟨69,by decide⟩) := by
  have hs : atomSpan ⟨69,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨69,by decide⟩ = (⟨26509,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨69,by decide⟩ = (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n69_0_0j0
  · exact n69_0_0j1
  · exact n69_0_0j2
  · exact n69_0_0j3
  · exact n69_0_0j4
  · exact n69_0_0j5
  · exact n69_0_0j6
  · exact n69_0_0j7
  · exact n69_0_0j8
  · exact n69_0_0j9
  · exact n69_0_0j10
private theorem n70_0_0j0 : SpanFeatureComponent (atomOwner ⟨70,by decide⟩) 0 (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) (⟨81,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n70_0_0v (by simp) n70_0_0t0
private theorem n70_0_0j1 : SpanFeatureComponent (atomOwner ⟨70,by decide⟩) 0 (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) (⟨81,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n70_0_0v (by simp) n70_0_0t1
private theorem n70_0_0j2 : SpanFeatureComponent (atomOwner ⟨70,by decide⟩) 0 (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) (⟨81,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n70_0_0v (by simp) n70_0_0t2
private theorem n70_0_0j3 : SpanFeatureComponent (atomOwner ⟨70,by decide⟩) 0 (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) (⟨81,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n70_0_0v (by simp) n70_0_0t3
private theorem n70_0_0j4 : SpanFeatureComponent (atomOwner ⟨70,by decide⟩) 0 (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) (⟨81,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n70_0_0v (by simp) n70_0_0t4
private theorem n70_0_0j5 : SpanFeatureComponent (atomOwner ⟨70,by decide⟩) 0 (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) (⟨81,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n70_0_0v (by simp) n70_0_0t5
private theorem n70_0_0j6 : SpanFeatureComponent (atomOwner ⟨70,by decide⟩) 0 (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) (⟨81,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n70_0_0v (fun _ => activeSpan0) n70_0_0t6
private theorem n70_0_0j7 : SpanFeatureComponent (atomOwner ⟨70,by decide⟩) 0 (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) (⟨81,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n70_0_0v (by simp) n70_0_0t7
private theorem n70_0_0j8 : SpanFeatureComponent (atomOwner ⟨70,by decide⟩) 0 (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) (⟨81,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n70_0_0v (by simp) n70_0_0t8
private theorem n70_0_0j9 : SpanFeatureComponent (atomOwner ⟨70,by decide⟩) 0 (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) (⟨81,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n70_0_0v (by simp) n70_0_0t9
private theorem n70_0_0j10 : SpanFeatureComponent (atomOwner ⟨70,by decide⟩) 0 (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) (⟨81,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue70_valid endpointValue71_valid endpointPass70_10
theorem atomReplay70 : Numerics.SpanFeatureBounds (atomOwner ⟨70,by decide⟩) (atomSpan ⟨70,by decide⟩) (atomLeft ⟨70,by decide⟩) (atomRight ⟨70,by decide⟩) := by
  have hs : atomSpan ⟨70,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨70,by decide⟩ = (⟨5449321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨70,by decide⟩ = (⟨81,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n70_0_0j0
  · exact n70_0_0j1
  · exact n70_0_0j2
  · exact n70_0_0j3
  · exact n70_0_0j4
  · exact n70_0_0j5
  · exact n70_0_0j6
  · exact n70_0_0j7
  · exact n70_0_0j8
  · exact n70_0_0j9
  · exact n70_0_0j10
private theorem n71_0_0j0 : SpanFeatureComponent (atomOwner ⟨71,by decide⟩) 0 (⟨81,655360,by decide,by decide⟩ : ℚ) (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n71_0_0v (by simp) n71_0_0t0
private theorem n71_0_0j1 : SpanFeatureComponent (atomOwner ⟨71,by decide⟩) 0 (⟨81,655360,by decide,by decide⟩ : ℚ) (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n71_0_0v (by simp) n71_0_0t1
private theorem n71_0_0j2 : SpanFeatureComponent (atomOwner ⟨71,by decide⟩) 0 (⟨81,655360,by decide,by decide⟩ : ℚ) (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n71_0_0v (by simp) n71_0_0t2
private theorem n71_0_0j3 : SpanFeatureComponent (atomOwner ⟨71,by decide⟩) 0 (⟨81,655360,by decide,by decide⟩ : ℚ) (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n71_0_0v (by simp) n71_0_0t3
private theorem n71_0_0j5 : SpanFeatureComponent (atomOwner ⟨71,by decide⟩) 0 (⟨81,655360,by decide,by decide⟩ : ℚ) (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n71_0_0v (by simp) n71_0_0t5
private theorem n71_0_0j6 : SpanFeatureComponent (atomOwner ⟨71,by decide⟩) 0 (⟨81,655360,by decide,by decide⟩ : ℚ) (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n71_0_0v (fun _ => activeSpan0) n71_0_0t6
private theorem n71_0_0j7 : SpanFeatureComponent (atomOwner ⟨71,by decide⟩) 0 (⟨81,655360,by decide,by decide⟩ : ℚ) (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n71_0_0v (by simp) n71_0_0t7
private theorem n71_0_0j8 : SpanFeatureComponent (atomOwner ⟨71,by decide⟩) 0 (⟨81,655360,by decide,by decide⟩ : ℚ) (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n71_0_0v (by simp) n71_0_0t8
private theorem n71_0_0j9 : SpanFeatureComponent (atomOwner ⟨71,by decide⟩) 0 (⟨81,655360,by decide,by decide⟩ : ℚ) (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n71_0_0v (by simp) n71_0_0t9
private theorem n71_0_0j4 : SpanFeatureComponent (atomOwner ⟨71,by decide⟩) 0 (⟨81,655360,by decide,by decide⟩ : ℚ) (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion0.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue71_valid endpointValue72_valid endpointPass71_4
private theorem n71_0_0j10 : SpanFeatureComponent (atomOwner ⟨71,by decide⟩) 0 (⟨81,655360,by decide,by decide⟩ : ℚ) (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue71_valid endpointValue72_valid endpointPass71_10
theorem atomReplay71 : Numerics.SpanFeatureBounds (atomOwner ⟨71,by decide⟩) (atomSpan ⟨71,by decide⟩) (atomLeft ⟨71,by decide⟩) (atomRight ⟨71,by decide⟩) := by
  have hs : atomSpan ⟨71,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨71,by decide⟩ = (⟨81,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨71,by decide⟩ = (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n71_0_0j0
  · exact n71_0_0j1
  · exact n71_0_0j2
  · exact n71_0_0j3
  · exact n71_0_0j4
  · exact n71_0_0j5
  · exact n71_0_0j6
  · exact n71_0_0j7
  · exact n71_0_0j8
  · exact n71_0_0j9
  · exact n71_0_0j10
private theorem n72_0_0j0 : SpanFeatureComponent (atomOwner ⟨72,by decide⟩) 0 (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) (⟨737891,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n72_0_0v (by simp) n72_0_0t0
private theorem n72_0_0j1 : SpanFeatureComponent (atomOwner ⟨72,by decide⟩) 0 (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) (⟨737891,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n72_0_0v (by simp) n72_0_0t1
private theorem n72_0_0j2 : SpanFeatureComponent (atomOwner ⟨72,by decide⟩) 0 (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) (⟨737891,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n72_0_0v (by simp) n72_0_0t2
private theorem n72_0_0j3 : SpanFeatureComponent (atomOwner ⟨72,by decide⟩) 0 (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) (⟨737891,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n72_0_0v (by simp) n72_0_0t3
private theorem n72_0_0j4 : SpanFeatureComponent (atomOwner ⟨72,by decide⟩) 0 (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) (⟨737891,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n72_0_0v (by simp) n72_0_0t4
private theorem n72_0_0j5 : SpanFeatureComponent (atomOwner ⟨72,by decide⟩) 0 (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) (⟨737891,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n72_0_0v (by simp) n72_0_0t5
private theorem n72_0_0j6 : SpanFeatureComponent (atomOwner ⟨72,by decide⟩) 0 (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) (⟨737891,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n72_0_0v (fun _ => activeSpan0) n72_0_0t6
private theorem n72_0_0j7 : SpanFeatureComponent (atomOwner ⟨72,by decide⟩) 0 (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) (⟨737891,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n72_0_0v (by simp) n72_0_0t7
private theorem n72_0_0j8 : SpanFeatureComponent (atomOwner ⟨72,by decide⟩) 0 (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) (⟨737891,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n72_0_0v (by simp) n72_0_0t8
private theorem n72_0_0j9 : SpanFeatureComponent (atomOwner ⟨72,by decide⟩) 0 (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) (⟨737891,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n72_0_0v (by simp) n72_0_0t9
private theorem n72_0_0j10 : SpanFeatureComponent (atomOwner ⟨72,by decide⟩) 0 (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) (⟨737891,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue72_valid endpointValue73_valid endpointPass72_10
theorem atomReplay72 : Numerics.SpanFeatureBounds (atomOwner ⟨72,by decide⟩) (atomSpan ⟨72,by decide⟩) (atomLeft ⟨72,by decide⟩) (atomRight ⟨72,by decide⟩) := by
  have hs : atomSpan ⟨72,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨72,by decide⟩ = (⟨5749991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨72,by decide⟩ = (⟨737891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n72_0_0j0
  · exact n72_0_0j1
  · exact n72_0_0j2
  · exact n72_0_0j3
  · exact n72_0_0j4
  · exact n72_0_0j5
  · exact n72_0_0j6
  · exact n72_0_0j7
  · exact n72_0_0j8
  · exact n72_0_0j9
  · exact n72_0_0j10
private theorem n73_0_0j0 : SpanFeatureComponent (atomOwner ⟨73,by decide⟩) 0 (⟨737891,5662310400,by decide,by decide⟩ : ℚ) (⟨8975,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n73_0_0v (by simp) n73_0_0t0
private theorem n73_0_0j1 : SpanFeatureComponent (atomOwner ⟨73,by decide⟩) 0 (⟨737891,5662310400,by decide,by decide⟩ : ℚ) (⟨8975,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n73_0_0v (by simp) n73_0_0t1
private theorem n73_0_0j2 : SpanFeatureComponent (atomOwner ⟨73,by decide⟩) 0 (⟨737891,5662310400,by decide,by decide⟩ : ℚ) (⟨8975,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n73_0_0v (by simp) n73_0_0t2
private theorem n73_0_0j3 : SpanFeatureComponent (atomOwner ⟨73,by decide⟩) 0 (⟨737891,5662310400,by decide,by decide⟩ : ℚ) (⟨8975,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n73_0_0v (by simp) n73_0_0t3
private theorem n73_0_0j5 : SpanFeatureComponent (atomOwner ⟨73,by decide⟩) 0 (⟨737891,5662310400,by decide,by decide⟩ : ℚ) (⟨8975,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n73_0_0v (by simp) n73_0_0t5
private theorem n73_0_0j6 : SpanFeatureComponent (atomOwner ⟨73,by decide⟩) 0 (⟨737891,5662310400,by decide,by decide⟩ : ℚ) (⟨8975,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n73_0_0v (fun _ => activeSpan0) n73_0_0t6
private theorem n73_0_0j7 : SpanFeatureComponent (atomOwner ⟨73,by decide⟩) 0 (⟨737891,5662310400,by decide,by decide⟩ : ℚ) (⟨8975,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n73_0_0v (by simp) n73_0_0t7
private theorem n73_0_0j8 : SpanFeatureComponent (atomOwner ⟨73,by decide⟩) 0 (⟨737891,5662310400,by decide,by decide⟩ : ℚ) (⟨8975,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n73_0_0v (by simp) n73_0_0t8
private theorem n73_0_0j9 : SpanFeatureComponent (atomOwner ⟨73,by decide⟩) 0 (⟨737891,5662310400,by decide,by decide⟩ : ℚ) (⟨8975,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n73_0_0v (by simp) n73_0_0t9
private theorem n73_0_0j4 : SpanFeatureComponent (atomOwner ⟨73,by decide⟩) 0 (⟨737891,5662310400,by decide,by decide⟩ : ℚ) (⟨8975,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion1.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue73_valid endpointValue74_valid endpointPass73_4
private theorem n73_0_0j10 : SpanFeatureComponent (atomOwner ⟨73,by decide⟩) 0 (⟨737891,5662310400,by decide,by decide⟩ : ℚ) (⟨8975,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue73_valid endpointValue74_valid endpointPass73_10
theorem atomReplay73 : Numerics.SpanFeatureBounds (atomOwner ⟨73,by decide⟩) (atomSpan ⟨73,by decide⟩) (atomLeft ⟨73,by decide⟩) (atomRight ⟨73,by decide⟩) := by
  have hs : atomSpan ⟨73,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨73,by decide⟩ = (⟨737891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨73,by decide⟩ = (⟨8975,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n73_0_0j0
  · exact n73_0_0j1
  · exact n73_0_0j2
  · exact n73_0_0j3
  · exact n73_0_0j4
  · exact n73_0_0j5
  · exact n73_0_0j6
  · exact n73_0_0j7
  · exact n73_0_0j8
  · exact n73_0_0j9
  · exact n73_0_0j10
private theorem n74_0_0j0 : SpanFeatureComponent (atomOwner ⟨74,by decide⟩) 0 (⟨8975,67108864,by decide,by decide⟩ : ℚ) (⟨97109,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n74_0_0v (by simp) n74_0_0t0
private theorem n74_0_0j1 : SpanFeatureComponent (atomOwner ⟨74,by decide⟩) 0 (⟨8975,67108864,by decide,by decide⟩ : ℚ) (⟨97109,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n74_0_0v (by simp) n74_0_0t1
private theorem n74_0_0j2 : SpanFeatureComponent (atomOwner ⟨74,by decide⟩) 0 (⟨8975,67108864,by decide,by decide⟩ : ℚ) (⟨97109,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n74_0_0v (by simp) n74_0_0t2
private theorem n74_0_0j3 : SpanFeatureComponent (atomOwner ⟨74,by decide⟩) 0 (⟨8975,67108864,by decide,by decide⟩ : ℚ) (⟨97109,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n74_0_0v (by simp) n74_0_0t3
private theorem n74_0_0j4 : SpanFeatureComponent (atomOwner ⟨74,by decide⟩) 0 (⟨8975,67108864,by decide,by decide⟩ : ℚ) (⟨97109,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n74_0_0v (by simp) n74_0_0t4
private theorem n74_0_0j5 : SpanFeatureComponent (atomOwner ⟨74,by decide⟩) 0 (⟨8975,67108864,by decide,by decide⟩ : ℚ) (⟨97109,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n74_0_0v (by simp) n74_0_0t5
private theorem n74_0_0j6 : SpanFeatureComponent (atomOwner ⟨74,by decide⟩) 0 (⟨8975,67108864,by decide,by decide⟩ : ℚ) (⟨97109,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n74_0_0v (fun _ => activeSpan0) n74_0_0t6
private theorem n74_0_0j7 : SpanFeatureComponent (atomOwner ⟨74,by decide⟩) 0 (⟨8975,67108864,by decide,by decide⟩ : ℚ) (⟨97109,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n74_0_0v (by simp) n74_0_0t7
private theorem n74_0_0j8 : SpanFeatureComponent (atomOwner ⟨74,by decide⟩) 0 (⟨8975,67108864,by decide,by decide⟩ : ℚ) (⟨97109,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n74_0_0v (by simp) n74_0_0t8
private theorem n74_0_0j9 : SpanFeatureComponent (atomOwner ⟨74,by decide⟩) 0 (⟨8975,67108864,by decide,by decide⟩ : ℚ) (⟨97109,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n74_0_0v (by simp) n74_0_0t9
private theorem n74_0_0j10 : SpanFeatureComponent (atomOwner ⟨74,by decide⟩) 0 (⟨8975,67108864,by decide,by decide⟩ : ℚ) (⟨97109,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue74_valid endpointValue75_valid endpointPass74_10
theorem atomReplay74 : Numerics.SpanFeatureBounds (atomOwner ⟨74,by decide⟩) (atomSpan ⟨74,by decide⟩) (atomLeft ⟨74,by decide⟩) (atomRight ⟨74,by decide⟩) := by
  have hs : atomSpan ⟨74,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨74,by decide⟩ = (⟨8975,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨74,by decide⟩ = (⟨97109,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n74_0_0j0
  · exact n74_0_0j1
  · exact n74_0_0j2
  · exact n74_0_0j3
  · exact n74_0_0j4
  · exact n74_0_0j5
  · exact n74_0_0j6
  · exact n74_0_0j7
  · exact n74_0_0j8
  · exact n74_0_0j9
  · exact n74_0_0j10
private theorem n75_0_0j0 : SpanFeatureComponent (atomOwner ⟨75,by decide⟩) 0 (⟨97109,707788800,by decide,by decide⟩ : ℚ) (⟨254947,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n75_0_0v (by simp) n75_0_0t0
private theorem n75_0_0j1 : SpanFeatureComponent (atomOwner ⟨75,by decide⟩) 0 (⟨97109,707788800,by decide,by decide⟩ : ℚ) (⟨254947,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n75_0_0v (by simp) n75_0_0t1
private theorem n75_0_0j2 : SpanFeatureComponent (atomOwner ⟨75,by decide⟩) 0 (⟨97109,707788800,by decide,by decide⟩ : ℚ) (⟨254947,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n75_0_0v (by simp) n75_0_0t2
private theorem n75_0_0j3 : SpanFeatureComponent (atomOwner ⟨75,by decide⟩) 0 (⟨97109,707788800,by decide,by decide⟩ : ℚ) (⟨254947,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n75_0_0v (by simp) n75_0_0t3
private theorem n75_0_0j5 : SpanFeatureComponent (atomOwner ⟨75,by decide⟩) 0 (⟨97109,707788800,by decide,by decide⟩ : ℚ) (⟨254947,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n75_0_0v (by simp) n75_0_0t5
private theorem n75_0_0j6 : SpanFeatureComponent (atomOwner ⟨75,by decide⟩) 0 (⟨97109,707788800,by decide,by decide⟩ : ℚ) (⟨254947,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n75_0_0v (fun _ => activeSpan0) n75_0_0t6
private theorem n75_0_0j7 : SpanFeatureComponent (atomOwner ⟨75,by decide⟩) 0 (⟨97109,707788800,by decide,by decide⟩ : ℚ) (⟨254947,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n75_0_0v (by simp) n75_0_0t7
private theorem n75_0_0j8 : SpanFeatureComponent (atomOwner ⟨75,by decide⟩) 0 (⟨97109,707788800,by decide,by decide⟩ : ℚ) (⟨254947,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n75_0_0v (by simp) n75_0_0t8
private theorem n75_0_0j9 : SpanFeatureComponent (atomOwner ⟨75,by decide⟩) 0 (⟨97109,707788800,by decide,by decide⟩ : ℚ) (⟨254947,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n75_0_0v (by simp) n75_0_0t9
private theorem n75_0_0j4 : SpanFeatureComponent (atomOwner ⟨75,by decide⟩) 0 (⟨97109,707788800,by decide,by decide⟩ : ℚ) (⟨254947,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion2.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue75_valid endpointValue76_valid endpointPass75_4
private theorem n75_0_0j10 : SpanFeatureComponent (atomOwner ⟨75,by decide⟩) 0 (⟨97109,707788800,by decide,by decide⟩ : ℚ) (⟨254947,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue75_valid endpointValue76_valid endpointPass75_10
theorem atomReplay75 : Numerics.SpanFeatureBounds (atomOwner ⟨75,by decide⟩) (atomSpan ⟨75,by decide⟩) (atomLeft ⟨75,by decide⟩) (atomRight ⟨75,by decide⟩) := by
  have hs : atomSpan ⟨75,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨75,by decide⟩ = (⟨97109,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨75,by decide⟩ = (⟨254947,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n75_0_0j0
  · exact n75_0_0j1
  · exact n75_0_0j2
  · exact n75_0_0j3
  · exact n75_0_0j4
  · exact n75_0_0j5
  · exact n75_0_0j6
  · exact n75_0_0j7
  · exact n75_0_0j8
  · exact n75_0_0j9
  · exact n75_0_0j10
private theorem n76_0_0j0 : SpanFeatureComponent (atomOwner ⟨76,by decide⟩) 0 (⟨254947,1811939328,by decide,by decide⟩ : ℚ) (⟨30251,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n76_0_0v (by simp) n76_0_0t0
private theorem n76_0_0j1 : SpanFeatureComponent (atomOwner ⟨76,by decide⟩) 0 (⟨254947,1811939328,by decide,by decide⟩ : ℚ) (⟨30251,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n76_0_0v (by simp) n76_0_0t1
private theorem n76_0_0j2 : SpanFeatureComponent (atomOwner ⟨76,by decide⟩) 0 (⟨254947,1811939328,by decide,by decide⟩ : ℚ) (⟨30251,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n76_0_0v (by simp) n76_0_0t2
private theorem n76_0_0j3 : SpanFeatureComponent (atomOwner ⟨76,by decide⟩) 0 (⟨254947,1811939328,by decide,by decide⟩ : ℚ) (⟨30251,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n76_0_0v (by simp) n76_0_0t3
private theorem n76_0_0j5 : SpanFeatureComponent (atomOwner ⟨76,by decide⟩) 0 (⟨254947,1811939328,by decide,by decide⟩ : ℚ) (⟨30251,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n76_0_0v (by simp) n76_0_0t5
private theorem n76_0_0j6 : SpanFeatureComponent (atomOwner ⟨76,by decide⟩) 0 (⟨254947,1811939328,by decide,by decide⟩ : ℚ) (⟨30251,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n76_0_0v (fun _ => activeSpan0) n76_0_0t6
private theorem n76_0_0j7 : SpanFeatureComponent (atomOwner ⟨76,by decide⟩) 0 (⟨254947,1811939328,by decide,by decide⟩ : ℚ) (⟨30251,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n76_0_0v (by simp) n76_0_0t7
private theorem n76_0_0j8 : SpanFeatureComponent (atomOwner ⟨76,by decide⟩) 0 (⟨254947,1811939328,by decide,by decide⟩ : ℚ) (⟨30251,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n76_0_0v (by simp) n76_0_0t8
private theorem n76_0_0j9 : SpanFeatureComponent (atomOwner ⟨76,by decide⟩) 0 (⟨254947,1811939328,by decide,by decide⟩ : ℚ) (⟨30251,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n76_0_0v (by simp) n76_0_0t9
private theorem n76_0_0j4 : SpanFeatureComponent (atomOwner ⟨76,by decide⟩) 0 (⟨254947,1811939328,by decide,by decide⟩ : ℚ) (⟨30251,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion2.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue76_valid endpointValue77_valid endpointPass76_4
private theorem n76_0_0j10 : SpanFeatureComponent (atomOwner ⟨76,by decide⟩) 0 (⟨254947,1811939328,by decide,by decide⟩ : ℚ) (⟨30251,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue76_valid endpointValue77_valid endpointPass76_10
theorem atomReplay76 : Numerics.SpanFeatureBounds (atomOwner ⟨76,by decide⟩) (atomSpan ⟨76,by decide⟩) (atomLeft ⟨76,by decide⟩) (atomRight ⟨76,by decide⟩) := by
  have hs : atomSpan ⟨76,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨76,by decide⟩ = (⟨254947,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨76,by decide⟩ = (⟨30251,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n76_0_0j0
  · exact n76_0_0j1
  · exact n76_0_0j2
  · exact n76_0_0j3
  · exact n76_0_0j4
  · exact n76_0_0j5
  · exact n76_0_0j6
  · exact n76_0_0j7
  · exact n76_0_0j8
  · exact n76_0_0j9
  · exact n76_0_0j10
private theorem n77_0_0j0 : SpanFeatureComponent (atomOwner ⟨77,by decide⟩) 0 (⟨30251,209715200,by decide,by decide⟩ : ℚ) (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n77_0_0v (by simp) n77_0_0t0
private theorem n77_0_0j1 : SpanFeatureComponent (atomOwner ⟨77,by decide⟩) 0 (⟨30251,209715200,by decide,by decide⟩ : ℚ) (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n77_0_0v (by simp) n77_0_0t1
private theorem n77_0_0j2 : SpanFeatureComponent (atomOwner ⟨77,by decide⟩) 0 (⟨30251,209715200,by decide,by decide⟩ : ℚ) (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n77_0_0v (by simp) n77_0_0t2
private theorem n77_0_0j3 : SpanFeatureComponent (atomOwner ⟨77,by decide⟩) 0 (⟨30251,209715200,by decide,by decide⟩ : ℚ) (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n77_0_0v (by simp) n77_0_0t3
private theorem n77_0_0j5 : SpanFeatureComponent (atomOwner ⟨77,by decide⟩) 0 (⟨30251,209715200,by decide,by decide⟩ : ℚ) (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n77_0_0v (by simp) n77_0_0t5
private theorem n77_0_0j6 : SpanFeatureComponent (atomOwner ⟨77,by decide⟩) 0 (⟨30251,209715200,by decide,by decide⟩ : ℚ) (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n77_0_0v (fun _ => activeSpan0) n77_0_0t6
private theorem n77_0_0j7 : SpanFeatureComponent (atomOwner ⟨77,by decide⟩) 0 (⟨30251,209715200,by decide,by decide⟩ : ℚ) (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n77_0_0v (by simp) n77_0_0t7
private theorem n77_0_0j8 : SpanFeatureComponent (atomOwner ⟨77,by decide⟩) 0 (⟨30251,209715200,by decide,by decide⟩ : ℚ) (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n77_0_0v (by simp) n77_0_0t8
private theorem n77_0_0j9 : SpanFeatureComponent (atomOwner ⟨77,by decide⟩) 0 (⟨30251,209715200,by decide,by decide⟩ : ℚ) (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n77_0_0v (by simp) n77_0_0t9
private theorem n77_0_0j4 : SpanFeatureComponent (atomOwner ⟨77,by decide⟩) 0 (⟨30251,209715200,by decide,by decide⟩ : ℚ) (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion2.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue77_valid endpointValue78_valid endpointPass77_4
private theorem n77_0_0j10 : SpanFeatureComponent (atomOwner ⟨77,by decide⟩) 0 (⟨30251,209715200,by decide,by decide⟩ : ℚ) (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue77_valid endpointValue78_valid endpointPass77_10
theorem atomReplay77 : Numerics.SpanFeatureBounds (atomOwner ⟨77,by decide⟩) (atomSpan ⟨77,by decide⟩) (atomLeft ⟨77,by decide⟩) (atomRight ⟨77,by decide⟩) := by
  have hs : atomSpan ⟨77,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨77,by decide⟩ = (⟨30251,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨77,by decide⟩ = (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n77_0_0j0
  · exact n77_0_0j1
  · exact n77_0_0j2
  · exact n77_0_0j3
  · exact n77_0_0j4
  · exact n77_0_0j5
  · exact n77_0_0j6
  · exact n77_0_0j7
  · exact n77_0_0j8
  · exact n77_0_0j9
  · exact n77_0_0j10
private theorem n78_0_0j0 : SpanFeatureComponent (atomOwner ⟨78,by decide⟩) 0 (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) (⟨67,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n78_0_0v (by simp) n78_0_0t0
private theorem n78_0_0j1 : SpanFeatureComponent (atomOwner ⟨78,by decide⟩) 0 (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) (⟨67,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n78_0_0v (by simp) n78_0_0t1
private theorem n78_0_0j2 : SpanFeatureComponent (atomOwner ⟨78,by decide⟩) 0 (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) (⟨67,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n78_0_0v (by simp) n78_0_0t2
private theorem n78_0_0j3 : SpanFeatureComponent (atomOwner ⟨78,by decide⟩) 0 (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) (⟨67,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n78_0_0v (by simp) n78_0_0t3
private theorem n78_0_0j5 : SpanFeatureComponent (atomOwner ⟨78,by decide⟩) 0 (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) (⟨67,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n78_0_0v (by simp) n78_0_0t5
private theorem n78_0_0j6 : SpanFeatureComponent (atomOwner ⟨78,by decide⟩) 0 (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) (⟨67,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n78_0_0v (fun _ => activeSpan0) n78_0_0t6
private theorem n78_0_0j7 : SpanFeatureComponent (atomOwner ⟨78,by decide⟩) 0 (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) (⟨67,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n78_0_0v (by simp) n78_0_0t7
private theorem n78_0_0j8 : SpanFeatureComponent (atomOwner ⟨78,by decide⟩) 0 (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) (⟨67,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n78_0_0v (by simp) n78_0_0t8
private theorem n78_0_0j9 : SpanFeatureComponent (atomOwner ⟨78,by decide⟩) 0 (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) (⟨67,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n78_0_0v (by simp) n78_0_0t9
private theorem n78_0_0j4 : SpanFeatureComponent (atomOwner ⟨78,by decide⟩) 0 (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) (⟨67,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion2.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue78_valid endpointValue79_valid endpointPass78_4
private theorem n78_0_0j10 : SpanFeatureComponent (atomOwner ⟨78,by decide⟩) 0 (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) (⟨67,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue78_valid endpointValue79_valid endpointPass78_10
theorem atomReplay78 : Numerics.SpanFeatureBounds (atomOwner ⟨78,by decide⟩) (atomSpan ⟨78,by decide⟩) (atomLeft ⟨78,by decide⟩) (atomRight ⟨78,by decide⟩) := by
  have hs : atomSpan ⟨78,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨78,by decide⟩ = (⟨6696593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨78,by decide⟩ = (⟨67,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n78_0_0j0
  · exact n78_0_0j1
  · exact n78_0_0j2
  · exact n78_0_0j3
  · exact n78_0_0j4
  · exact n78_0_0j5
  · exact n78_0_0j6
  · exact n78_0_0j7
  · exact n78_0_0j8
  · exact n78_0_0j9
  · exact n78_0_0j10
private theorem n79_0_0j0 : SpanFeatureComponent (atomOwner ⟨79,by decide⟩) 0 (⟨67,442368,by decide,by decide⟩ : ℚ) (⟨260253,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n79_0_0v (by simp) n79_0_0t0
private theorem n79_0_0j1 : SpanFeatureComponent (atomOwner ⟨79,by decide⟩) 0 (⟨67,442368,by decide,by decide⟩ : ℚ) (⟨260253,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n79_0_0v (by simp) n79_0_0t1
private theorem n79_0_0j2 : SpanFeatureComponent (atomOwner ⟨79,by decide⟩) 0 (⟨67,442368,by decide,by decide⟩ : ℚ) (⟨260253,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n79_0_0v (by simp) n79_0_0t2
private theorem n79_0_0j3 : SpanFeatureComponent (atomOwner ⟨79,by decide⟩) 0 (⟨67,442368,by decide,by decide⟩ : ℚ) (⟨260253,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n79_0_0v (by simp) n79_0_0t3
private theorem n79_0_0j5 : SpanFeatureComponent (atomOwner ⟨79,by decide⟩) 0 (⟨67,442368,by decide,by decide⟩ : ℚ) (⟨260253,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n79_0_0v (by simp) n79_0_0t5
private theorem n79_0_0j6 : SpanFeatureComponent (atomOwner ⟨79,by decide⟩) 0 (⟨67,442368,by decide,by decide⟩ : ℚ) (⟨260253,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n79_0_0v (fun _ => activeSpan0) n79_0_0t6
private theorem n79_0_0j7 : SpanFeatureComponent (atomOwner ⟨79,by decide⟩) 0 (⟨67,442368,by decide,by decide⟩ : ℚ) (⟨260253,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n79_0_0v (by simp) n79_0_0t7
private theorem n79_0_0j8 : SpanFeatureComponent (atomOwner ⟨79,by decide⟩) 0 (⟨67,442368,by decide,by decide⟩ : ℚ) (⟨260253,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n79_0_0v (by simp) n79_0_0t8
private theorem n79_0_0j9 : SpanFeatureComponent (atomOwner ⟨79,by decide⟩) 0 (⟨67,442368,by decide,by decide⟩ : ℚ) (⟨260253,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n79_0_0v (by simp) n79_0_0t9
private theorem n79_0_0j4 : SpanFeatureComponent (atomOwner ⟨79,by decide⟩) 0 (⟨67,442368,by decide,by decide⟩ : ℚ) (⟨260253,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion2.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue79_valid endpointValue80_valid endpointPass79_4
private theorem n79_0_0j10 : SpanFeatureComponent (atomOwner ⟨79,by decide⟩) 0 (⟨67,442368,by decide,by decide⟩ : ℚ) (⟨260253,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion223.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue79_valid endpointValue80_valid endpointPass79_10
theorem atomReplay79 : Numerics.SpanFeatureBounds (atomOwner ⟨79,by decide⟩) (atomSpan ⟨79,by decide⟩) (atomLeft ⟨79,by decide⟩) (atomRight ⟨79,by decide⟩) := by
  have hs : atomSpan ⟨79,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨79,by decide⟩ = (⟨67,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨79,by decide⟩ = (⟨260253,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n79_0_0j0
  · exact n79_0_0j1
  · exact n79_0_0j2
  · exact n79_0_0j3
  · exact n79_0_0j4
  · exact n79_0_0j5
  · exact n79_0_0j6
  · exact n79_0_0j7
  · exact n79_0_0j8
  · exact n79_0_0j9
  · exact n79_0_0j10
private theorem n80_0_0j0 : SpanFeatureComponent (atomOwner ⟨80,by decide⟩) 0 (⟨260253,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n80_0_0v (by simp) n80_0_0t0
private theorem n80_0_0j1 : SpanFeatureComponent (atomOwner ⟨80,by decide⟩) 0 (⟨260253,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n80_0_0v (by simp) n80_0_0t1
private theorem n80_0_0j2 : SpanFeatureComponent (atomOwner ⟨80,by decide⟩) 0 (⟨260253,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n80_0_0v (by simp) n80_0_0t2
private theorem n80_0_0j3 : SpanFeatureComponent (atomOwner ⟨80,by decide⟩) 0 (⟨260253,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n80_0_0v (by simp) n80_0_0t3
private theorem n80_0_0j4 : SpanFeatureComponent (atomOwner ⟨80,by decide⟩) 0 (⟨260253,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n80_0_0v (by simp) n80_0_0t4
private theorem n80_0_0j5 : SpanFeatureComponent (atomOwner ⟨80,by decide⟩) 0 (⟨260253,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n80_0_0v (by simp) n80_0_0t5
private theorem n80_0_0j6 : SpanFeatureComponent (atomOwner ⟨80,by decide⟩) 0 (⟨260253,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n80_0_0v (fun _ => activeSpan0) n80_0_0t6
private theorem n80_0_0j7 : SpanFeatureComponent (atomOwner ⟨80,by decide⟩) 0 (⟨260253,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n80_0_0v (by simp) n80_0_0t7
private theorem n80_0_0j8 : SpanFeatureComponent (atomOwner ⟨80,by decide⟩) 0 (⟨260253,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n80_0_0v (by simp) n80_0_0t8
private theorem n80_0_0j9 : SpanFeatureComponent (atomOwner ⟨80,by decide⟩) 0 (⟨260253,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n80_0_0v (by simp) n80_0_0t9
private theorem n80_0_0j10 : SpanFeatureComponent (atomOwner ⟨80,by decide⟩) 0 (⟨260253,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n80_0_0v (by simp) n80_0_0t10
theorem atomReplay80 : Numerics.SpanFeatureBounds (atomOwner ⟨80,by decide⟩) (atomSpan ⟨80,by decide⟩) (atomLeft ⟨80,by decide⟩) (atomRight ⟨80,by decide⟩) := by
  have hs : atomSpan ⟨80,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨80,by decide⟩ = (⟨260253,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨80,by decide⟩ = (⟨179867,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n80_0_0j0
  · exact n80_0_0j1
  · exact n80_0_0j2
  · exact n80_0_0j3
  · exact n80_0_0j4
  · exact n80_0_0j5
  · exact n80_0_0j6
  · exact n80_0_0j7
  · exact n80_0_0j8
  · exact n80_0_0j9
  · exact n80_0_0j10
private theorem n81_0_0j0 : SpanFeatureComponent (atomOwner ⟨81,by decide⟩) 0 (⟨179867,1132462080,by decide,by decide⟩ : ℚ) (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n81_0_0v (by simp) n81_0_0t0
private theorem n81_0_0j1 : SpanFeatureComponent (atomOwner ⟨81,by decide⟩) 0 (⟨179867,1132462080,by decide,by decide⟩ : ℚ) (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n81_0_0v (by simp) n81_0_0t1
private theorem n81_0_0j2 : SpanFeatureComponent (atomOwner ⟨81,by decide⟩) 0 (⟨179867,1132462080,by decide,by decide⟩ : ℚ) (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n81_0_0v (by simp) n81_0_0t2
private theorem n81_0_0j3 : SpanFeatureComponent (atomOwner ⟨81,by decide⟩) 0 (⟨179867,1132462080,by decide,by decide⟩ : ℚ) (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n81_0_0v (by simp) n81_0_0t3
private theorem n81_0_0j5 : SpanFeatureComponent (atomOwner ⟨81,by decide⟩) 0 (⟨179867,1132462080,by decide,by decide⟩ : ℚ) (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n81_0_0v (by simp) n81_0_0t5
private theorem n81_0_0j6 : SpanFeatureComponent (atomOwner ⟨81,by decide⟩) 0 (⟨179867,1132462080,by decide,by decide⟩ : ℚ) (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n81_0_0v (fun _ => activeSpan0) n81_0_0t6
private theorem n81_0_0j7 : SpanFeatureComponent (atomOwner ⟨81,by decide⟩) 0 (⟨179867,1132462080,by decide,by decide⟩ : ℚ) (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n81_0_0v (by simp) n81_0_0t7
private theorem n81_0_0j8 : SpanFeatureComponent (atomOwner ⟨81,by decide⟩) 0 (⟨179867,1132462080,by decide,by decide⟩ : ℚ) (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n81_0_0v (by simp) n81_0_0t8
private theorem n81_0_0j9 : SpanFeatureComponent (atomOwner ⟨81,by decide⟩) 0 (⟨179867,1132462080,by decide,by decide⟩ : ℚ) (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n81_0_0v (by simp) n81_0_0t9
private theorem n81_0_0j4 : SpanFeatureComponent (atomOwner ⟨81,by decide⟩) 0 (⟨179867,1132462080,by decide,by decide⟩ : ℚ) (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue81_valid endpointValue82_valid endpointPass81_4
private theorem n81_0_0j10 : SpanFeatureComponent (atomOwner ⟨81,by decide⟩) 0 (⟨179867,1132462080,by decide,by decide⟩ : ℚ) (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue81_valid endpointValue82_valid endpointPass81_10
theorem atomReplay81 : Numerics.SpanFeatureBounds (atomOwner ⟨81,by decide⟩) (atomSpan ⟨81,by decide⟩) (atomLeft ⟨81,by decide⟩) (atomRight ⟨81,by decide⟩) := by
  have hs : atomSpan ⟨81,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨81,by decide⟩ = (⟨179867,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨81,by decide⟩ = (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n81_0_0j0
  · exact n81_0_0j1
  · exact n81_0_0j2
  · exact n81_0_0j3
  · exact n81_0_0j4
  · exact n81_0_0j5
  · exact n81_0_0j6
  · exact n81_0_0j7
  · exact n81_0_0j8
  · exact n81_0_0j9
  · exact n81_0_0j10
private theorem n82_0_0j0 : SpanFeatureComponent (atomOwner ⟨82,by decide⟩) 0 (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) (⟨4361,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n82_0_0v (by simp) n82_0_0t0
private theorem n82_0_0j1 : SpanFeatureComponent (atomOwner ⟨82,by decide⟩) 0 (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) (⟨4361,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n82_0_0v (by simp) n82_0_0t1
private theorem n82_0_0j2 : SpanFeatureComponent (atomOwner ⟨82,by decide⟩) 0 (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) (⟨4361,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n82_0_0v (by simp) n82_0_0t2
private theorem n82_0_0j3 : SpanFeatureComponent (atomOwner ⟨82,by decide⟩) 0 (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) (⟨4361,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n82_0_0v (by simp) n82_0_0t3
private theorem n82_0_0j5 : SpanFeatureComponent (atomOwner ⟨82,by decide⟩) 0 (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) (⟨4361,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n82_0_0v (by simp) n82_0_0t5
private theorem n82_0_0j6 : SpanFeatureComponent (atomOwner ⟨82,by decide⟩) 0 (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) (⟨4361,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n82_0_0v (fun _ => activeSpan0) n82_0_0t6
private theorem n82_0_0j7 : SpanFeatureComponent (atomOwner ⟨82,by decide⟩) 0 (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) (⟨4361,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n82_0_0v (by simp) n82_0_0t7
private theorem n82_0_0j8 : SpanFeatureComponent (atomOwner ⟨82,by decide⟩) 0 (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) (⟨4361,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n82_0_0v (by simp) n82_0_0t8
private theorem n82_0_0j9 : SpanFeatureComponent (atomOwner ⟨82,by decide⟩) 0 (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) (⟨4361,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n82_0_0v (by simp) n82_0_0t9
private theorem n82_0_0j4 : SpanFeatureComponent (atomOwner ⟨82,by decide⟩) 0 (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) (⟨4361,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue82_valid endpointValue83_valid endpointPass82_4
private theorem n82_0_0j10 : SpanFeatureComponent (atomOwner ⟨82,by decide⟩) 0 (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) (⟨4361,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue82_valid endpointValue83_valid endpointPass82_10
theorem atomReplay82 : Numerics.SpanFeatureBounds (atomOwner ⟨82,by decide⟩) (atomSpan ⟨82,by decide⟩) (atomLeft ⟨82,by decide⟩) (atomRight ⟨82,by decide⟩) := by
  have hs : atomSpan ⟨82,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨82,by decide⟩ = (⟨7364341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨82,by decide⟩ = (⟨4361,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n82_0_0j0
  · exact n82_0_0j1
  · exact n82_0_0j2
  · exact n82_0_0j3
  · exact n82_0_0j4
  · exact n82_0_0j5
  · exact n82_0_0j6
  · exact n82_0_0j7
  · exact n82_0_0j8
  · exact n82_0_0j9
  · exact n82_0_0j10
private theorem n83_0_0j0 : SpanFeatureComponent (atomOwner ⟨83,by decide⟩) 0 (⟨4361,26214400,by decide,by decide⟩ : ℚ) (⟨308363,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n83_0_0v (by simp) n83_0_0t0
private theorem n83_0_0j1 : SpanFeatureComponent (atomOwner ⟨83,by decide⟩) 0 (⟨4361,26214400,by decide,by decide⟩ : ℚ) (⟨308363,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n83_0_0v (by simp) n83_0_0t1
private theorem n83_0_0j2 : SpanFeatureComponent (atomOwner ⟨83,by decide⟩) 0 (⟨4361,26214400,by decide,by decide⟩ : ℚ) (⟨308363,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n83_0_0v (by simp) n83_0_0t2
private theorem n83_0_0j3 : SpanFeatureComponent (atomOwner ⟨83,by decide⟩) 0 (⟨4361,26214400,by decide,by decide⟩ : ℚ) (⟨308363,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n83_0_0v (by simp) n83_0_0t3
private theorem n83_0_0j5 : SpanFeatureComponent (atomOwner ⟨83,by decide⟩) 0 (⟨4361,26214400,by decide,by decide⟩ : ℚ) (⟨308363,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n83_0_0v (by simp) n83_0_0t5
private theorem n83_0_0j6 : SpanFeatureComponent (atomOwner ⟨83,by decide⟩) 0 (⟨4361,26214400,by decide,by decide⟩ : ℚ) (⟨308363,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n83_0_0v (fun _ => activeSpan0) n83_0_0t6
private theorem n83_0_0j7 : SpanFeatureComponent (atomOwner ⟨83,by decide⟩) 0 (⟨4361,26214400,by decide,by decide⟩ : ℚ) (⟨308363,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n83_0_0v (by simp) n83_0_0t7
private theorem n83_0_0j8 : SpanFeatureComponent (atomOwner ⟨83,by decide⟩) 0 (⟨4361,26214400,by decide,by decide⟩ : ℚ) (⟨308363,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n83_0_0v (by simp) n83_0_0t8
private theorem n83_0_0j9 : SpanFeatureComponent (atomOwner ⟨83,by decide⟩) 0 (⟨4361,26214400,by decide,by decide⟩ : ℚ) (⟨308363,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n83_0_0v (by simp) n83_0_0t9
private theorem n83_0_0j4 : SpanFeatureComponent (atomOwner ⟨83,by decide⟩) 0 (⟨4361,26214400,by decide,by decide⟩ : ℚ) (⟨308363,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue83_valid endpointValue84_valid endpointPass83_4
private theorem n83_0_0j10 : SpanFeatureComponent (atomOwner ⟨83,by decide⟩) 0 (⟨4361,26214400,by decide,by decide⟩ : ℚ) (⟨308363,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue83_valid endpointValue84_valid endpointPass83_10
theorem atomReplay83 : Numerics.SpanFeatureBounds (atomOwner ⟨83,by decide⟩) (atomSpan ⟨83,by decide⟩) (atomLeft ⟨83,by decide⟩) (atomRight ⟨83,by decide⟩) := by
  have hs : atomSpan ⟨83,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨83,by decide⟩ = (⟨4361,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨83,by decide⟩ = (⟨308363,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n83_0_0j0
  · exact n83_0_0j1
  · exact n83_0_0j2
  · exact n83_0_0j3
  · exact n83_0_0j4
  · exact n83_0_0j5
  · exact n83_0_0j6
  · exact n83_0_0j7
  · exact n83_0_0j8
  · exact n83_0_0j9
  · exact n83_0_0j10
private theorem n84_0_0j0 : SpanFeatureComponent (atomOwner ⟨84,by decide⟩) 0 (⟨308363,1811939328,by decide,by decide⟩ : ℚ) (⟨985517,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n84_0_0v (by simp) n84_0_0t0
private theorem n84_0_0j1 : SpanFeatureComponent (atomOwner ⟨84,by decide⟩) 0 (⟨308363,1811939328,by decide,by decide⟩ : ℚ) (⟨985517,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n84_0_0v (by simp) n84_0_0t1
private theorem n84_0_0j2 : SpanFeatureComponent (atomOwner ⟨84,by decide⟩) 0 (⟨308363,1811939328,by decide,by decide⟩ : ℚ) (⟨985517,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n84_0_0v (by simp) n84_0_0t2
private theorem n84_0_0j3 : SpanFeatureComponent (atomOwner ⟨84,by decide⟩) 0 (⟨308363,1811939328,by decide,by decide⟩ : ℚ) (⟨985517,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n84_0_0v (by simp) n84_0_0t3
private theorem n84_0_0j5 : SpanFeatureComponent (atomOwner ⟨84,by decide⟩) 0 (⟨308363,1811939328,by decide,by decide⟩ : ℚ) (⟨985517,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n84_0_0v (by simp) n84_0_0t5
private theorem n84_0_0j6 : SpanFeatureComponent (atomOwner ⟨84,by decide⟩) 0 (⟨308363,1811939328,by decide,by decide⟩ : ℚ) (⟨985517,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n84_0_0v (fun _ => activeSpan0) n84_0_0t6
private theorem n84_0_0j7 : SpanFeatureComponent (atomOwner ⟨84,by decide⟩) 0 (⟨308363,1811939328,by decide,by decide⟩ : ℚ) (⟨985517,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n84_0_0v (by simp) n84_0_0t7
private theorem n84_0_0j8 : SpanFeatureComponent (atomOwner ⟨84,by decide⟩) 0 (⟨308363,1811939328,by decide,by decide⟩ : ℚ) (⟨985517,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n84_0_0v (by simp) n84_0_0t8
private theorem n84_0_0j9 : SpanFeatureComponent (atomOwner ⟨84,by decide⟩) 0 (⟨308363,1811939328,by decide,by decide⟩ : ℚ) (⟨985517,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n84_0_0v (by simp) n84_0_0t9
private theorem n84_0_0j4 : SpanFeatureComponent (atomOwner ⟨84,by decide⟩) 0 (⟨308363,1811939328,by decide,by decide⟩ : ℚ) (⟨985517,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue84_valid endpointValue85_valid endpointPass84_4
private theorem n84_0_0j10 : SpanFeatureComponent (atomOwner ⟨84,by decide⟩) 0 (⟨308363,1811939328,by decide,by decide⟩ : ℚ) (⟨985517,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue84_valid endpointValue85_valid endpointPass84_10
theorem atomReplay84 : Numerics.SpanFeatureBounds (atomOwner ⟨84,by decide⟩) (atomSpan ⟨84,by decide⟩) (atomLeft ⟨84,by decide⟩) (atomRight ⟨84,by decide⟩) := by
  have hs : atomSpan ⟨84,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨84,by decide⟩ = (⟨308363,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨84,by decide⟩ = (⟨985517,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n84_0_0j0
  · exact n84_0_0j1
  · exact n84_0_0j2
  · exact n84_0_0j3
  · exact n84_0_0j4
  · exact n84_0_0j5
  · exact n84_0_0j6
  · exact n84_0_0j7
  · exact n84_0_0j8
  · exact n84_0_0j9
  · exact n84_0_0j10
private theorem n85_0_0j0 : SpanFeatureComponent (atomOwner ⟨85,by decide⟩) 0 (⟨985517,5662310400,by decide,by decide⟩ : ℚ) (⟨59711,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n85_0_0v (by simp) n85_0_0t0
private theorem n85_0_0j1 : SpanFeatureComponent (atomOwner ⟨85,by decide⟩) 0 (⟨985517,5662310400,by decide,by decide⟩ : ℚ) (⟨59711,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n85_0_0v (by simp) n85_0_0t1
private theorem n85_0_0j2 : SpanFeatureComponent (atomOwner ⟨85,by decide⟩) 0 (⟨985517,5662310400,by decide,by decide⟩ : ℚ) (⟨59711,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n85_0_0v (by simp) n85_0_0t2
private theorem n85_0_0j3 : SpanFeatureComponent (atomOwner ⟨85,by decide⟩) 0 (⟨985517,5662310400,by decide,by decide⟩ : ℚ) (⟨59711,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n85_0_0v (by simp) n85_0_0t3
private theorem n85_0_0j5 : SpanFeatureComponent (atomOwner ⟨85,by decide⟩) 0 (⟨985517,5662310400,by decide,by decide⟩ : ℚ) (⟨59711,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n85_0_0v (by simp) n85_0_0t5
private theorem n85_0_0j6 : SpanFeatureComponent (atomOwner ⟨85,by decide⟩) 0 (⟨985517,5662310400,by decide,by decide⟩ : ℚ) (⟨59711,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n85_0_0v (fun _ => activeSpan0) n85_0_0t6
private theorem n85_0_0j7 : SpanFeatureComponent (atomOwner ⟨85,by decide⟩) 0 (⟨985517,5662310400,by decide,by decide⟩ : ℚ) (⟨59711,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n85_0_0v (by simp) n85_0_0t7
private theorem n85_0_0j8 : SpanFeatureComponent (atomOwner ⟨85,by decide⟩) 0 (⟨985517,5662310400,by decide,by decide⟩ : ℚ) (⟨59711,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n85_0_0v (by simp) n85_0_0t8
private theorem n85_0_0j9 : SpanFeatureComponent (atomOwner ⟨85,by decide⟩) 0 (⟨985517,5662310400,by decide,by decide⟩ : ℚ) (⟨59711,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n85_0_0v (by simp) n85_0_0t9
private theorem n85_0_0j4 : SpanFeatureComponent (atomOwner ⟨85,by decide⟩) 0 (⟨985517,5662310400,by decide,by decide⟩ : ℚ) (⟨59711,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue85_valid endpointValue86_valid endpointPass85_4
private theorem n85_0_0j10 : SpanFeatureComponent (atomOwner ⟨85,by decide⟩) 0 (⟨985517,5662310400,by decide,by decide⟩ : ℚ) (⟨59711,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue85_valid endpointValue86_valid endpointPass85_10
theorem atomReplay85 : Numerics.SpanFeatureBounds (atomOwner ⟨85,by decide⟩) (atomSpan ⟨85,by decide⟩) (atomLeft ⟨85,by decide⟩) (atomRight ⟨85,by decide⟩) := by
  have hs : atomSpan ⟨85,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨85,by decide⟩ = (⟨985517,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨85,by decide⟩ = (⟨59711,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n85_0_0j0
  · exact n85_0_0j1
  · exact n85_0_0j2
  · exact n85_0_0j3
  · exact n85_0_0j4
  · exact n85_0_0j5
  · exact n85_0_0j6
  · exact n85_0_0j7
  · exact n85_0_0j8
  · exact n85_0_0j9
  · exact n85_0_0j10
private theorem n86_0_0j0 : SpanFeatureComponent (atomOwner ⟨86,by decide⟩) 0 (⟨59711,335544320,by decide,by decide⟩ : ℚ) (⟨16093,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n86_0_0v (by simp) n86_0_0t0
private theorem n86_0_0j1 : SpanFeatureComponent (atomOwner ⟨86,by decide⟩) 0 (⟨59711,335544320,by decide,by decide⟩ : ℚ) (⟨16093,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n86_0_0v (by simp) n86_0_0t1
private theorem n86_0_0j2 : SpanFeatureComponent (atomOwner ⟨86,by decide⟩) 0 (⟨59711,335544320,by decide,by decide⟩ : ℚ) (⟨16093,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n86_0_0v (by simp) n86_0_0t2
private theorem n86_0_0j3 : SpanFeatureComponent (atomOwner ⟨86,by decide⟩) 0 (⟨59711,335544320,by decide,by decide⟩ : ℚ) (⟨16093,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n86_0_0v (by simp) n86_0_0t3
private theorem n86_0_0j5 : SpanFeatureComponent (atomOwner ⟨86,by decide⟩) 0 (⟨59711,335544320,by decide,by decide⟩ : ℚ) (⟨16093,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n86_0_0v (by simp) n86_0_0t5
private theorem n86_0_0j6 : SpanFeatureComponent (atomOwner ⟨86,by decide⟩) 0 (⟨59711,335544320,by decide,by decide⟩ : ℚ) (⟨16093,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n86_0_0v (fun _ => activeSpan0) n86_0_0t6
private theorem n86_0_0j7 : SpanFeatureComponent (atomOwner ⟨86,by decide⟩) 0 (⟨59711,335544320,by decide,by decide⟩ : ℚ) (⟨16093,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n86_0_0v (by simp) n86_0_0t7
private theorem n86_0_0j8 : SpanFeatureComponent (atomOwner ⟨86,by decide⟩) 0 (⟨59711,335544320,by decide,by decide⟩ : ℚ) (⟨16093,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n86_0_0v (by simp) n86_0_0t8
private theorem n86_0_0j9 : SpanFeatureComponent (atomOwner ⟨86,by decide⟩) 0 (⟨59711,335544320,by decide,by decide⟩ : ℚ) (⟨16093,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n86_0_0v (by simp) n86_0_0t9
private theorem n86_0_0j4 : SpanFeatureComponent (atomOwner ⟨86,by decide⟩) 0 (⟨59711,335544320,by decide,by decide⟩ : ℚ) (⟨16093,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue86_valid endpointValue87_valid endpointPass86_4
private theorem n86_0_0j10 : SpanFeatureComponent (atomOwner ⟨86,by decide⟩) 0 (⟨59711,335544320,by decide,by decide⟩ : ℚ) (⟨16093,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue86_valid endpointValue87_valid endpointPass86_10
theorem atomReplay86 : Numerics.SpanFeatureBounds (atomOwner ⟨86,by decide⟩) (atomSpan ⟨86,by decide⟩) (atomLeft ⟨86,by decide⟩) (atomRight ⟨86,by decide⟩) := by
  have hs : atomSpan ⟨86,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨86,by decide⟩ = (⟨59711,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨86,by decide⟩ = (⟨16093,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n86_0_0j0
  · exact n86_0_0j1
  · exact n86_0_0j2
  · exact n86_0_0j3
  · exact n86_0_0j4
  · exact n86_0_0j5
  · exact n86_0_0j6
  · exact n86_0_0j7
  · exact n86_0_0j8
  · exact n86_0_0j9
  · exact n86_0_0j10
private theorem n87_0_0j0 : SpanFeatureComponent (atomOwner ⟨87,by decide⟩) 0 (⟨16093,88473600,by decide,by decide⟩ : ℚ) (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n87_0_0v (by simp) n87_0_0t0
private theorem n87_0_0j1 : SpanFeatureComponent (atomOwner ⟨87,by decide⟩) 0 (⟨16093,88473600,by decide,by decide⟩ : ℚ) (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n87_0_0v (by simp) n87_0_0t1
private theorem n87_0_0j2 : SpanFeatureComponent (atomOwner ⟨87,by decide⟩) 0 (⟨16093,88473600,by decide,by decide⟩ : ℚ) (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n87_0_0v (by simp) n87_0_0t2
private theorem n87_0_0j3 : SpanFeatureComponent (atomOwner ⟨87,by decide⟩) 0 (⟨16093,88473600,by decide,by decide⟩ : ℚ) (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n87_0_0v (by simp) n87_0_0t3
private theorem n87_0_0j5 : SpanFeatureComponent (atomOwner ⟨87,by decide⟩) 0 (⟨16093,88473600,by decide,by decide⟩ : ℚ) (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n87_0_0v (by simp) n87_0_0t5
private theorem n87_0_0j6 : SpanFeatureComponent (atomOwner ⟨87,by decide⟩) 0 (⟨16093,88473600,by decide,by decide⟩ : ℚ) (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n87_0_0v (fun _ => activeSpan0) n87_0_0t6
private theorem n87_0_0j7 : SpanFeatureComponent (atomOwner ⟨87,by decide⟩) 0 (⟨16093,88473600,by decide,by decide⟩ : ℚ) (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n87_0_0v (by simp) n87_0_0t7
private theorem n87_0_0j8 : SpanFeatureComponent (atomOwner ⟨87,by decide⟩) 0 (⟨16093,88473600,by decide,by decide⟩ : ℚ) (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n87_0_0v (by simp) n87_0_0t8
private theorem n87_0_0j9 : SpanFeatureComponent (atomOwner ⟨87,by decide⟩) 0 (⟨16093,88473600,by decide,by decide⟩ : ℚ) (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n87_0_0v (by simp) n87_0_0t9
private theorem n87_0_0j4 : SpanFeatureComponent (atomOwner ⟨87,by decide⟩) 0 (⟨16093,88473600,by decide,by decide⟩ : ℚ) (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue87_valid endpointValue88_valid endpointPass87_4
private theorem n87_0_0j10 : SpanFeatureComponent (atomOwner ⟨87,by decide⟩) 0 (⟨16093,88473600,by decide,by decide⟩ : ℚ) (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue87_valid endpointValue88_valid endpointPass87_10
theorem atomReplay87 : Numerics.SpanFeatureBounds (atomOwner ⟨87,by decide⟩) (atomSpan ⟨87,by decide⟩) (atomLeft ⟨87,by decide⟩) (atomRight ⟨87,by decide⟩) := by
  have hs : atomSpan ⟨87,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨87,by decide⟩ = (⟨16093,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨87,by decide⟩ = (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n87_0_0j0
  · exact n87_0_0j1
  · exact n87_0_0j2
  · exact n87_0_0j3
  · exact n87_0_0j4
  · exact n87_0_0j5
  · exact n87_0_0j6
  · exact n87_0_0j7
  · exact n87_0_0j8
  · exact n87_0_0j9
  · exact n87_0_0j10
private theorem n88_0_0j0 : SpanFeatureComponent (atomOwner ⟨88,by decide⟩) 0 (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) (⟨1593,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n88_0_0v (by simp) n88_0_0t0
private theorem n88_0_0j1 : SpanFeatureComponent (atomOwner ⟨88,by decide⟩) 0 (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) (⟨1593,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n88_0_0v (by simp) n88_0_0t1
private theorem n88_0_0j2 : SpanFeatureComponent (atomOwner ⟨88,by decide⟩) 0 (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) (⟨1593,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n88_0_0v (by simp) n88_0_0t2
private theorem n88_0_0j3 : SpanFeatureComponent (atomOwner ⟨88,by decide⟩) 0 (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) (⟨1593,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n88_0_0v (by simp) n88_0_0t3
private theorem n88_0_0j5 : SpanFeatureComponent (atomOwner ⟨88,by decide⟩) 0 (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) (⟨1593,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n88_0_0v (by simp) n88_0_0t5
private theorem n88_0_0j6 : SpanFeatureComponent (atomOwner ⟨88,by decide⟩) 0 (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) (⟨1593,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n88_0_0v (fun _ => activeSpan0) n88_0_0t6
private theorem n88_0_0j7 : SpanFeatureComponent (atomOwner ⟨88,by decide⟩) 0 (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) (⟨1593,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n88_0_0v (by simp) n88_0_0t7
private theorem n88_0_0j8 : SpanFeatureComponent (atomOwner ⟨88,by decide⟩) 0 (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) (⟨1593,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n88_0_0v (by simp) n88_0_0t8
private theorem n88_0_0j9 : SpanFeatureComponent (atomOwner ⟨88,by decide⟩) 0 (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) (⟨1593,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n88_0_0v (by simp) n88_0_0t9
private theorem n88_0_0j4 : SpanFeatureComponent (atomOwner ⟨88,by decide⟩) 0 (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) (⟨1593,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue88_valid endpointValue89_valid endpointPass88_4
private theorem n88_0_0j10 : SpanFeatureComponent (atomOwner ⟨88,by decide⟩) 0 (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) (⟨1593,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue88_valid endpointValue89_valid endpointPass88_10
theorem atomReplay88 : Numerics.SpanFeatureBounds (atomOwner ⟨88,by decide⟩) (atomSpan ⟨88,by decide⟩) (atomLeft ⟨88,by decide⟩) (atomRight ⟨88,by decide⟩) := by
  have hs : atomSpan ⟨88,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨88,by decide⟩ = (⟨8420023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨88,by decide⟩ = (⟨1593,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n88_0_0j0
  · exact n88_0_0j1
  · exact n88_0_0j2
  · exact n88_0_0j3
  · exact n88_0_0j4
  · exact n88_0_0j5
  · exact n88_0_0j6
  · exact n88_0_0j7
  · exact n88_0_0j8
  · exact n88_0_0j9
  · exact n88_0_0j10
private theorem n89_0_0j0 : SpanFeatureComponent (atomOwner ⟨89,by decide⟩) 0 (⟨1593,8388608,by decide,by decide⟩ : ℚ) (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n89_0_0v (by simp) n89_0_0t0
private theorem n89_0_0j1 : SpanFeatureComponent (atomOwner ⟨89,by decide⟩) 0 (⟨1593,8388608,by decide,by decide⟩ : ℚ) (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n89_0_0v (by simp) n89_0_0t1
private theorem n89_0_0j2 : SpanFeatureComponent (atomOwner ⟨89,by decide⟩) 0 (⟨1593,8388608,by decide,by decide⟩ : ℚ) (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n89_0_0v (by simp) n89_0_0t2
private theorem n89_0_0j3 : SpanFeatureComponent (atomOwner ⟨89,by decide⟩) 0 (⟨1593,8388608,by decide,by decide⟩ : ℚ) (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n89_0_0v (by simp) n89_0_0t3
private theorem n89_0_0j5 : SpanFeatureComponent (atomOwner ⟨89,by decide⟩) 0 (⟨1593,8388608,by decide,by decide⟩ : ℚ) (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n89_0_0v (by simp) n89_0_0t5
private theorem n89_0_0j6 : SpanFeatureComponent (atomOwner ⟨89,by decide⟩) 0 (⟨1593,8388608,by decide,by decide⟩ : ℚ) (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n89_0_0v (fun _ => activeSpan0) n89_0_0t6
private theorem n89_0_0j7 : SpanFeatureComponent (atomOwner ⟨89,by decide⟩) 0 (⟨1593,8388608,by decide,by decide⟩ : ℚ) (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n89_0_0v (by simp) n89_0_0t7
private theorem n89_0_0j8 : SpanFeatureComponent (atomOwner ⟨89,by decide⟩) 0 (⟨1593,8388608,by decide,by decide⟩ : ℚ) (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n89_0_0v (by simp) n89_0_0t8
private theorem n89_0_0j9 : SpanFeatureComponent (atomOwner ⟨89,by decide⟩) 0 (⟨1593,8388608,by decide,by decide⟩ : ℚ) (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n89_0_0v (by simp) n89_0_0t9
private theorem n89_0_0j4 : SpanFeatureComponent (atomOwner ⟨89,by decide⟩) 0 (⟨1593,8388608,by decide,by decide⟩ : ℚ) (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue89_valid endpointValue90_valid endpointPass89_4
private theorem n89_0_0j10 : SpanFeatureComponent (atomOwner ⟨89,by decide⟩) 0 (⟨1593,8388608,by decide,by decide⟩ : ℚ) (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue89_valid endpointValue90_valid endpointPass89_10
theorem atomReplay89 : Numerics.SpanFeatureBounds (atomOwner ⟨89,by decide⟩) (atomSpan ⟨89,by decide⟩) (atomLeft ⟨89,by decide⟩) (atomRight ⟨89,by decide⟩) := by
  have hs : atomSpan ⟨89,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨89,by decide⟩ = (⟨1593,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨89,by decide⟩ = (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n89_0_0j0
  · exact n89_0_0j1
  · exact n89_0_0j2
  · exact n89_0_0j3
  · exact n89_0_0j4
  · exact n89_0_0j5
  · exact n89_0_0j6
  · exact n89_0_0j7
  · exact n89_0_0j8
  · exact n89_0_0j9
  · exact n89_0_0j10
private theorem n90_0_0j0 : SpanFeatureComponent (atomOwner ⟨90,by decide⟩) 0 (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) (⟨28037,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n90_0_0v (by simp) n90_0_0t0
private theorem n90_0_0j1 : SpanFeatureComponent (atomOwner ⟨90,by decide⟩) 0 (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) (⟨28037,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n90_0_0v (by simp) n90_0_0t1
private theorem n90_0_0j2 : SpanFeatureComponent (atomOwner ⟨90,by decide⟩) 0 (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) (⟨28037,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n90_0_0v (by simp) n90_0_0t2
private theorem n90_0_0j3 : SpanFeatureComponent (atomOwner ⟨90,by decide⟩) 0 (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) (⟨28037,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n90_0_0v (by simp) n90_0_0t3
private theorem n90_0_0j5 : SpanFeatureComponent (atomOwner ⟨90,by decide⟩) 0 (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) (⟨28037,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n90_0_0v (by simp) n90_0_0t5
private theorem n90_0_0j6 : SpanFeatureComponent (atomOwner ⟨90,by decide⟩) 0 (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) (⟨28037,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n90_0_0v (fun _ => activeSpan0) n90_0_0t6
private theorem n90_0_0j7 : SpanFeatureComponent (atomOwner ⟨90,by decide⟩) 0 (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) (⟨28037,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n90_0_0v (by simp) n90_0_0t7
private theorem n90_0_0j8 : SpanFeatureComponent (atomOwner ⟨90,by decide⟩) 0 (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) (⟨28037,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n90_0_0v (by simp) n90_0_0t8
private theorem n90_0_0j9 : SpanFeatureComponent (atomOwner ⟨90,by decide⟩) 0 (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) (⟨28037,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n90_0_0v (by simp) n90_0_0t9
private theorem n90_0_0j4 : SpanFeatureComponent (atomOwner ⟨90,by decide⟩) 0 (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) (⟨28037,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue90_valid endpointValue91_valid endpointPass90_4
private theorem n90_0_0j10 : SpanFeatureComponent (atomOwner ⟨90,by decide⟩) 0 (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) (⟨28037,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue90_valid endpointValue91_valid endpointPass90_10
theorem atomReplay90 : Numerics.SpanFeatureBounds (atomOwner ⟨90,by decide⟩) (atomSpan ⟨90,by decide⟩) (atomLeft ⟨90,by decide⟩) (atomRight ⟨90,by decide⟩) := by
  have hs : atomSpan ⟨90,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨90,by decide⟩ = (⟨8786141,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨90,by decide⟩ = (⟨28037,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n90_0_0j0
  · exact n90_0_0j1
  · exact n90_0_0j2
  · exact n90_0_0j3
  · exact n90_0_0j4
  · exact n90_0_0j5
  · exact n90_0_0j6
  · exact n90_0_0j7
  · exact n90_0_0j8
  · exact n90_0_0j9
  · exact n90_0_0j10
private theorem n91_0_0j0 : SpanFeatureComponent (atomOwner ⟨91,by decide⟩) 0 (⟨28037,141557760,by decide,by decide⟩ : ℚ) (⟨339233,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n91_0_0v (by simp) n91_0_0t0
private theorem n91_0_0j1 : SpanFeatureComponent (atomOwner ⟨91,by decide⟩) 0 (⟨28037,141557760,by decide,by decide⟩ : ℚ) (⟨339233,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n91_0_0v (by simp) n91_0_0t1
private theorem n91_0_0j2 : SpanFeatureComponent (atomOwner ⟨91,by decide⟩) 0 (⟨28037,141557760,by decide,by decide⟩ : ℚ) (⟨339233,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n91_0_0v (by simp) n91_0_0t2
private theorem n91_0_0j3 : SpanFeatureComponent (atomOwner ⟨91,by decide⟩) 0 (⟨28037,141557760,by decide,by decide⟩ : ℚ) (⟨339233,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n91_0_0v (by simp) n91_0_0t3
private theorem n91_0_0j5 : SpanFeatureComponent (atomOwner ⟨91,by decide⟩) 0 (⟨28037,141557760,by decide,by decide⟩ : ℚ) (⟨339233,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n91_0_0v (by simp) n91_0_0t5
private theorem n91_0_0j6 : SpanFeatureComponent (atomOwner ⟨91,by decide⟩) 0 (⟨28037,141557760,by decide,by decide⟩ : ℚ) (⟨339233,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n91_0_0v (fun _ => activeSpan0) n91_0_0t6
private theorem n91_0_0j7 : SpanFeatureComponent (atomOwner ⟨91,by decide⟩) 0 (⟨28037,141557760,by decide,by decide⟩ : ℚ) (⟨339233,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n91_0_0v (by simp) n91_0_0t7
private theorem n91_0_0j8 : SpanFeatureComponent (atomOwner ⟨91,by decide⟩) 0 (⟨28037,141557760,by decide,by decide⟩ : ℚ) (⟨339233,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n91_0_0v (by simp) n91_0_0t8
private theorem n91_0_0j9 : SpanFeatureComponent (atomOwner ⟨91,by decide⟩) 0 (⟨28037,141557760,by decide,by decide⟩ : ℚ) (⟨339233,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n91_0_0v (by simp) n91_0_0t9
private theorem n91_0_0j4 : SpanFeatureComponent (atomOwner ⟨91,by decide⟩) 0 (⟨28037,141557760,by decide,by decide⟩ : ℚ) (⟨339233,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue91_valid endpointValue92_valid endpointPass91_4
private theorem n91_0_0j10 : SpanFeatureComponent (atomOwner ⟨91,by decide⟩) 0 (⟨28037,141557760,by decide,by decide⟩ : ℚ) (⟨339233,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue91_valid endpointValue92_valid endpointPass91_10
theorem atomReplay91 : Numerics.SpanFeatureBounds (atomOwner ⟨91,by decide⟩) (atomSpan ⟨91,by decide⟩) (atomLeft ⟨91,by decide⟩) (atomRight ⟨91,by decide⟩) := by
  have hs : atomSpan ⟨91,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨91,by decide⟩ = (⟨28037,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨91,by decide⟩ = (⟨339233,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n91_0_0j0
  · exact n91_0_0j1
  · exact n91_0_0j2
  · exact n91_0_0j3
  · exact n91_0_0j4
  · exact n91_0_0j5
  · exact n91_0_0j6
  · exact n91_0_0j7
  · exact n91_0_0j8
  · exact n91_0_0j9
  · exact n91_0_0j10
private theorem n92_0_0j0 : SpanFeatureComponent (atomOwner ⟨92,by decide⟩) 0 (⟨339233,1677721600,by decide,by decide⟩ : ℚ) (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n92_0_0v (by simp) n92_0_0t0
private theorem n92_0_0j1 : SpanFeatureComponent (atomOwner ⟨92,by decide⟩) 0 (⟨339233,1677721600,by decide,by decide⟩ : ℚ) (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n92_0_0v (by simp) n92_0_0t1
private theorem n92_0_0j2 : SpanFeatureComponent (atomOwner ⟨92,by decide⟩) 0 (⟨339233,1677721600,by decide,by decide⟩ : ℚ) (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n92_0_0v (by simp) n92_0_0t2
private theorem n92_0_0j3 : SpanFeatureComponent (atomOwner ⟨92,by decide⟩) 0 (⟨339233,1677721600,by decide,by decide⟩ : ℚ) (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n92_0_0v (by simp) n92_0_0t3
private theorem n92_0_0j5 : SpanFeatureComponent (atomOwner ⟨92,by decide⟩) 0 (⟨339233,1677721600,by decide,by decide⟩ : ℚ) (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n92_0_0v (by simp) n92_0_0t5
private theorem n92_0_0j6 : SpanFeatureComponent (atomOwner ⟨92,by decide⟩) 0 (⟨339233,1677721600,by decide,by decide⟩ : ℚ) (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n92_0_0v (fun _ => activeSpan0) n92_0_0t6
private theorem n92_0_0j7 : SpanFeatureComponent (atomOwner ⟨92,by decide⟩) 0 (⟨339233,1677721600,by decide,by decide⟩ : ℚ) (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n92_0_0v (by simp) n92_0_0t7
private theorem n92_0_0j8 : SpanFeatureComponent (atomOwner ⟨92,by decide⟩) 0 (⟨339233,1677721600,by decide,by decide⟩ : ℚ) (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n92_0_0v (by simp) n92_0_0t8
private theorem n92_0_0j9 : SpanFeatureComponent (atomOwner ⟨92,by decide⟩) 0 (⟨339233,1677721600,by decide,by decide⟩ : ℚ) (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n92_0_0v (by simp) n92_0_0t9
private theorem n92_0_0j4 : SpanFeatureComponent (atomOwner ⟨92,by decide⟩) 0 (⟨339233,1677721600,by decide,by decide⟩ : ℚ) (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue92_valid endpointValue93_valid endpointPass92_4
private theorem n92_0_0j10 : SpanFeatureComponent (atomOwner ⟨92,by decide⟩) 0 (⟨339233,1677721600,by decide,by decide⟩ : ℚ) (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue92_valid endpointValue93_valid endpointPass92_10
theorem atomReplay92 : Numerics.SpanFeatureBounds (atomOwner ⟨92,by decide⟩) (atomSpan ⟨92,by decide⟩) (atomLeft ⟨92,by decide⟩) (atomRight ⟨92,by decide⟩) := by
  have hs : atomSpan ⟨92,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨92,by decide⟩ = (⟨339233,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨92,by decide⟩ = (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n92_0_0j0
  · exact n92_0_0j1
  · exact n92_0_0j2
  · exact n92_0_0j3
  · exact n92_0_0j4
  · exact n92_0_0j5
  · exact n92_0_0j6
  · exact n92_0_0j7
  · exact n92_0_0j8
  · exact n92_0_0j9
  · exact n92_0_0j10
private theorem n93_0_0j0 : SpanFeatureComponent (atomOwner ⟨93,by decide⟩) 0 (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) (⟨381577,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n93_0_0v (by simp) n93_0_0t0
private theorem n93_0_0j1 : SpanFeatureComponent (atomOwner ⟨93,by decide⟩) 0 (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) (⟨381577,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n93_0_0v (by simp) n93_0_0t1
private theorem n93_0_0j2 : SpanFeatureComponent (atomOwner ⟨93,by decide⟩) 0 (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) (⟨381577,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n93_0_0v (by simp) n93_0_0t2
private theorem n93_0_0j3 : SpanFeatureComponent (atomOwner ⟨93,by decide⟩) 0 (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) (⟨381577,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n93_0_0v (by simp) n93_0_0t3
private theorem n93_0_0j5 : SpanFeatureComponent (atomOwner ⟨93,by decide⟩) 0 (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) (⟨381577,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n93_0_0v (by simp) n93_0_0t5
private theorem n93_0_0j6 : SpanFeatureComponent (atomOwner ⟨93,by decide⟩) 0 (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) (⟨381577,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n93_0_0v (fun _ => activeSpan0) n93_0_0t6
private theorem n93_0_0j7 : SpanFeatureComponent (atomOwner ⟨93,by decide⟩) 0 (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) (⟨381577,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n93_0_0v (by simp) n93_0_0t7
private theorem n93_0_0j8 : SpanFeatureComponent (atomOwner ⟨93,by decide⟩) 0 (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) (⟨381577,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n93_0_0v (by simp) n93_0_0t8
private theorem n93_0_0j9 : SpanFeatureComponent (atomOwner ⟨93,by decide⟩) 0 (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) (⟨381577,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n93_0_0v (by simp) n93_0_0t9
private theorem n93_0_0j4 : SpanFeatureComponent (atomOwner ⟨93,by decide⟩) 0 (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) (⟨381577,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue93_valid endpointValue94_valid endpointPass93_4
private theorem n93_0_0j10 : SpanFeatureComponent (atomOwner ⟨93,by decide⟩) 0 (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) (⟨381577,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue93_valid endpointValue94_valid endpointPass93_10
theorem atomReplay93 : Numerics.SpanFeatureBounds (atomOwner ⟨93,by decide⟩) (atomSpan ⟨93,by decide⟩) (atomLeft ⟨93,by decide⟩) (atomRight ⟨93,by decide⟩) := by
  have hs : atomSpan ⟨93,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨93,by decide⟩ = (⟨1168561,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨93,by decide⟩ = (⟨381577,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n93_0_0j0
  · exact n93_0_0j1
  · exact n93_0_0j2
  · exact n93_0_0j3
  · exact n93_0_0j4
  · exact n93_0_0j5
  · exact n93_0_0j6
  · exact n93_0_0j7
  · exact n93_0_0j8
  · exact n93_0_0j9
  · exact n93_0_0j10
private theorem n94_0_0j0 : SpanFeatureComponent (atomOwner ⟨94,by decide⟩) 0 (⟨381577,1811939328,by decide,by decide⟩ : ℚ) (⟨11,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n94_0_0v (by simp) n94_0_0t0
private theorem n94_0_0j1 : SpanFeatureComponent (atomOwner ⟨94,by decide⟩) 0 (⟨381577,1811939328,by decide,by decide⟩ : ℚ) (⟨11,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n94_0_0v (by simp) n94_0_0t1
private theorem n94_0_0j2 : SpanFeatureComponent (atomOwner ⟨94,by decide⟩) 0 (⟨381577,1811939328,by decide,by decide⟩ : ℚ) (⟨11,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n94_0_0v (by simp) n94_0_0t2
private theorem n94_0_0j3 : SpanFeatureComponent (atomOwner ⟨94,by decide⟩) 0 (⟨381577,1811939328,by decide,by decide⟩ : ℚ) (⟨11,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n94_0_0v (by simp) n94_0_0t3
private theorem n94_0_0j5 : SpanFeatureComponent (atomOwner ⟨94,by decide⟩) 0 (⟨381577,1811939328,by decide,by decide⟩ : ℚ) (⟨11,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n94_0_0v (by simp) n94_0_0t5
private theorem n94_0_0j6 : SpanFeatureComponent (atomOwner ⟨94,by decide⟩) 0 (⟨381577,1811939328,by decide,by decide⟩ : ℚ) (⟨11,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n94_0_0v (fun _ => activeSpan0) n94_0_0t6
private theorem n94_0_0j7 : SpanFeatureComponent (atomOwner ⟨94,by decide⟩) 0 (⟨381577,1811939328,by decide,by decide⟩ : ℚ) (⟨11,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n94_0_0v (by simp) n94_0_0t7
private theorem n94_0_0j8 : SpanFeatureComponent (atomOwner ⟨94,by decide⟩) 0 (⟨381577,1811939328,by decide,by decide⟩ : ℚ) (⟨11,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n94_0_0v (by simp) n94_0_0t8
private theorem n94_0_0j9 : SpanFeatureComponent (atomOwner ⟨94,by decide⟩) 0 (⟨381577,1811939328,by decide,by decide⟩ : ℚ) (⟨11,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n94_0_0v (by simp) n94_0_0t9
private theorem n94_0_0j4 : SpanFeatureComponent (atomOwner ⟨94,by decide⟩) 0 (⟨381577,1811939328,by decide,by decide⟩ : ℚ) (⟨11,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue94_valid endpointValue95_valid endpointPass94_4
private theorem n94_0_0j10 : SpanFeatureComponent (atomOwner ⟨94,by decide⟩) 0 (⟨381577,1811939328,by decide,by decide⟩ : ℚ) (⟨11,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue94_valid endpointValue95_valid endpointPass94_10
theorem atomReplay94 : Numerics.SpanFeatureBounds (atomOwner ⟨94,by decide⟩) (atomSpan ⟨94,by decide⟩) (atomLeft ⟨94,by decide⟩) (atomRight ⟨94,by decide⟩) := by
  have hs : atomSpan ⟨94,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨94,by decide⟩ = (⟨381577,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨94,by decide⟩ = (⟨11,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n94_0_0j0
  · exact n94_0_0j1
  · exact n94_0_0j2
  · exact n94_0_0j3
  · exact n94_0_0j4
  · exact n94_0_0j5
  · exact n94_0_0j6
  · exact n94_0_0j7
  · exact n94_0_0j8
  · exact n94_0_0j9
  · exact n94_0_0j10
private theorem n95_0_0j0 : SpanFeatureComponent (atomOwner ⟨95,by decide⟩) 0 (⟨11,51200,by decide,by decide⟩ : ℚ) (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n95_0_0v (by simp) n95_0_0t0
private theorem n95_0_0j1 : SpanFeatureComponent (atomOwner ⟨95,by decide⟩) 0 (⟨11,51200,by decide,by decide⟩ : ℚ) (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n95_0_0v (by simp) n95_0_0t1
private theorem n95_0_0j2 : SpanFeatureComponent (atomOwner ⟨95,by decide⟩) 0 (⟨11,51200,by decide,by decide⟩ : ℚ) (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n95_0_0v (by simp) n95_0_0t2
private theorem n95_0_0j3 : SpanFeatureComponent (atomOwner ⟨95,by decide⟩) 0 (⟨11,51200,by decide,by decide⟩ : ℚ) (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n95_0_0v (by simp) n95_0_0t3
private theorem n95_0_0j5 : SpanFeatureComponent (atomOwner ⟨95,by decide⟩) 0 (⟨11,51200,by decide,by decide⟩ : ℚ) (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n95_0_0v (by simp) n95_0_0t5
private theorem n95_0_0j6 : SpanFeatureComponent (atomOwner ⟨95,by decide⟩) 0 (⟨11,51200,by decide,by decide⟩ : ℚ) (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n95_0_0v (fun _ => activeSpan0) n95_0_0t6
private theorem n95_0_0j7 : SpanFeatureComponent (atomOwner ⟨95,by decide⟩) 0 (⟨11,51200,by decide,by decide⟩ : ℚ) (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n95_0_0v (by simp) n95_0_0t7
private theorem n95_0_0j8 : SpanFeatureComponent (atomOwner ⟨95,by decide⟩) 0 (⟨11,51200,by decide,by decide⟩ : ℚ) (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n95_0_0v (by simp) n95_0_0t8
private theorem n95_0_0j9 : SpanFeatureComponent (atomOwner ⟨95,by decide⟩) 0 (⟨11,51200,by decide,by decide⟩ : ℚ) (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n95_0_0v (by simp) n95_0_0t9
private theorem n95_0_0j4 : SpanFeatureComponent (atomOwner ⟨95,by decide⟩) 0 (⟨11,51200,by decide,by decide⟩ : ℚ) (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion3.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue95_valid endpointValue96_valid endpointPass95_4
private theorem n95_0_0j10 : SpanFeatureComponent (atomOwner ⟨95,by decide⟩) 0 (⟨11,51200,by decide,by decide⟩ : ℚ) (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion224.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue95_valid endpointValue96_valid endpointPass95_10
theorem atomReplay95 : Numerics.SpanFeatureBounds (atomOwner ⟨95,by decide⟩) (atomSpan ⟨95,by decide⟩) (atomLeft ⟨95,by decide⟩) (atomRight ⟨95,by decide⟩) := by
  have hs : atomSpan ⟨95,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨95,by decide⟩ = (⟨11,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨95,by decide⟩ = (⟨1985299,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n95_0_0j0
  · exact n95_0_0j1
  · exact n95_0_0j2
  · exact n95_0_0j3
  · exact n95_0_0j4
  · exact n95_0_0j5
  · exact n95_0_0j6
  · exact n95_0_0j7
  · exact n95_0_0j8
  · exact n95_0_0j9
  · exact n95_0_0j10

theorem replayPart2 : CoversIndices AtomReplayed 64 96 := by
  refine coversIndices_of_fin (P := AtomReplayed) 64 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay64
  · intro h
    exact atomReplay65
  · intro h
    exact atomReplay66
  · intro h
    exact atomReplay67
  · intro h
    exact atomReplay68
  · intro h
    exact atomReplay69
  · intro h
    exact atomReplay70
  · intro h
    exact atomReplay71
  · intro h
    exact atomReplay72
  · intro h
    exact atomReplay73
  · intro h
    exact atomReplay74
  · intro h
    exact atomReplay75
  · intro h
    exact atomReplay76
  · intro h
    exact atomReplay77
  · intro h
    exact atomReplay78
  · intro h
    exact atomReplay79
  · intro h
    exact atomReplay80
  · intro h
    exact atomReplay81
  · intro h
    exact atomReplay82
  · intro h
    exact atomReplay83
  · intro h
    exact atomReplay84
  · intro h
    exact atomReplay85
  · intro h
    exact atomReplay86
  · intro h
    exact atomReplay87
  · intro h
    exact atomReplay88
  · intro h
    exact atomReplay89
  · intro h
    exact atomReplay90
  · intro h
    exact atomReplay91
  · intro h
    exact atomReplay92
  · intro h
    exact atomReplay93
  · intro h
    exact atomReplay94
  · intro h
    exact atomReplay95
end Frankl.CertificateFeature
