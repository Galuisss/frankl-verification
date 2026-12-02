import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part201
import Frankl.CertificateFeatureReplay.Part199
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6432_0_0j0 : SpanFeatureComponent (atomOwner ⟨6432,by decide⟩) 130 (⟨461694077,707788800,by decide,by decide⟩ : ℚ) (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6432_0_0v (by simp) n6432_0_0t0
private theorem n6432_0_0j1 : SpanFeatureComponent (atomOwner ⟨6432,by decide⟩) 130 (⟨461694077,707788800,by decide,by decide⟩ : ℚ) (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6432_0_0v (by simp) n6432_0_0t1
private theorem n6432_0_0j2 : SpanFeatureComponent (atomOwner ⟨6432,by decide⟩) 130 (⟨461694077,707788800,by decide,by decide⟩ : ℚ) (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6432_0_0v (by simp) n6432_0_0t2
private theorem n6432_0_0j3 : SpanFeatureComponent (atomOwner ⟨6432,by decide⟩) 130 (⟨461694077,707788800,by decide,by decide⟩ : ℚ) (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6432_0_0v (by simp) n6432_0_0t3
private theorem n6432_0_0j5 : SpanFeatureComponent (atomOwner ⟨6432,by decide⟩) 130 (⟨461694077,707788800,by decide,by decide⟩ : ℚ) (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6432_0_0v (by simp) n6432_0_0t5
private theorem n6432_0_0j6 : SpanFeatureComponent (atomOwner ⟨6432,by decide⟩) 130 (⟨461694077,707788800,by decide,by decide⟩ : ℚ) (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6432_0_0v (fun _ => activeSpan130) n6432_0_0t6
private theorem n6432_0_0j7 : SpanFeatureComponent (atomOwner ⟨6432,by decide⟩) 130 (⟨461694077,707788800,by decide,by decide⟩ : ℚ) (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6432_0_0v (by simp) n6432_0_0t7
private theorem n6432_0_0j8 : SpanFeatureComponent (atomOwner ⟨6432,by decide⟩) 130 (⟨461694077,707788800,by decide,by decide⟩ : ℚ) (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6432_0_0v (by simp) n6432_0_0t8
private theorem n6432_0_0j9 : SpanFeatureComponent (atomOwner ⟨6432,by decide⟩) 130 (⟨461694077,707788800,by decide,by decide⟩ : ℚ) (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6432_0_0v (by simp) n6432_0_0t9
private theorem n6432_0_0j4 : SpanFeatureComponent (atomOwner ⟨6432,by decide⟩) 130 (⟨461694077,707788800,by decide,by decide⟩ : ℚ) (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6432_valid endpointValue6433_valid endpointPass6432_4
private theorem n6432_0_0j10 : SpanFeatureComponent (atomOwner ⟨6432,by decide⟩) 130 (⟨461694077,707788800,by decide,by decide⟩ : ℚ) (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6432_valid endpointValue6433_valid endpointPass6432_10
theorem atomReplay6432 : Numerics.SpanFeatureBounds (atomOwner ⟨6432,by decide⟩) (atomSpan ⟨6432,by decide⟩) (atomLeft ⟨6432,by decide⟩) (atomRight ⟨6432,by decide⟩) := by
  have hs : atomSpan ⟨6432,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6432,by decide⟩ = (⟨461694077,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6432,by decide⟩ = (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6432_0_0j0
  · exact n6432_0_0j1
  · exact n6432_0_0j2
  · exact n6432_0_0j3
  · exact n6432_0_0j4
  · exact n6432_0_0j5
  · exact n6432_0_0j6
  · exact n6432_0_0j7
  · exact n6432_0_0j8
  · exact n6432_0_0j9
  · exact n6432_0_0j10
private theorem n6433_0_0j0 : SpanFeatureComponent (atomOwner ⟨6433,by decide⟩) 130 (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) (⟨136802331,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6433_0_0v (by simp) n6433_0_0t0
private theorem n6433_0_0j1 : SpanFeatureComponent (atomOwner ⟨6433,by decide⟩) 130 (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) (⟨136802331,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6433_0_0v (by simp) n6433_0_0t1
private theorem n6433_0_0j2 : SpanFeatureComponent (atomOwner ⟨6433,by decide⟩) 130 (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) (⟨136802331,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6433_0_0v (by simp) n6433_0_0t2
private theorem n6433_0_0j3 : SpanFeatureComponent (atomOwner ⟨6433,by decide⟩) 130 (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) (⟨136802331,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6433_0_0v (by simp) n6433_0_0t3
private theorem n6433_0_0j5 : SpanFeatureComponent (atomOwner ⟨6433,by decide⟩) 130 (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) (⟨136802331,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6433_0_0v (by simp) n6433_0_0t5
private theorem n6433_0_0j6 : SpanFeatureComponent (atomOwner ⟨6433,by decide⟩) 130 (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) (⟨136802331,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6433_0_0v (fun _ => activeSpan130) n6433_0_0t6
private theorem n6433_0_0j7 : SpanFeatureComponent (atomOwner ⟨6433,by decide⟩) 130 (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) (⟨136802331,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6433_0_0v (by simp) n6433_0_0t7
private theorem n6433_0_0j8 : SpanFeatureComponent (atomOwner ⟨6433,by decide⟩) 130 (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) (⟨136802331,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6433_0_0v (by simp) n6433_0_0t8
private theorem n6433_0_0j9 : SpanFeatureComponent (atomOwner ⟨6433,by decide⟩) 130 (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) (⟨136802331,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6433_0_0v (by simp) n6433_0_0t9
private theorem n6433_0_0j4 : SpanFeatureComponent (atomOwner ⟨6433,by decide⟩) 130 (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) (⟨136802331,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6433_valid endpointValue6434_valid endpointPass6433_4
private theorem n6433_0_0j10 : SpanFeatureComponent (atomOwner ⟨6433,by decide⟩) 130 (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) (⟨136802331,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6433_valid endpointValue6434_valid endpointPass6433_10
theorem atomReplay6433 : Numerics.SpanFeatureBounds (atomOwner ⟨6433,by decide⟩) (atomSpan ⟨6433,by decide⟩) (atomLeft ⟨6433,by decide⟩) (atomRight ⟨6433,by decide⟩) := by
  have hs : atomSpan ⟨6433,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6433,by decide⟩ = (⟨5909772431,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6433,by decide⟩ = (⟨136802331,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6433_0_0j0
  · exact n6433_0_0j1
  · exact n6433_0_0j2
  · exact n6433_0_0j3
  · exact n6433_0_0j4
  · exact n6433_0_0j5
  · exact n6433_0_0j6
  · exact n6433_0_0j7
  · exact n6433_0_0j8
  · exact n6433_0_0j9
  · exact n6433_0_0j10
private theorem n6434_0_0j0 : SpanFeatureComponent (atomOwner ⟨6434,by decide⟩) 130 (⟨136802331,209715200,by decide,by decide⟩ : ℚ) (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6434_0_0v (by simp) n6434_0_0t0
private theorem n6434_0_0j1 : SpanFeatureComponent (atomOwner ⟨6434,by decide⟩) 130 (⟨136802331,209715200,by decide,by decide⟩ : ℚ) (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6434_0_0v (by simp) n6434_0_0t1
private theorem n6434_0_0j2 : SpanFeatureComponent (atomOwner ⟨6434,by decide⟩) 130 (⟨136802331,209715200,by decide,by decide⟩ : ℚ) (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6434_0_0v (by simp) n6434_0_0t2
private theorem n6434_0_0j3 : SpanFeatureComponent (atomOwner ⟨6434,by decide⟩) 130 (⟨136802331,209715200,by decide,by decide⟩ : ℚ) (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6434_0_0v (by simp) n6434_0_0t3
private theorem n6434_0_0j5 : SpanFeatureComponent (atomOwner ⟨6434,by decide⟩) 130 (⟨136802331,209715200,by decide,by decide⟩ : ℚ) (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6434_0_0v (by simp) n6434_0_0t5
private theorem n6434_0_0j6 : SpanFeatureComponent (atomOwner ⟨6434,by decide⟩) 130 (⟨136802331,209715200,by decide,by decide⟩ : ℚ) (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6434_0_0v (fun _ => activeSpan130) n6434_0_0t6
private theorem n6434_0_0j7 : SpanFeatureComponent (atomOwner ⟨6434,by decide⟩) 130 (⟨136802331,209715200,by decide,by decide⟩ : ℚ) (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6434_0_0v (by simp) n6434_0_0t7
private theorem n6434_0_0j8 : SpanFeatureComponent (atomOwner ⟨6434,by decide⟩) 130 (⟨136802331,209715200,by decide,by decide⟩ : ℚ) (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6434_0_0v (by simp) n6434_0_0t8
private theorem n6434_0_0j9 : SpanFeatureComponent (atomOwner ⟨6434,by decide⟩) 130 (⟨136802331,209715200,by decide,by decide⟩ : ℚ) (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6434_0_0v (by simp) n6434_0_0t9
private theorem n6434_0_0j4 : SpanFeatureComponent (atomOwner ⟨6434,by decide⟩) 130 (⟨136802331,209715200,by decide,by decide⟩ : ℚ) (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6434_valid endpointValue6435_valid endpointPass6434_4
private theorem n6434_0_0j10 : SpanFeatureComponent (atomOwner ⟨6434,by decide⟩) 130 (⟨136802331,209715200,by decide,by decide⟩ : ℚ) (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6434_valid endpointValue6435_valid endpointPass6434_10
theorem atomReplay6434 : Numerics.SpanFeatureBounds (atomOwner ⟨6434,by decide⟩) (atomSpan ⟨6434,by decide⟩) (atomLeft ⟨6434,by decide⟩) (atomRight ⟨6434,by decide⟩) := by
  have hs : atomSpan ⟨6434,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6434,by decide⟩ = (⟨136802331,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6434,by decide⟩ = (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6434_0_0j0
  · exact n6434_0_0j1
  · exact n6434_0_0j2
  · exact n6434_0_0j3
  · exact n6434_0_0j4
  · exact n6434_0_0j5
  · exact n6434_0_0j6
  · exact n6434_0_0j7
  · exact n6434_0_0j8
  · exact n6434_0_0j9
  · exact n6434_0_0j10
private theorem n6435_0_0j0 : SpanFeatureComponent (atomOwner ⟨6435,by decide⟩) 130 (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) (⟨7214401,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6435_0_0v (by simp) n6435_0_0t0
private theorem n6435_0_0j1 : SpanFeatureComponent (atomOwner ⟨6435,by decide⟩) 130 (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) (⟨7214401,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6435_0_0v (by simp) n6435_0_0t1
private theorem n6435_0_0j2 : SpanFeatureComponent (atomOwner ⟨6435,by decide⟩) 130 (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) (⟨7214401,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6435_0_0v (by simp) n6435_0_0t2
private theorem n6435_0_0j3 : SpanFeatureComponent (atomOwner ⟨6435,by decide⟩) 130 (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) (⟨7214401,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6435_0_0v (by simp) n6435_0_0t3
private theorem n6435_0_0j5 : SpanFeatureComponent (atomOwner ⟨6435,by decide⟩) 130 (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) (⟨7214401,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6435_0_0v (by simp) n6435_0_0t5
private theorem n6435_0_0j6 : SpanFeatureComponent (atomOwner ⟨6435,by decide⟩) 130 (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) (⟨7214401,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6435_0_0v (fun _ => activeSpan130) n6435_0_0t6
private theorem n6435_0_0j7 : SpanFeatureComponent (atomOwner ⟨6435,by decide⟩) 130 (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) (⟨7214401,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6435_0_0v (by simp) n6435_0_0t7
private theorem n6435_0_0j8 : SpanFeatureComponent (atomOwner ⟨6435,by decide⟩) 130 (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) (⟨7214401,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6435_0_0v (by simp) n6435_0_0t8
private theorem n6435_0_0j9 : SpanFeatureComponent (atomOwner ⟨6435,by decide⟩) 130 (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) (⟨7214401,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6435_0_0v (by simp) n6435_0_0t9
private theorem n6435_0_0j4 : SpanFeatureComponent (atomOwner ⟨6435,by decide⟩) 130 (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) (⟨7214401,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6435_valid endpointValue6436_valid endpointPass6435_4
private theorem n6435_0_0j10 : SpanFeatureComponent (atomOwner ⟨6435,by decide⟩) 130 (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) (⟨7214401,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6435_valid endpointValue6436_valid endpointPass6435_10
theorem atomReplay6435 : Numerics.SpanFeatureBounds (atomOwner ⟨6435,by decide⟩) (atomSpan ⟨6435,by decide⟩) (atomLeft ⟨6435,by decide⟩) (atomRight ⟨6435,by decide⟩) := by
  have hs : atomSpan ⟨6435,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6435,by decide⟩ = (⟨5909948989,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6435,by decide⟩ = (⟨7214401,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6435_0_0j0
  · exact n6435_0_0j1
  · exact n6435_0_0j2
  · exact n6435_0_0j3
  · exact n6435_0_0j4
  · exact n6435_0_0j5
  · exact n6435_0_0j6
  · exact n6435_0_0j7
  · exact n6435_0_0j8
  · exact n6435_0_0j9
  · exact n6435_0_0j10
private theorem n6436_0_0j0 : SpanFeatureComponent (atomOwner ⟨6436,by decide⟩) 130 (⟨7214401,11059200,by decide,by decide⟩ : ℚ) (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6436_0_0v (by simp) n6436_0_0t0
private theorem n6436_0_0j1 : SpanFeatureComponent (atomOwner ⟨6436,by decide⟩) 130 (⟨7214401,11059200,by decide,by decide⟩ : ℚ) (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6436_0_0v (by simp) n6436_0_0t1
private theorem n6436_0_0j2 : SpanFeatureComponent (atomOwner ⟨6436,by decide⟩) 130 (⟨7214401,11059200,by decide,by decide⟩ : ℚ) (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6436_0_0v (by simp) n6436_0_0t2
private theorem n6436_0_0j3 : SpanFeatureComponent (atomOwner ⟨6436,by decide⟩) 130 (⟨7214401,11059200,by decide,by decide⟩ : ℚ) (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6436_0_0v (by simp) n6436_0_0t3
private theorem n6436_0_0j5 : SpanFeatureComponent (atomOwner ⟨6436,by decide⟩) 130 (⟨7214401,11059200,by decide,by decide⟩ : ℚ) (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6436_0_0v (by simp) n6436_0_0t5
private theorem n6436_0_0j6 : SpanFeatureComponent (atomOwner ⟨6436,by decide⟩) 130 (⟨7214401,11059200,by decide,by decide⟩ : ℚ) (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6436_0_0v (fun _ => activeSpan130) n6436_0_0t6
private theorem n6436_0_0j7 : SpanFeatureComponent (atomOwner ⟨6436,by decide⟩) 130 (⟨7214401,11059200,by decide,by decide⟩ : ℚ) (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6436_0_0v (by simp) n6436_0_0t7
private theorem n6436_0_0j8 : SpanFeatureComponent (atomOwner ⟨6436,by decide⟩) 130 (⟨7214401,11059200,by decide,by decide⟩ : ℚ) (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6436_0_0v (by simp) n6436_0_0t8
private theorem n6436_0_0j9 : SpanFeatureComponent (atomOwner ⟨6436,by decide⟩) 130 (⟨7214401,11059200,by decide,by decide⟩ : ℚ) (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6436_0_0v (by simp) n6436_0_0t9
private theorem n6436_0_0j4 : SpanFeatureComponent (atomOwner ⟨6436,by decide⟩) 130 (⟨7214401,11059200,by decide,by decide⟩ : ℚ) (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6436_valid endpointValue6437_valid endpointPass6436_4
private theorem n6436_0_0j10 : SpanFeatureComponent (atomOwner ⟨6436,by decide⟩) 130 (⟨7214401,11059200,by decide,by decide⟩ : ℚ) (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6436_valid endpointValue6437_valid endpointPass6436_10
theorem atomReplay6436 : Numerics.SpanFeatureBounds (atomOwner ⟨6436,by decide⟩) (atomSpan ⟨6436,by decide⟩) (atomLeft ⟨6436,by decide⟩) (atomRight ⟨6436,by decide⟩) := by
  have hs : atomSpan ⟨6436,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6436,by decide⟩ = (⟨7214401,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6436,by decide⟩ = (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6436_0_0j0
  · exact n6436_0_0j1
  · exact n6436_0_0j2
  · exact n6436_0_0j3
  · exact n6436_0_0j4
  · exact n6436_0_0j5
  · exact n6436_0_0j6
  · exact n6436_0_0j7
  · exact n6436_0_0j8
  · exact n6436_0_0j9
  · exact n6436_0_0j10
private theorem n6437_0_0j0 : SpanFeatureComponent (atomOwner ⟨6437,by decide⟩) 130 (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6437_0_0v (by simp) n6437_0_0t0
private theorem n6437_0_0j1 : SpanFeatureComponent (atomOwner ⟨6437,by decide⟩) 130 (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6437_0_0v (by simp) n6437_0_0t1
private theorem n6437_0_0j2 : SpanFeatureComponent (atomOwner ⟨6437,by decide⟩) 130 (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6437_0_0v (by simp) n6437_0_0t2
private theorem n6437_0_0j3 : SpanFeatureComponent (atomOwner ⟨6437,by decide⟩) 130 (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6437_0_0v (by simp) n6437_0_0t3
private theorem n6437_0_0j5 : SpanFeatureComponent (atomOwner ⟨6437,by decide⟩) 130 (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6437_0_0v (by simp) n6437_0_0t5
private theorem n6437_0_0j6 : SpanFeatureComponent (atomOwner ⟨6437,by decide⟩) 130 (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6437_0_0v (fun _ => activeSpan130) n6437_0_0t6
private theorem n6437_0_0j7 : SpanFeatureComponent (atomOwner ⟨6437,by decide⟩) 130 (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6437_0_0v (by simp) n6437_0_0t7
private theorem n6437_0_0j8 : SpanFeatureComponent (atomOwner ⟨6437,by decide⟩) 130 (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6437_0_0v (by simp) n6437_0_0t8
private theorem n6437_0_0j9 : SpanFeatureComponent (atomOwner ⟨6437,by decide⟩) 130 (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6437_0_0v (by simp) n6437_0_0t9
private theorem n6437_0_0j4 : SpanFeatureComponent (atomOwner ⟨6437,by decide⟩) 130 (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6437_valid endpointValue6438_valid endpointPass6437_4
private theorem n6437_0_0j10 : SpanFeatureComponent (atomOwner ⟨6437,by decide⟩) 130 (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6437_valid endpointValue6438_valid endpointPass6437_10
theorem atomReplay6437 : Numerics.SpanFeatureBounds (atomOwner ⟨6437,by decide⟩) (atomSpan ⟨6437,by decide⟩) (atomLeft ⟨6437,by decide⟩) (atomRight ⟨6437,by decide⟩) := by
  have hs : atomSpan ⟨6437,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6437,by decide⟩ = (⟨1094467709,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6437,by decide⟩ = (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6437_0_0j0
  · exact n6437_0_0j1
  · exact n6437_0_0j2
  · exact n6437_0_0j3
  · exact n6437_0_0j4
  · exact n6437_0_0j5
  · exact n6437_0_0j6
  · exact n6437_0_0j7
  · exact n6437_0_0j8
  · exact n6437_0_0j9
  · exact n6437_0_0j10
private theorem n6438_0_0j0 : SpanFeatureComponent (atomOwner ⟨6438,by decide⟩) 130 (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6438_0_0v (by simp) n6438_0_0t0
private theorem n6438_0_0j1 : SpanFeatureComponent (atomOwner ⟨6438,by decide⟩) 130 (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6438_0_0v (by simp) n6438_0_0t1
private theorem n6438_0_0j2 : SpanFeatureComponent (atomOwner ⟨6438,by decide⟩) 130 (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6438_0_0v (by simp) n6438_0_0t2
private theorem n6438_0_0j3 : SpanFeatureComponent (atomOwner ⟨6438,by decide⟩) 130 (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6438_0_0v (by simp) n6438_0_0t3
private theorem n6438_0_0j5 : SpanFeatureComponent (atomOwner ⟨6438,by decide⟩) 130 (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6438_0_0v (by simp) n6438_0_0t5
private theorem n6438_0_0j6 : SpanFeatureComponent (atomOwner ⟨6438,by decide⟩) 130 (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6438_0_0v (fun _ => activeSpan130) n6438_0_0t6
private theorem n6438_0_0j7 : SpanFeatureComponent (atomOwner ⟨6438,by decide⟩) 130 (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6438_0_0v (by simp) n6438_0_0t7
private theorem n6438_0_0j8 : SpanFeatureComponent (atomOwner ⟨6438,by decide⟩) 130 (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6438_0_0v (by simp) n6438_0_0t8
private theorem n6438_0_0j9 : SpanFeatureComponent (atomOwner ⟨6438,by decide⟩) 130 (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6438_0_0v (by simp) n6438_0_0t9
private theorem n6438_0_0j4 : SpanFeatureComponent (atomOwner ⟨6438,by decide⟩) 130 (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6438_valid endpointValue6439_valid endpointPass6438_4
private theorem n6438_0_0j10 : SpanFeatureComponent (atomOwner ⟨6438,by decide⟩) 130 (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6438_valid endpointValue6439_valid endpointPass6438_10
theorem atomReplay6438 : Numerics.SpanFeatureBounds (atomOwner ⟨6438,by decide⟩) (atomSpan ⟨6438,by decide⟩) (atomLeft ⟨6438,by decide⟩) (atomRight ⟨6438,by decide⟩) := by
  have hs : atomSpan ⟨6438,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6438,by decide⟩ = (⟨738776747,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6438,by decide⟩ = (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6438_0_0j0
  · exact n6438_0_0j1
  · exact n6438_0_0j2
  · exact n6438_0_0j3
  · exact n6438_0_0j4
  · exact n6438_0_0j5
  · exact n6438_0_0j6
  · exact n6438_0_0j7
  · exact n6438_0_0j8
  · exact n6438_0_0j9
  · exact n6438_0_0j10
private theorem n6439_0_0j0 : SpanFeatureComponent (atomOwner ⟨6439,by decide⟩) 130 (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) (⟨684073,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6439_0_0v (by simp) n6439_0_0t0
private theorem n6439_0_0j1 : SpanFeatureComponent (atomOwner ⟨6439,by decide⟩) 130 (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) (⟨684073,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6439_0_0v (by simp) n6439_0_0t1
private theorem n6439_0_0j2 : SpanFeatureComponent (atomOwner ⟨6439,by decide⟩) 130 (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) (⟨684073,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6439_0_0v (by simp) n6439_0_0t2
private theorem n6439_0_0j3 : SpanFeatureComponent (atomOwner ⟨6439,by decide⟩) 130 (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) (⟨684073,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6439_0_0v (by simp) n6439_0_0t3
private theorem n6439_0_0j5 : SpanFeatureComponent (atomOwner ⟨6439,by decide⟩) 130 (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) (⟨684073,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6439_0_0v (by simp) n6439_0_0t5
private theorem n6439_0_0j6 : SpanFeatureComponent (atomOwner ⟨6439,by decide⟩) 130 (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) (⟨684073,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6439_0_0v (fun _ => activeSpan130) n6439_0_0t6
private theorem n6439_0_0j7 : SpanFeatureComponent (atomOwner ⟨6439,by decide⟩) 130 (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) (⟨684073,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6439_0_0v (by simp) n6439_0_0t7
private theorem n6439_0_0j8 : SpanFeatureComponent (atomOwner ⟨6439,by decide⟩) 130 (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) (⟨684073,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6439_0_0v (by simp) n6439_0_0t8
private theorem n6439_0_0j9 : SpanFeatureComponent (atomOwner ⟨6439,by decide⟩) 130 (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) (⟨684073,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6439_0_0v (by simp) n6439_0_0t9
private theorem n6439_0_0j4 : SpanFeatureComponent (atomOwner ⟨6439,by decide⟩) 130 (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) (⟨684073,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6439_valid endpointValue6440_valid endpointPass6439_4
private theorem n6439_0_0j10 : SpanFeatureComponent (atomOwner ⟨6439,by decide⟩) 130 (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) (⟨684073,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6439_valid endpointValue6440_valid endpointPass6439_10
theorem atomReplay6439 : Numerics.SpanFeatureBounds (atomOwner ⟨6439,by decide⟩) (atomSpan ⟨6439,by decide⟩) (atomLeft ⟨6439,by decide⟩) (atomRight ⟨6439,by decide⟩) := by
  have hs : atomSpan ⟨6439,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6439,by decide⟩ = (⟨29551511701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6439,by decide⟩ = (⟨684073,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6439_0_0j0
  · exact n6439_0_0j1
  · exact n6439_0_0j2
  · exact n6439_0_0j3
  · exact n6439_0_0j4
  · exact n6439_0_0j5
  · exact n6439_0_0j6
  · exact n6439_0_0j7
  · exact n6439_0_0j8
  · exact n6439_0_0j9
  · exact n6439_0_0j10
private theorem n6440_0_0j0 : SpanFeatureComponent (atomOwner ⟨6440,by decide⟩) 130 (⟨684073,1048576,by decide,by decide⟩ : ℚ) (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6440_0_0v (by simp) n6440_0_0t0
private theorem n6440_0_0j1 : SpanFeatureComponent (atomOwner ⟨6440,by decide⟩) 130 (⟨684073,1048576,by decide,by decide⟩ : ℚ) (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6440_0_0v (by simp) n6440_0_0t1
private theorem n6440_0_0j2 : SpanFeatureComponent (atomOwner ⟨6440,by decide⟩) 130 (⟨684073,1048576,by decide,by decide⟩ : ℚ) (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6440_0_0v (by simp) n6440_0_0t2
private theorem n6440_0_0j3 : SpanFeatureComponent (atomOwner ⟨6440,by decide⟩) 130 (⟨684073,1048576,by decide,by decide⟩ : ℚ) (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6440_0_0v (by simp) n6440_0_0t3
private theorem n6440_0_0j5 : SpanFeatureComponent (atomOwner ⟨6440,by decide⟩) 130 (⟨684073,1048576,by decide,by decide⟩ : ℚ) (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6440_0_0v (by simp) n6440_0_0t5
private theorem n6440_0_0j6 : SpanFeatureComponent (atomOwner ⟨6440,by decide⟩) 130 (⟨684073,1048576,by decide,by decide⟩ : ℚ) (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6440_0_0v (fun _ => activeSpan130) n6440_0_0t6
private theorem n6440_0_0j7 : SpanFeatureComponent (atomOwner ⟨6440,by decide⟩) 130 (⟨684073,1048576,by decide,by decide⟩ : ℚ) (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6440_0_0v (by simp) n6440_0_0t7
private theorem n6440_0_0j8 : SpanFeatureComponent (atomOwner ⟨6440,by decide⟩) 130 (⟨684073,1048576,by decide,by decide⟩ : ℚ) (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6440_0_0v (by simp) n6440_0_0t8
private theorem n6440_0_0j9 : SpanFeatureComponent (atomOwner ⟨6440,by decide⟩) 130 (⟨684073,1048576,by decide,by decide⟩ : ℚ) (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6440_0_0v (by simp) n6440_0_0t9
private theorem n6440_0_0j4 : SpanFeatureComponent (atomOwner ⟨6440,by decide⟩) 130 (⟨684073,1048576,by decide,by decide⟩ : ℚ) (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6440_valid endpointValue6441_valid endpointPass6440_4
private theorem n6440_0_0j10 : SpanFeatureComponent (atomOwner ⟨6440,by decide⟩) 130 (⟨684073,1048576,by decide,by decide⟩ : ℚ) (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6440_valid endpointValue6441_valid endpointPass6440_10
theorem atomReplay6440 : Numerics.SpanFeatureBounds (atomOwner ⟨6440,by decide⟩) (atomSpan ⟨6440,by decide⟩) (atomLeft ⟨6440,by decide⟩) (atomRight ⟨6440,by decide⟩) := by
  have hs : atomSpan ⟨6440,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6440,by decide⟩ = (⟨684073,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6440,by decide⟩ = (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6440_0_0j0
  · exact n6440_0_0j1
  · exact n6440_0_0j2
  · exact n6440_0_0j3
  · exact n6440_0_0j4
  · exact n6440_0_0j5
  · exact n6440_0_0j6
  · exact n6440_0_0j7
  · exact n6440_0_0j8
  · exact n6440_0_0j9
  · exact n6440_0_0j10
private theorem n6441_0_0j0 : SpanFeatureComponent (atomOwner ⟨6441,by decide⟩) 130 (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6441_0_0v (by simp) n6441_0_0t0
private theorem n6441_0_0j1 : SpanFeatureComponent (atomOwner ⟨6441,by decide⟩) 130 (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6441_0_0v (by simp) n6441_0_0t1
private theorem n6441_0_0j2 : SpanFeatureComponent (atomOwner ⟨6441,by decide⟩) 130 (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6441_0_0v (by simp) n6441_0_0t2
private theorem n6441_0_0j3 : SpanFeatureComponent (atomOwner ⟨6441,by decide⟩) 130 (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6441_0_0v (by simp) n6441_0_0t3
private theorem n6441_0_0j5 : SpanFeatureComponent (atomOwner ⟨6441,by decide⟩) 130 (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6441_0_0v (by simp) n6441_0_0t5
private theorem n6441_0_0j6 : SpanFeatureComponent (atomOwner ⟨6441,by decide⟩) 130 (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6441_0_0v (fun _ => activeSpan130) n6441_0_0t6
private theorem n6441_0_0j7 : SpanFeatureComponent (atomOwner ⟨6441,by decide⟩) 130 (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6441_0_0v (by simp) n6441_0_0t7
private theorem n6441_0_0j8 : SpanFeatureComponent (atomOwner ⟨6441,by decide⟩) 130 (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6441_0_0v (by simp) n6441_0_0t8
private theorem n6441_0_0j9 : SpanFeatureComponent (atomOwner ⟨6441,by decide⟩) 130 (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6441_0_0v (by simp) n6441_0_0t9
private theorem n6441_0_0j4 : SpanFeatureComponent (atomOwner ⟨6441,by decide⟩) 130 (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6441_valid endpointValue6442_valid endpointPass6441_4
private theorem n6441_0_0j10 : SpanFeatureComponent (atomOwner ⟨6441,by decide⟩) 130 (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6441_valid endpointValue6442_valid endpointPass6441_10
theorem atomReplay6441 : Numerics.SpanFeatureBounds (atomOwner ⟨6441,by decide⟩) (atomSpan ⟨6441,by decide⟩) (atomLeft ⟨6441,by decide⟩) (atomRight ⟨6441,by decide⟩) := by
  have hs : atomSpan ⟨6441,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6441,by decide⟩ = (⟨29552395571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6441,by decide⟩ = (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6441_0_0j0
  · exact n6441_0_0j1
  · exact n6441_0_0j2
  · exact n6441_0_0j3
  · exact n6441_0_0j4
  · exact n6441_0_0j5
  · exact n6441_0_0j6
  · exact n6441_0_0j7
  · exact n6441_0_0j8
  · exact n6441_0_0j9
  · exact n6441_0_0j10
private theorem n6442_0_0j0 : SpanFeatureComponent (atomOwner ⟨6442,by decide⟩) 130 (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) (⟨218913183,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6442_0_0v (by simp) n6442_0_0t0
private theorem n6442_0_0j1 : SpanFeatureComponent (atomOwner ⟨6442,by decide⟩) 130 (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) (⟨218913183,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6442_0_0v (by simp) n6442_0_0t1
private theorem n6442_0_0j2 : SpanFeatureComponent (atomOwner ⟨6442,by decide⟩) 130 (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) (⟨218913183,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6442_0_0v (by simp) n6442_0_0t2
private theorem n6442_0_0j3 : SpanFeatureComponent (atomOwner ⟨6442,by decide⟩) 130 (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) (⟨218913183,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6442_0_0v (by simp) n6442_0_0t3
private theorem n6442_0_0j5 : SpanFeatureComponent (atomOwner ⟨6442,by decide⟩) 130 (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) (⟨218913183,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6442_0_0v (by simp) n6442_0_0t5
private theorem n6442_0_0j6 : SpanFeatureComponent (atomOwner ⟨6442,by decide⟩) 130 (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) (⟨218913183,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6442_0_0v (fun _ => activeSpan130) n6442_0_0t6
private theorem n6442_0_0j7 : SpanFeatureComponent (atomOwner ⟨6442,by decide⟩) 130 (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) (⟨218913183,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6442_0_0v (by simp) n6442_0_0t7
private theorem n6442_0_0j8 : SpanFeatureComponent (atomOwner ⟨6442,by decide⟩) 130 (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) (⟨218913183,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6442_0_0v (by simp) n6442_0_0t8
private theorem n6442_0_0j9 : SpanFeatureComponent (atomOwner ⟨6442,by decide⟩) 130 (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) (⟨218913183,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6442_0_0v (by simp) n6442_0_0t9
private theorem n6442_0_0j4 : SpanFeatureComponent (atomOwner ⟨6442,by decide⟩) 130 (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) (⟨218913183,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6442_valid endpointValue6443_valid endpointPass6442_4
private theorem n6442_0_0j10 : SpanFeatureComponent (atomOwner ⟨6442,by decide⟩) 130 (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) (⟨218913183,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6442_valid endpointValue6443_valid endpointPass6442_10
theorem atomReplay6442 : Numerics.SpanFeatureBounds (atomOwner ⟨6442,by decide⟩) (atomSpan ⟨6442,by decide⟩) (atomLeft ⟨6442,by decide⟩) (atomRight ⟨6442,by decide⟩) := by
  have hs : atomSpan ⟨6442,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6442,by decide⟩ = (⟨3694104701,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6442,by decide⟩ = (⟨218913183,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6442_0_0j0
  · exact n6442_0_0j1
  · exact n6442_0_0j2
  · exact n6442_0_0j3
  · exact n6442_0_0j4
  · exact n6442_0_0j5
  · exact n6442_0_0j6
  · exact n6442_0_0j7
  · exact n6442_0_0j8
  · exact n6442_0_0j9
  · exact n6442_0_0j10
private theorem n6443_0_0j0 : SpanFeatureComponent (atomOwner ⟨6443,by decide⟩) 130 (⟨218913183,335544320,by decide,by decide⟩ : ℚ) (⟨57722113,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6443_0_0v (by simp) n6443_0_0t0
private theorem n6443_0_0j1 : SpanFeatureComponent (atomOwner ⟨6443,by decide⟩) 130 (⟨218913183,335544320,by decide,by decide⟩ : ℚ) (⟨57722113,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6443_0_0v (by simp) n6443_0_0t1
private theorem n6443_0_0j2 : SpanFeatureComponent (atomOwner ⟨6443,by decide⟩) 130 (⟨218913183,335544320,by decide,by decide⟩ : ℚ) (⟨57722113,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6443_0_0v (by simp) n6443_0_0t2
private theorem n6443_0_0j3 : SpanFeatureComponent (atomOwner ⟨6443,by decide⟩) 130 (⟨218913183,335544320,by decide,by decide⟩ : ℚ) (⟨57722113,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6443_0_0v (by simp) n6443_0_0t3
private theorem n6443_0_0j5 : SpanFeatureComponent (atomOwner ⟨6443,by decide⟩) 130 (⟨218913183,335544320,by decide,by decide⟩ : ℚ) (⟨57722113,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6443_0_0v (by simp) n6443_0_0t5
private theorem n6443_0_0j6 : SpanFeatureComponent (atomOwner ⟨6443,by decide⟩) 130 (⟨218913183,335544320,by decide,by decide⟩ : ℚ) (⟨57722113,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6443_0_0v (fun _ => activeSpan130) n6443_0_0t6
private theorem n6443_0_0j7 : SpanFeatureComponent (atomOwner ⟨6443,by decide⟩) 130 (⟨218913183,335544320,by decide,by decide⟩ : ℚ) (⟨57722113,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6443_0_0v (by simp) n6443_0_0t7
private theorem n6443_0_0j8 : SpanFeatureComponent (atomOwner ⟨6443,by decide⟩) 130 (⟨218913183,335544320,by decide,by decide⟩ : ℚ) (⟨57722113,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6443_0_0v (by simp) n6443_0_0t8
private theorem n6443_0_0j9 : SpanFeatureComponent (atomOwner ⟨6443,by decide⟩) 130 (⟨218913183,335544320,by decide,by decide⟩ : ℚ) (⟨57722113,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6443_0_0v (by simp) n6443_0_0t9
private theorem n6443_0_0j4 : SpanFeatureComponent (atomOwner ⟨6443,by decide⟩) 130 (⟨218913183,335544320,by decide,by decide⟩ : ℚ) (⟨57722113,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6443_valid endpointValue6444_valid endpointPass6443_4
private theorem n6443_0_0j10 : SpanFeatureComponent (atomOwner ⟨6443,by decide⟩) 130 (⟨218913183,335544320,by decide,by decide⟩ : ℚ) (⟨57722113,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6443_valid endpointValue6444_valid endpointPass6443_10
theorem atomReplay6443 : Numerics.SpanFeatureBounds (atomOwner ⟨6443,by decide⟩) (atomSpan ⟨6443,by decide⟩) (atomLeft ⟨6443,by decide⟩) (atomRight ⟨6443,by decide⟩) := by
  have hs : atomSpan ⟨6443,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6443,by decide⟩ = (⟨218913183,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6443,by decide⟩ = (⟨57722113,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6443_0_0j0
  · exact n6443_0_0j1
  · exact n6443_0_0j2
  · exact n6443_0_0j3
  · exact n6443_0_0j4
  · exact n6443_0_0j5
  · exact n6443_0_0j6
  · exact n6443_0_0j7
  · exact n6443_0_0j8
  · exact n6443_0_0j9
  · exact n6443_0_0j10
private theorem n6444_0_0j0 : SpanFeatureComponent (atomOwner ⟨6444,by decide⟩) 130 (⟨57722113,88473600,by decide,by decide⟩ : ℚ) (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6444_0_0v (by simp) n6444_0_0t0
private theorem n6444_0_0j1 : SpanFeatureComponent (atomOwner ⟨6444,by decide⟩) 130 (⟨57722113,88473600,by decide,by decide⟩ : ℚ) (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6444_0_0v (by simp) n6444_0_0t1
private theorem n6444_0_0j2 : SpanFeatureComponent (atomOwner ⟨6444,by decide⟩) 130 (⟨57722113,88473600,by decide,by decide⟩ : ℚ) (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6444_0_0v (by simp) n6444_0_0t2
private theorem n6444_0_0j3 : SpanFeatureComponent (atomOwner ⟨6444,by decide⟩) 130 (⟨57722113,88473600,by decide,by decide⟩ : ℚ) (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6444_0_0v (by simp) n6444_0_0t3
private theorem n6444_0_0j5 : SpanFeatureComponent (atomOwner ⟨6444,by decide⟩) 130 (⟨57722113,88473600,by decide,by decide⟩ : ℚ) (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6444_0_0v (by simp) n6444_0_0t5
private theorem n6444_0_0j6 : SpanFeatureComponent (atomOwner ⟨6444,by decide⟩) 130 (⟨57722113,88473600,by decide,by decide⟩ : ℚ) (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6444_0_0v (fun _ => activeSpan130) n6444_0_0t6
private theorem n6444_0_0j7 : SpanFeatureComponent (atomOwner ⟨6444,by decide⟩) 130 (⟨57722113,88473600,by decide,by decide⟩ : ℚ) (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6444_0_0v (by simp) n6444_0_0t7
private theorem n6444_0_0j8 : SpanFeatureComponent (atomOwner ⟨6444,by decide⟩) 130 (⟨57722113,88473600,by decide,by decide⟩ : ℚ) (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6444_0_0v (by simp) n6444_0_0t8
private theorem n6444_0_0j9 : SpanFeatureComponent (atomOwner ⟨6444,by decide⟩) 130 (⟨57722113,88473600,by decide,by decide⟩ : ℚ) (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6444_0_0v (by simp) n6444_0_0t9
private theorem n6444_0_0j4 : SpanFeatureComponent (atomOwner ⟨6444,by decide⟩) 130 (⟨57722113,88473600,by decide,by decide⟩ : ℚ) (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6444_valid endpointValue6445_valid endpointPass6444_4
private theorem n6444_0_0j10 : SpanFeatureComponent (atomOwner ⟨6444,by decide⟩) 130 (⟨57722113,88473600,by decide,by decide⟩ : ℚ) (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6444_valid endpointValue6445_valid endpointPass6444_10
theorem atomReplay6444 : Numerics.SpanFeatureBounds (atomOwner ⟨6444,by decide⟩) (atomSpan ⟨6444,by decide⟩) (atomLeft ⟨6444,by decide⟩) (atomRight ⟨6444,by decide⟩) := by
  have hs : atomSpan ⟨6444,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6444,by decide⟩ = (⟨57722113,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6444,by decide⟩ = (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6444_0_0j0
  · exact n6444_0_0j1
  · exact n6444_0_0j2
  · exact n6444_0_0j3
  · exact n6444_0_0j4
  · exact n6444_0_0j5
  · exact n6444_0_0j6
  · exact n6444_0_0j7
  · exact n6444_0_0j8
  · exact n6444_0_0j9
  · exact n6444_0_0j10
private theorem n6445_0_0j0 : SpanFeatureComponent (atomOwner ⟨6445,by decide⟩) 130 (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) (⟨136826881,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6445_0_0v (by simp) n6445_0_0t0
private theorem n6445_0_0j1 : SpanFeatureComponent (atomOwner ⟨6445,by decide⟩) 130 (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) (⟨136826881,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6445_0_0v (by simp) n6445_0_0t1
private theorem n6445_0_0j2 : SpanFeatureComponent (atomOwner ⟨6445,by decide⟩) 130 (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) (⟨136826881,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6445_0_0v (by simp) n6445_0_0t2
private theorem n6445_0_0j3 : SpanFeatureComponent (atomOwner ⟨6445,by decide⟩) 130 (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) (⟨136826881,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6445_0_0v (by simp) n6445_0_0t3
private theorem n6445_0_0j5 : SpanFeatureComponent (atomOwner ⟨6445,by decide⟩) 130 (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) (⟨136826881,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6445_0_0v (by simp) n6445_0_0t5
private theorem n6445_0_0j6 : SpanFeatureComponent (atomOwner ⟨6445,by decide⟩) 130 (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) (⟨136826881,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6445_0_0v (fun _ => activeSpan130) n6445_0_0t6
private theorem n6445_0_0j7 : SpanFeatureComponent (atomOwner ⟨6445,by decide⟩) 130 (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) (⟨136826881,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6445_0_0v (by simp) n6445_0_0t7
private theorem n6445_0_0j8 : SpanFeatureComponent (atomOwner ⟨6445,by decide⟩) 130 (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) (⟨136826881,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6445_0_0v (by simp) n6445_0_0t8
private theorem n6445_0_0j9 : SpanFeatureComponent (atomOwner ⟨6445,by decide⟩) 130 (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) (⟨136826881,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6445_0_0v (by simp) n6445_0_0t9
private theorem n6445_0_0j4 : SpanFeatureComponent (atomOwner ⟨6445,by decide⟩) 130 (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) (⟨136826881,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6445_valid endpointValue6446_valid endpointPass6445_4
private theorem n6445_0_0j10 : SpanFeatureComponent (atomOwner ⟨6445,by decide⟩) 130 (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) (⟨136826881,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6445_valid endpointValue6446_valid endpointPass6445_10
theorem atomReplay6445 : Numerics.SpanFeatureBounds (atomOwner ⟨6445,by decide⟩) (atomSpan ⟨6445,by decide⟩) (atomLeft ⟨6445,by decide⟩) (atomRight ⟨6445,by decide⟩) := by
  have hs : atomSpan ⟨6445,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6445,by decide⟩ = (⟨5910832811,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6445,by decide⟩ = (⟨136826881,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6445_0_0j0
  · exact n6445_0_0j1
  · exact n6445_0_0j2
  · exact n6445_0_0j3
  · exact n6445_0_0j4
  · exact n6445_0_0j5
  · exact n6445_0_0j6
  · exact n6445_0_0j7
  · exact n6445_0_0j8
  · exact n6445_0_0j9
  · exact n6445_0_0j10
private theorem n6446_0_0j0 : SpanFeatureComponent (atomOwner ⟨6446,by decide⟩) 130 (⟨136826881,209715200,by decide,by decide⟩ : ℚ) (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6446_0_0v (by simp) n6446_0_0t0
private theorem n6446_0_0j1 : SpanFeatureComponent (atomOwner ⟨6446,by decide⟩) 130 (⟨136826881,209715200,by decide,by decide⟩ : ℚ) (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6446_0_0v (by simp) n6446_0_0t1
private theorem n6446_0_0j2 : SpanFeatureComponent (atomOwner ⟨6446,by decide⟩) 130 (⟨136826881,209715200,by decide,by decide⟩ : ℚ) (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6446_0_0v (by simp) n6446_0_0t2
private theorem n6446_0_0j3 : SpanFeatureComponent (atomOwner ⟨6446,by decide⟩) 130 (⟨136826881,209715200,by decide,by decide⟩ : ℚ) (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6446_0_0v (by simp) n6446_0_0t3
private theorem n6446_0_0j5 : SpanFeatureComponent (atomOwner ⟨6446,by decide⟩) 130 (⟨136826881,209715200,by decide,by decide⟩ : ℚ) (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6446_0_0v (by simp) n6446_0_0t5
private theorem n6446_0_0j6 : SpanFeatureComponent (atomOwner ⟨6446,by decide⟩) 130 (⟨136826881,209715200,by decide,by decide⟩ : ℚ) (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6446_0_0v (fun _ => activeSpan130) n6446_0_0t6
private theorem n6446_0_0j7 : SpanFeatureComponent (atomOwner ⟨6446,by decide⟩) 130 (⟨136826881,209715200,by decide,by decide⟩ : ℚ) (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6446_0_0v (by simp) n6446_0_0t7
private theorem n6446_0_0j8 : SpanFeatureComponent (atomOwner ⟨6446,by decide⟩) 130 (⟨136826881,209715200,by decide,by decide⟩ : ℚ) (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6446_0_0v (by simp) n6446_0_0t8
private theorem n6446_0_0j9 : SpanFeatureComponent (atomOwner ⟨6446,by decide⟩) 130 (⟨136826881,209715200,by decide,by decide⟩ : ℚ) (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6446_0_0v (by simp) n6446_0_0t9
private theorem n6446_0_0j4 : SpanFeatureComponent (atomOwner ⟨6446,by decide⟩) 130 (⟨136826881,209715200,by decide,by decide⟩ : ℚ) (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6446_valid endpointValue6447_valid endpointPass6446_4
private theorem n6446_0_0j10 : SpanFeatureComponent (atomOwner ⟨6446,by decide⟩) 130 (⟨136826881,209715200,by decide,by decide⟩ : ℚ) (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6446_valid endpointValue6447_valid endpointPass6446_10
theorem atomReplay6446 : Numerics.SpanFeatureBounds (atomOwner ⟨6446,by decide⟩) (atomSpan ⟨6446,by decide⟩) (atomLeft ⟨6446,by decide⟩) (atomRight ⟨6446,by decide⟩) := by
  have hs : atomSpan ⟨6446,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6446,by decide⟩ = (⟨136826881,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6446,by decide⟩ = (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6446_0_0j0
  · exact n6446_0_0j1
  · exact n6446_0_0j2
  · exact n6446_0_0j3
  · exact n6446_0_0j4
  · exact n6446_0_0j5
  · exact n6446_0_0j6
  · exact n6446_0_0j7
  · exact n6446_0_0j8
  · exact n6446_0_0j9
  · exact n6446_0_0j10
private theorem n6447_0_0j0 : SpanFeatureComponent (atomOwner ⟨6447,by decide⟩) 130 (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) (⟨92360909,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6447_0_0v (by simp) n6447_0_0t0
private theorem n6447_0_0j1 : SpanFeatureComponent (atomOwner ⟨6447,by decide⟩) 130 (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) (⟨92360909,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6447_0_0v (by simp) n6447_0_0t1
private theorem n6447_0_0j2 : SpanFeatureComponent (atomOwner ⟨6447,by decide⟩) 130 (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) (⟨92360909,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6447_0_0v (by simp) n6447_0_0t2
private theorem n6447_0_0j3 : SpanFeatureComponent (atomOwner ⟨6447,by decide⟩) 130 (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) (⟨92360909,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6447_0_0v (by simp) n6447_0_0t3
private theorem n6447_0_0j5 : SpanFeatureComponent (atomOwner ⟨6447,by decide⟩) 130 (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) (⟨92360909,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6447_0_0v (by simp) n6447_0_0t5
private theorem n6447_0_0j6 : SpanFeatureComponent (atomOwner ⟨6447,by decide⟩) 130 (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) (⟨92360909,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6447_0_0v (fun _ => activeSpan130) n6447_0_0t6
private theorem n6447_0_0j7 : SpanFeatureComponent (atomOwner ⟨6447,by decide⟩) 130 (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) (⟨92360909,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6447_0_0v (by simp) n6447_0_0t7
private theorem n6447_0_0j8 : SpanFeatureComponent (atomOwner ⟨6447,by decide⟩) 130 (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) (⟨92360909,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6447_0_0v (by simp) n6447_0_0t8
private theorem n6447_0_0j9 : SpanFeatureComponent (atomOwner ⟨6447,by decide⟩) 130 (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) (⟨92360909,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6447_0_0v (by simp) n6447_0_0t9
private theorem n6447_0_0j4 : SpanFeatureComponent (atomOwner ⟨6447,by decide⟩) 130 (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) (⟨92360909,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6447_valid endpointValue6448_valid endpointPass6447_4
private theorem n6447_0_0j10 : SpanFeatureComponent (atomOwner ⟨6447,by decide⟩) 130 (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) (⟨92360909,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6447_valid endpointValue6448_valid endpointPass6447_10
theorem atomReplay6447 : Numerics.SpanFeatureBounds (atomOwner ⟨6447,by decide⟩) (atomSpan ⟨6447,by decide⟩) (atomLeft ⟨6447,by decide⟩) (atomRight ⟨6447,by decide⟩) := by
  have hs : atomSpan ⟨6447,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6447,by decide⟩ = (⟨29555048573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6447,by decide⟩ = (⟨92360909,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6447_0_0j0
  · exact n6447_0_0j1
  · exact n6447_0_0j2
  · exact n6447_0_0j3
  · exact n6447_0_0j4
  · exact n6447_0_0j5
  · exact n6447_0_0j6
  · exact n6447_0_0j7
  · exact n6447_0_0j8
  · exact n6447_0_0j9
  · exact n6447_0_0j10
private theorem n6448_0_0j0 : SpanFeatureComponent (atomOwner ⟨6448,by decide⟩) 130 (⟨92360909,141557760,by decide,by decide⟩ : ℚ) (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6448_0_0v (by simp) n6448_0_0t0
private theorem n6448_0_0j1 : SpanFeatureComponent (atomOwner ⟨6448,by decide⟩) 130 (⟨92360909,141557760,by decide,by decide⟩ : ℚ) (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6448_0_0v (by simp) n6448_0_0t1
private theorem n6448_0_0j2 : SpanFeatureComponent (atomOwner ⟨6448,by decide⟩) 130 (⟨92360909,141557760,by decide,by decide⟩ : ℚ) (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6448_0_0v (by simp) n6448_0_0t2
private theorem n6448_0_0j3 : SpanFeatureComponent (atomOwner ⟨6448,by decide⟩) 130 (⟨92360909,141557760,by decide,by decide⟩ : ℚ) (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6448_0_0v (by simp) n6448_0_0t3
private theorem n6448_0_0j5 : SpanFeatureComponent (atomOwner ⟨6448,by decide⟩) 130 (⟨92360909,141557760,by decide,by decide⟩ : ℚ) (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6448_0_0v (by simp) n6448_0_0t5
private theorem n6448_0_0j6 : SpanFeatureComponent (atomOwner ⟨6448,by decide⟩) 130 (⟨92360909,141557760,by decide,by decide⟩ : ℚ) (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6448_0_0v (fun _ => activeSpan130) n6448_0_0t6
private theorem n6448_0_0j7 : SpanFeatureComponent (atomOwner ⟨6448,by decide⟩) 130 (⟨92360909,141557760,by decide,by decide⟩ : ℚ) (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6448_0_0v (by simp) n6448_0_0t7
private theorem n6448_0_0j8 : SpanFeatureComponent (atomOwner ⟨6448,by decide⟩) 130 (⟨92360909,141557760,by decide,by decide⟩ : ℚ) (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6448_0_0v (by simp) n6448_0_0t8
private theorem n6448_0_0j9 : SpanFeatureComponent (atomOwner ⟨6448,by decide⟩) 130 (⟨92360909,141557760,by decide,by decide⟩ : ℚ) (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6448_0_0v (by simp) n6448_0_0t9
private theorem n6448_0_0j4 : SpanFeatureComponent (atomOwner ⟨6448,by decide⟩) 130 (⟨92360909,141557760,by decide,by decide⟩ : ℚ) (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6448_valid endpointValue6449_valid endpointPass6448_4
private theorem n6448_0_0j10 : SpanFeatureComponent (atomOwner ⟨6448,by decide⟩) 130 (⟨92360909,141557760,by decide,by decide⟩ : ℚ) (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6448_valid endpointValue6449_valid endpointPass6448_10
theorem atomReplay6448 : Numerics.SpanFeatureBounds (atomOwner ⟨6448,by decide⟩) (atomSpan ⟨6448,by decide⟩) (atomLeft ⟨6448,by decide⟩) (atomRight ⟨6448,by decide⟩) := by
  have hs : atomSpan ⟨6448,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6448,by decide⟩ = (⟨92360909,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6448,by decide⟩ = (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6448_0_0j0
  · exact n6448_0_0j1
  · exact n6448_0_0j2
  · exact n6448_0_0j3
  · exact n6448_0_0j4
  · exact n6448_0_0j5
  · exact n6448_0_0j6
  · exact n6448_0_0j7
  · exact n6448_0_0j8
  · exact n6448_0_0j9
  · exact n6448_0_0j10
private theorem n6449_0_0j0 : SpanFeatureComponent (atomOwner ⟨6449,by decide⟩) 130 (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6449_0_0v (by simp) n6449_0_0t0
private theorem n6449_0_0j1 : SpanFeatureComponent (atomOwner ⟨6449,by decide⟩) 130 (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6449_0_0v (by simp) n6449_0_0t1
private theorem n6449_0_0j2 : SpanFeatureComponent (atomOwner ⟨6449,by decide⟩) 130 (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6449_0_0v (by simp) n6449_0_0t2
private theorem n6449_0_0j3 : SpanFeatureComponent (atomOwner ⟨6449,by decide⟩) 130 (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6449_0_0v (by simp) n6449_0_0t3
private theorem n6449_0_0j5 : SpanFeatureComponent (atomOwner ⟨6449,by decide⟩) 130 (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6449_0_0v (by simp) n6449_0_0t5
private theorem n6449_0_0j6 : SpanFeatureComponent (atomOwner ⟨6449,by decide⟩) 130 (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6449_0_0v (fun _ => activeSpan130) n6449_0_0t6
private theorem n6449_0_0j7 : SpanFeatureComponent (atomOwner ⟨6449,by decide⟩) 130 (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6449_0_0v (by simp) n6449_0_0t7
private theorem n6449_0_0j8 : SpanFeatureComponent (atomOwner ⟨6449,by decide⟩) 130 (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6449_0_0v (by simp) n6449_0_0t8
private theorem n6449_0_0j9 : SpanFeatureComponent (atomOwner ⟨6449,by decide⟩) 130 (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6449_0_0v (by simp) n6449_0_0t9
private theorem n6449_0_0j4 : SpanFeatureComponent (atomOwner ⟨6449,by decide⟩) 130 (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6449_valid endpointValue6450_valid endpointPass6449_4
private theorem n6449_0_0j10 : SpanFeatureComponent (atomOwner ⟨6449,by decide⟩) 130 (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6449_valid endpointValue6450_valid endpointPass6449_10
theorem atomReplay6449 : Numerics.SpanFeatureBounds (atomOwner ⟨6449,by decide⟩) (atomSpan ⟨6449,by decide⟩) (atomLeft ⟨6449,by decide⟩) (atomRight ⟨6449,by decide⟩) := by
  have hs : atomSpan ⟨6449,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6449,by decide⟩ = (⟨1094664193,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6449,by decide⟩ = (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6449_0_0j0
  · exact n6449_0_0j1
  · exact n6449_0_0j2
  · exact n6449_0_0j3
  · exact n6449_0_0j4
  · exact n6449_0_0j5
  · exact n6449_0_0j6
  · exact n6449_0_0j7
  · exact n6449_0_0j8
  · exact n6449_0_0j9
  · exact n6449_0_0j10
private theorem n6450_0_0j0 : SpanFeatureComponent (atomOwner ⟨6450,by decide⟩) 130 (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6450_0_0v (by simp) n6450_0_0t0
private theorem n6450_0_0j1 : SpanFeatureComponent (atomOwner ⟨6450,by decide⟩) 130 (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6450_0_0v (by simp) n6450_0_0t1
private theorem n6450_0_0j2 : SpanFeatureComponent (atomOwner ⟨6450,by decide⟩) 130 (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6450_0_0v (by simp) n6450_0_0t2
private theorem n6450_0_0j3 : SpanFeatureComponent (atomOwner ⟨6450,by decide⟩) 130 (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6450_0_0v (by simp) n6450_0_0t3
private theorem n6450_0_0j5 : SpanFeatureComponent (atomOwner ⟨6450,by decide⟩) 130 (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6450_0_0v (by simp) n6450_0_0t5
private theorem n6450_0_0j6 : SpanFeatureComponent (atomOwner ⟨6450,by decide⟩) 130 (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6450_0_0v (fun _ => activeSpan130) n6450_0_0t6
private theorem n6450_0_0j7 : SpanFeatureComponent (atomOwner ⟨6450,by decide⟩) 130 (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6450_0_0v (by simp) n6450_0_0t7
private theorem n6450_0_0j8 : SpanFeatureComponent (atomOwner ⟨6450,by decide⟩) 130 (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6450_0_0v (by simp) n6450_0_0t8
private theorem n6450_0_0j9 : SpanFeatureComponent (atomOwner ⟨6450,by decide⟩) 130 (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6450_0_0v (by simp) n6450_0_0t9
private theorem n6450_0_0j4 : SpanFeatureComponent (atomOwner ⟨6450,by decide⟩) 130 (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6450_valid endpointValue6451_valid endpointPass6450_4
private theorem n6450_0_0j10 : SpanFeatureComponent (atomOwner ⟨6450,by decide⟩) 130 (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6450_valid endpointValue6451_valid endpointPass6450_10
theorem atomReplay6450 : Numerics.SpanFeatureBounds (atomOwner ⟨6450,by decide⟩) (atomSpan ⟨6450,by decide⟩) (atomLeft ⟨6450,by decide⟩) (atomRight ⟨6450,by decide⟩) := by
  have hs : atomSpan ⟨6450,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6450,by decide⟩ = (⟨738909389,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6450,by decide⟩ = (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6450_0_0j0
  · exact n6450_0_0j1
  · exact n6450_0_0j2
  · exact n6450_0_0j3
  · exact n6450_0_0j4
  · exact n6450_0_0j5
  · exact n6450_0_0j6
  · exact n6450_0_0j7
  · exact n6450_0_0j8
  · exact n6450_0_0j9
  · exact n6450_0_0j10
private theorem n6451_0_0j0 : SpanFeatureComponent (atomOwner ⟨6451,by decide⟩) 130 (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) (⟨261,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6451_0_0v (by simp) n6451_0_0t0
private theorem n6451_0_0j1 : SpanFeatureComponent (atomOwner ⟨6451,by decide⟩) 130 (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) (⟨261,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6451_0_0v (by simp) n6451_0_0t1
private theorem n6451_0_0j2 : SpanFeatureComponent (atomOwner ⟨6451,by decide⟩) 130 (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) (⟨261,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6451_0_0v (by simp) n6451_0_0t2
private theorem n6451_0_0j3 : SpanFeatureComponent (atomOwner ⟨6451,by decide⟩) 130 (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) (⟨261,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6451_0_0v (by simp) n6451_0_0t3
private theorem n6451_0_0j5 : SpanFeatureComponent (atomOwner ⟨6451,by decide⟩) 130 (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) (⟨261,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6451_0_0v (by simp) n6451_0_0t5
private theorem n6451_0_0j6 : SpanFeatureComponent (atomOwner ⟨6451,by decide⟩) 130 (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) (⟨261,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6451_0_0v (fun _ => activeSpan130) n6451_0_0t6
private theorem n6451_0_0j7 : SpanFeatureComponent (atomOwner ⟨6451,by decide⟩) 130 (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) (⟨261,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6451_0_0v (by simp) n6451_0_0t7
private theorem n6451_0_0j8 : SpanFeatureComponent (atomOwner ⟨6451,by decide⟩) 130 (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) (⟨261,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6451_0_0v (by simp) n6451_0_0t8
private theorem n6451_0_0j9 : SpanFeatureComponent (atomOwner ⟨6451,by decide⟩) 130 (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) (⟨261,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6451_0_0v (by simp) n6451_0_0t9
private theorem n6451_0_0j4 : SpanFeatureComponent (atomOwner ⟨6451,by decide⟩) 130 (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) (⟨261,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6451_valid endpointValue6452_valid endpointPass6451_4
private theorem n6451_0_0j10 : SpanFeatureComponent (atomOwner ⟨6451,by decide⟩) 130 (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) (⟨261,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6451_valid endpointValue6452_valid endpointPass6451_10
theorem atomReplay6451 : Numerics.SpanFeatureBounds (atomOwner ⟨6451,by decide⟩) (atomSpan ⟨6451,by decide⟩) (atomLeft ⟨6451,by decide⟩) (atomRight ⟨6451,by decide⟩) := by
  have hs : atomSpan ⟨6451,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6451,by decide⟩ = (⟨29556817921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6451,by decide⟩ = (⟨261,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6451_0_0j0
  · exact n6451_0_0j1
  · exact n6451_0_0j2
  · exact n6451_0_0j3
  · exact n6451_0_0j4
  · exact n6451_0_0j5
  · exact n6451_0_0j6
  · exact n6451_0_0j7
  · exact n6451_0_0j8
  · exact n6451_0_0j9
  · exact n6451_0_0j10
private theorem n6452_0_0j0 : SpanFeatureComponent (atomOwner ⟨6452,by decide⟩) 130 (⟨261,400,by decide,by decide⟩ : ℚ) (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6452_0_0v (by simp) n6452_0_0t0
private theorem n6452_0_0j1 : SpanFeatureComponent (atomOwner ⟨6452,by decide⟩) 130 (⟨261,400,by decide,by decide⟩ : ℚ) (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6452_0_0v (by simp) n6452_0_0t1
private theorem n6452_0_0j2 : SpanFeatureComponent (atomOwner ⟨6452,by decide⟩) 130 (⟨261,400,by decide,by decide⟩ : ℚ) (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6452_0_0v (by simp) n6452_0_0t2
private theorem n6452_0_0j3 : SpanFeatureComponent (atomOwner ⟨6452,by decide⟩) 130 (⟨261,400,by decide,by decide⟩ : ℚ) (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6452_0_0v (by simp) n6452_0_0t3
private theorem n6452_0_0j5 : SpanFeatureComponent (atomOwner ⟨6452,by decide⟩) 130 (⟨261,400,by decide,by decide⟩ : ℚ) (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6452_0_0v (by simp) n6452_0_0t5
private theorem n6452_0_0j6 : SpanFeatureComponent (atomOwner ⟨6452,by decide⟩) 130 (⟨261,400,by decide,by decide⟩ : ℚ) (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6452_0_0v (fun _ => activeSpan130) n6452_0_0t6
private theorem n6452_0_0j7 : SpanFeatureComponent (atomOwner ⟨6452,by decide⟩) 130 (⟨261,400,by decide,by decide⟩ : ℚ) (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6452_0_0v (by simp) n6452_0_0t7
private theorem n6452_0_0j8 : SpanFeatureComponent (atomOwner ⟨6452,by decide⟩) 130 (⟨261,400,by decide,by decide⟩ : ℚ) (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6452_0_0v (by simp) n6452_0_0t8
private theorem n6452_0_0j9 : SpanFeatureComponent (atomOwner ⟨6452,by decide⟩) 130 (⟨261,400,by decide,by decide⟩ : ℚ) (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6452_0_0v (by simp) n6452_0_0t9
private theorem n6452_0_0j4 : SpanFeatureComponent (atomOwner ⟨6452,by decide⟩) 130 (⟨261,400,by decide,by decide⟩ : ℚ) (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6452_valid endpointValue6453_valid endpointPass6452_4
private theorem n6452_0_0j10 : SpanFeatureComponent (atomOwner ⟨6452,by decide⟩) 130 (⟨261,400,by decide,by decide⟩ : ℚ) (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6452_valid endpointValue6453_valid endpointPass6452_10
theorem atomReplay6452 : Numerics.SpanFeatureBounds (atomOwner ⟨6452,by decide⟩) (atomSpan ⟨6452,by decide⟩) (atomLeft ⟨6452,by decide⟩) (atomRight ⟨6452,by decide⟩) := by
  have hs : atomSpan ⟨6452,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6452,by decide⟩ = (⟨261,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6452,by decide⟩ = (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6452_0_0j0
  · exact n6452_0_0j1
  · exact n6452_0_0j2
  · exact n6452_0_0j3
  · exact n6452_0_0j4
  · exact n6452_0_0j5
  · exact n6452_0_0j6
  · exact n6452_0_0j7
  · exact n6452_0_0j8
  · exact n6452_0_0j9
  · exact n6452_0_0j10
private theorem n6453_0_0j0 : SpanFeatureComponent (atomOwner ⟨6453,by decide⟩) 130 (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6453_0_0v (by simp) n6453_0_0t0
private theorem n6453_0_0j1 : SpanFeatureComponent (atomOwner ⟨6453,by decide⟩) 130 (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6453_0_0v (by simp) n6453_0_0t1
private theorem n6453_0_0j2 : SpanFeatureComponent (atomOwner ⟨6453,by decide⟩) 130 (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6453_0_0v (by simp) n6453_0_0t2
private theorem n6453_0_0j3 : SpanFeatureComponent (atomOwner ⟨6453,by decide⟩) 130 (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6453_0_0v (by simp) n6453_0_0t3
private theorem n6453_0_0j5 : SpanFeatureComponent (atomOwner ⟨6453,by decide⟩) 130 (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6453_0_0v (by simp) n6453_0_0t5
private theorem n6453_0_0j6 : SpanFeatureComponent (atomOwner ⟨6453,by decide⟩) 130 (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6453_0_0v (fun _ => activeSpan130) n6453_0_0t6
private theorem n6453_0_0j7 : SpanFeatureComponent (atomOwner ⟨6453,by decide⟩) 130 (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6453_0_0v (by simp) n6453_0_0t7
private theorem n6453_0_0j8 : SpanFeatureComponent (atomOwner ⟨6453,by decide⟩) 130 (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6453_0_0v (by simp) n6453_0_0t8
private theorem n6453_0_0j9 : SpanFeatureComponent (atomOwner ⟨6453,by decide⟩) 130 (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6453_0_0v (by simp) n6453_0_0t9
private theorem n6453_0_0j4 : SpanFeatureComponent (atomOwner ⟨6453,by decide⟩) 130 (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6453_valid endpointValue6454_valid endpointPass6453_4
private theorem n6453_0_0j10 : SpanFeatureComponent (atomOwner ⟨6453,by decide⟩) 130 (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6453_valid endpointValue6454_valid endpointPass6453_10
theorem atomReplay6453 : Numerics.SpanFeatureBounds (atomOwner ⟨6453,by decide⟩) (atomSpan ⟨6453,by decide⟩) (atomLeft ⟨6453,by decide⟩) (atomRight ⟨6453,by decide⟩) := by
  have hs : atomSpan ⟨6453,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6453,by decide⟩ = (⟨5911540531,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6453,by decide⟩ = (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6453_0_0j0
  · exact n6453_0_0j1
  · exact n6453_0_0j2
  · exact n6453_0_0j3
  · exact n6453_0_0j4
  · exact n6453_0_0j5
  · exact n6453_0_0j6
  · exact n6453_0_0j7
  · exact n6453_0_0j8
  · exact n6453_0_0j9
  · exact n6453_0_0j10
private theorem n6454_0_0j0 : SpanFeatureComponent (atomOwner ⟨6454,by decide⟩) 130 (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) (⟨218952499,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6454_0_0v (by simp) n6454_0_0t0
private theorem n6454_0_0j1 : SpanFeatureComponent (atomOwner ⟨6454,by decide⟩) 130 (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) (⟨218952499,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6454_0_0v (by simp) n6454_0_0t1
private theorem n6454_0_0j2 : SpanFeatureComponent (atomOwner ⟨6454,by decide⟩) 130 (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) (⟨218952499,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6454_0_0v (by simp) n6454_0_0t2
private theorem n6454_0_0j3 : SpanFeatureComponent (atomOwner ⟨6454,by decide⟩) 130 (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) (⟨218952499,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6454_0_0v (by simp) n6454_0_0t3
private theorem n6454_0_0j5 : SpanFeatureComponent (atomOwner ⟨6454,by decide⟩) 130 (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) (⟨218952499,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6454_0_0v (by simp) n6454_0_0t5
private theorem n6454_0_0j6 : SpanFeatureComponent (atomOwner ⟨6454,by decide⟩) 130 (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) (⟨218952499,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6454_0_0v (fun _ => activeSpan130) n6454_0_0t6
private theorem n6454_0_0j7 : SpanFeatureComponent (atomOwner ⟨6454,by decide⟩) 130 (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) (⟨218952499,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6454_0_0v (by simp) n6454_0_0t7
private theorem n6454_0_0j8 : SpanFeatureComponent (atomOwner ⟨6454,by decide⟩) 130 (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) (⟨218952499,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6454_0_0v (by simp) n6454_0_0t8
private theorem n6454_0_0j9 : SpanFeatureComponent (atomOwner ⟨6454,by decide⟩) 130 (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) (⟨218952499,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6454_0_0v (by simp) n6454_0_0t9
private theorem n6454_0_0j4 : SpanFeatureComponent (atomOwner ⟨6454,by decide⟩) 130 (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) (⟨218952499,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6454_valid endpointValue6455_valid endpointPass6454_4
private theorem n6454_0_0j10 : SpanFeatureComponent (atomOwner ⟨6454,by decide⟩) 130 (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) (⟨218952499,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6454_valid endpointValue6455_valid endpointPass6454_10
theorem atomReplay6454 : Numerics.SpanFeatureBounds (atomOwner ⟨6454,by decide⟩) (atomSpan ⟨6454,by decide⟩) (atomLeft ⟨6454,by decide⟩) (atomRight ⟨6454,by decide⟩) := by
  have hs : atomSpan ⟨6454,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6454,by decide⟩ = (⟨3694768127,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6454,by decide⟩ = (⟨218952499,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6454_0_0j0
  · exact n6454_0_0j1
  · exact n6454_0_0j2
  · exact n6454_0_0j3
  · exact n6454_0_0j4
  · exact n6454_0_0j5
  · exact n6454_0_0j6
  · exact n6454_0_0j7
  · exact n6454_0_0j8
  · exact n6454_0_0j9
  · exact n6454_0_0j10
private theorem n6455_0_0j0 : SpanFeatureComponent (atomOwner ⟨6455,by decide⟩) 130 (⟨218952499,335544320,by decide,by decide⟩ : ℚ) (⟨461859839,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6455_0_0v (by simp) n6455_0_0t0
private theorem n6455_0_0j1 : SpanFeatureComponent (atomOwner ⟨6455,by decide⟩) 130 (⟨218952499,335544320,by decide,by decide⟩ : ℚ) (⟨461859839,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6455_0_0v (by simp) n6455_0_0t1
private theorem n6455_0_0j2 : SpanFeatureComponent (atomOwner ⟨6455,by decide⟩) 130 (⟨218952499,335544320,by decide,by decide⟩ : ℚ) (⟨461859839,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6455_0_0v (by simp) n6455_0_0t2
private theorem n6455_0_0j3 : SpanFeatureComponent (atomOwner ⟨6455,by decide⟩) 130 (⟨218952499,335544320,by decide,by decide⟩ : ℚ) (⟨461859839,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6455_0_0v (by simp) n6455_0_0t3
private theorem n6455_0_0j5 : SpanFeatureComponent (atomOwner ⟨6455,by decide⟩) 130 (⟨218952499,335544320,by decide,by decide⟩ : ℚ) (⟨461859839,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6455_0_0v (by simp) n6455_0_0t5
private theorem n6455_0_0j6 : SpanFeatureComponent (atomOwner ⟨6455,by decide⟩) 130 (⟨218952499,335544320,by decide,by decide⟩ : ℚ) (⟨461859839,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6455_0_0v (fun _ => activeSpan130) n6455_0_0t6
private theorem n6455_0_0j7 : SpanFeatureComponent (atomOwner ⟨6455,by decide⟩) 130 (⟨218952499,335544320,by decide,by decide⟩ : ℚ) (⟨461859839,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6455_0_0v (by simp) n6455_0_0t7
private theorem n6455_0_0j8 : SpanFeatureComponent (atomOwner ⟨6455,by decide⟩) 130 (⟨218952499,335544320,by decide,by decide⟩ : ℚ) (⟨461859839,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6455_0_0v (by simp) n6455_0_0t8
private theorem n6455_0_0j9 : SpanFeatureComponent (atomOwner ⟨6455,by decide⟩) 130 (⟨218952499,335544320,by decide,by decide⟩ : ℚ) (⟨461859839,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6455_0_0v (by simp) n6455_0_0t9
private theorem n6455_0_0j4 : SpanFeatureComponent (atomOwner ⟨6455,by decide⟩) 130 (⟨218952499,335544320,by decide,by decide⟩ : ℚ) (⟨461859839,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6455_valid endpointValue6456_valid endpointPass6455_4
private theorem n6455_0_0j10 : SpanFeatureComponent (atomOwner ⟨6455,by decide⟩) 130 (⟨218952499,335544320,by decide,by decide⟩ : ℚ) (⟨461859839,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6455_valid endpointValue6456_valid endpointPass6455_10
theorem atomReplay6455 : Numerics.SpanFeatureBounds (atomOwner ⟨6455,by decide⟩) (atomSpan ⟨6455,by decide⟩) (atomLeft ⟨6455,by decide⟩) (atomRight ⟨6455,by decide⟩) := by
  have hs : atomSpan ⟨6455,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6455,by decide⟩ = (⟨218952499,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6455,by decide⟩ = (⟨461859839,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6455_0_0j0
  · exact n6455_0_0j1
  · exact n6455_0_0j2
  · exact n6455_0_0j3
  · exact n6455_0_0j4
  · exact n6455_0_0j5
  · exact n6455_0_0j6
  · exact n6455_0_0j7
  · exact n6455_0_0j8
  · exact n6455_0_0j9
  · exact n6455_0_0j10
private theorem n6456_0_0j0 : SpanFeatureComponent (atomOwner ⟨6456,by decide⟩) 130 (⟨461859839,707788800,by decide,by decide⟩ : ℚ) (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6456_0_0v (by simp) n6456_0_0t0
private theorem n6456_0_0j1 : SpanFeatureComponent (atomOwner ⟨6456,by decide⟩) 130 (⟨461859839,707788800,by decide,by decide⟩ : ℚ) (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6456_0_0v (by simp) n6456_0_0t1
private theorem n6456_0_0j2 : SpanFeatureComponent (atomOwner ⟨6456,by decide⟩) 130 (⟨461859839,707788800,by decide,by decide⟩ : ℚ) (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6456_0_0v (by simp) n6456_0_0t2
private theorem n6456_0_0j3 : SpanFeatureComponent (atomOwner ⟨6456,by decide⟩) 130 (⟨461859839,707788800,by decide,by decide⟩ : ℚ) (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6456_0_0v (by simp) n6456_0_0t3
private theorem n6456_0_0j5 : SpanFeatureComponent (atomOwner ⟨6456,by decide⟩) 130 (⟨461859839,707788800,by decide,by decide⟩ : ℚ) (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6456_0_0v (by simp) n6456_0_0t5
private theorem n6456_0_0j6 : SpanFeatureComponent (atomOwner ⟨6456,by decide⟩) 130 (⟨461859839,707788800,by decide,by decide⟩ : ℚ) (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6456_0_0v (fun _ => activeSpan130) n6456_0_0t6
private theorem n6456_0_0j7 : SpanFeatureComponent (atomOwner ⟨6456,by decide⟩) 130 (⟨461859839,707788800,by decide,by decide⟩ : ℚ) (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6456_0_0v (by simp) n6456_0_0t7
private theorem n6456_0_0j8 : SpanFeatureComponent (atomOwner ⟨6456,by decide⟩) 130 (⟨461859839,707788800,by decide,by decide⟩ : ℚ) (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6456_0_0v (by simp) n6456_0_0t8
private theorem n6456_0_0j9 : SpanFeatureComponent (atomOwner ⟨6456,by decide⟩) 130 (⟨461859839,707788800,by decide,by decide⟩ : ℚ) (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6456_0_0v (by simp) n6456_0_0t9
private theorem n6456_0_0j4 : SpanFeatureComponent (atomOwner ⟨6456,by decide⟩) 130 (⟨461859839,707788800,by decide,by decide⟩ : ℚ) (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6456_valid endpointValue6457_valid endpointPass6456_4
private theorem n6456_0_0j10 : SpanFeatureComponent (atomOwner ⟨6456,by decide⟩) 130 (⟨461859839,707788800,by decide,by decide⟩ : ℚ) (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6456_valid endpointValue6457_valid endpointPass6456_10
theorem atomReplay6456 : Numerics.SpanFeatureBounds (atomOwner ⟨6456,by decide⟩) (atomSpan ⟨6456,by decide⟩) (atomLeft ⟨6456,by decide⟩) (atomRight ⟨6456,by decide⟩) := by
  have hs : atomSpan ⟨6456,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6456,by decide⟩ = (⟨461859839,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6456,by decide⟩ = (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6456_0_0j0
  · exact n6456_0_0j1
  · exact n6456_0_0j2
  · exact n6456_0_0j3
  · exact n6456_0_0j4
  · exact n6456_0_0j5
  · exact n6456_0_0j6
  · exact n6456_0_0j7
  · exact n6456_0_0j8
  · exact n6456_0_0j9
  · exact n6456_0_0j10
private theorem n6457_0_0j0 : SpanFeatureComponent (atomOwner ⟨6457,by decide⟩) 130 (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) (⟨27370291,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6457_0_0v (by simp) n6457_0_0t0
private theorem n6457_0_0j1 : SpanFeatureComponent (atomOwner ⟨6457,by decide⟩) 130 (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) (⟨27370291,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6457_0_0v (by simp) n6457_0_0t1
private theorem n6457_0_0j2 : SpanFeatureComponent (atomOwner ⟨6457,by decide⟩) 130 (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) (⟨27370291,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6457_0_0v (by simp) n6457_0_0t2
private theorem n6457_0_0j3 : SpanFeatureComponent (atomOwner ⟨6457,by decide⟩) 130 (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) (⟨27370291,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6457_0_0v (by simp) n6457_0_0t3
private theorem n6457_0_0j5 : SpanFeatureComponent (atomOwner ⟨6457,by decide⟩) 130 (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) (⟨27370291,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6457_0_0v (by simp) n6457_0_0t5
private theorem n6457_0_0j6 : SpanFeatureComponent (atomOwner ⟨6457,by decide⟩) 130 (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) (⟨27370291,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6457_0_0v (fun _ => activeSpan130) n6457_0_0t6
private theorem n6457_0_0j7 : SpanFeatureComponent (atomOwner ⟨6457,by decide⟩) 130 (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) (⟨27370291,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6457_0_0v (by simp) n6457_0_0t7
private theorem n6457_0_0j8 : SpanFeatureComponent (atomOwner ⟨6457,by decide⟩) 130 (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) (⟨27370291,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6457_0_0v (by simp) n6457_0_0t8
private theorem n6457_0_0j9 : SpanFeatureComponent (atomOwner ⟨6457,by decide⟩) 130 (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) (⟨27370291,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6457_0_0v (by simp) n6457_0_0t9
private theorem n6457_0_0j4 : SpanFeatureComponent (atomOwner ⟨6457,by decide⟩) 130 (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) (⟨27370291,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6457_valid endpointValue6458_valid endpointPass6457_4
private theorem n6457_0_0j10 : SpanFeatureComponent (atomOwner ⟨6457,by decide⟩) 130 (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) (⟨27370291,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6457_valid endpointValue6458_valid endpointPass6457_10
theorem atomReplay6457 : Numerics.SpanFeatureBounds (atomOwner ⟨6457,by decide⟩) (atomSpan ⟨6457,by decide⟩) (atomLeft ⟨6457,by decide⟩) (atomRight ⟨6457,by decide⟩) := by
  have hs : atomSpan ⟨6457,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6457,by decide⟩ = (⟨29559472003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6457,by decide⟩ = (⟨27370291,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6457_0_0j0
  · exact n6457_0_0j1
  · exact n6457_0_0j2
  · exact n6457_0_0j3
  · exact n6457_0_0j4
  · exact n6457_0_0j5
  · exact n6457_0_0j6
  · exact n6457_0_0j7
  · exact n6457_0_0j8
  · exact n6457_0_0j9
  · exact n6457_0_0j10
private theorem n6458_0_0j0 : SpanFeatureComponent (atomOwner ⟨6458,by decide⟩) 130 (⟨27370291,41943040,by decide,by decide⟩ : ℚ) (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6458_0_0v (by simp) n6458_0_0t0
private theorem n6458_0_0j1 : SpanFeatureComponent (atomOwner ⟨6458,by decide⟩) 130 (⟨27370291,41943040,by decide,by decide⟩ : ℚ) (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6458_0_0v (by simp) n6458_0_0t1
private theorem n6458_0_0j2 : SpanFeatureComponent (atomOwner ⟨6458,by decide⟩) 130 (⟨27370291,41943040,by decide,by decide⟩ : ℚ) (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6458_0_0v (by simp) n6458_0_0t2
private theorem n6458_0_0j3 : SpanFeatureComponent (atomOwner ⟨6458,by decide⟩) 130 (⟨27370291,41943040,by decide,by decide⟩ : ℚ) (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6458_0_0v (by simp) n6458_0_0t3
private theorem n6458_0_0j5 : SpanFeatureComponent (atomOwner ⟨6458,by decide⟩) 130 (⟨27370291,41943040,by decide,by decide⟩ : ℚ) (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6458_0_0v (by simp) n6458_0_0t5
private theorem n6458_0_0j6 : SpanFeatureComponent (atomOwner ⟨6458,by decide⟩) 130 (⟨27370291,41943040,by decide,by decide⟩ : ℚ) (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6458_0_0v (fun _ => activeSpan130) n6458_0_0t6
private theorem n6458_0_0j7 : SpanFeatureComponent (atomOwner ⟨6458,by decide⟩) 130 (⟨27370291,41943040,by decide,by decide⟩ : ℚ) (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6458_0_0v (by simp) n6458_0_0t7
private theorem n6458_0_0j8 : SpanFeatureComponent (atomOwner ⟨6458,by decide⟩) 130 (⟨27370291,41943040,by decide,by decide⟩ : ℚ) (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6458_0_0v (by simp) n6458_0_0t8
private theorem n6458_0_0j9 : SpanFeatureComponent (atomOwner ⟨6458,by decide⟩) 130 (⟨27370291,41943040,by decide,by decide⟩ : ℚ) (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6458_0_0v (by simp) n6458_0_0t9
private theorem n6458_0_0j4 : SpanFeatureComponent (atomOwner ⟨6458,by decide⟩) 130 (⟨27370291,41943040,by decide,by decide⟩ : ℚ) (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6458_valid endpointValue6459_valid endpointPass6458_4
private theorem n6458_0_0j10 : SpanFeatureComponent (atomOwner ⟨6458,by decide⟩) 130 (⟨27370291,41943040,by decide,by decide⟩ : ℚ) (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6458_valid endpointValue6459_valid endpointPass6458_10
theorem atomReplay6458 : Numerics.SpanFeatureBounds (atomOwner ⟨6458,by decide⟩) (atomSpan ⟨6458,by decide⟩) (atomLeft ⟨6458,by decide⟩) (atomRight ⟨6458,by decide⟩) := by
  have hs : atomSpan ⟨6458,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6458,by decide⟩ = (⟨27370291,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6458,by decide⟩ = (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6458_0_0j0
  · exact n6458_0_0j1
  · exact n6458_0_0j2
  · exact n6458_0_0j3
  · exact n6458_0_0j4
  · exact n6458_0_0j5
  · exact n6458_0_0j6
  · exact n6458_0_0j7
  · exact n6458_0_0j8
  · exact n6458_0_0j9
  · exact n6458_0_0j10
private theorem n6459_0_0j0 : SpanFeatureComponent (atomOwner ⟨6459,by decide⟩) 130 (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) (⟨11547187,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6459_0_0v (by simp) n6459_0_0t0
private theorem n6459_0_0j1 : SpanFeatureComponent (atomOwner ⟨6459,by decide⟩) 130 (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) (⟨11547187,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6459_0_0v (by simp) n6459_0_0t1
private theorem n6459_0_0j2 : SpanFeatureComponent (atomOwner ⟨6459,by decide⟩) 130 (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) (⟨11547187,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6459_0_0v (by simp) n6459_0_0t2
private theorem n6459_0_0j3 : SpanFeatureComponent (atomOwner ⟨6459,by decide⟩) 130 (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) (⟨11547187,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6459_0_0v (by simp) n6459_0_0t3
private theorem n6459_0_0j5 : SpanFeatureComponent (atomOwner ⟨6459,by decide⟩) 130 (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) (⟨11547187,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6459_0_0v (by simp) n6459_0_0t5
private theorem n6459_0_0j6 : SpanFeatureComponent (atomOwner ⟨6459,by decide⟩) 130 (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) (⟨11547187,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6459_0_0v (fun _ => activeSpan130) n6459_0_0t6
private theorem n6459_0_0j7 : SpanFeatureComponent (atomOwner ⟨6459,by decide⟩) 130 (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) (⟨11547187,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6459_0_0v (by simp) n6459_0_0t7
private theorem n6459_0_0j8 : SpanFeatureComponent (atomOwner ⟨6459,by decide⟩) 130 (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) (⟨11547187,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6459_0_0v (by simp) n6459_0_0t8
private theorem n6459_0_0j9 : SpanFeatureComponent (atomOwner ⟨6459,by decide⟩) 130 (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) (⟨11547187,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6459_0_0v (by simp) n6459_0_0t9
private theorem n6459_0_0j4 : SpanFeatureComponent (atomOwner ⟨6459,by decide⟩) 130 (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) (⟨11547187,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6459_valid endpointValue6460_valid endpointPass6459_4
private theorem n6459_0_0j10 : SpanFeatureComponent (atomOwner ⟨6459,by decide⟩) 130 (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) (⟨11547187,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6459_valid endpointValue6460_valid endpointPass6459_10
theorem atomReplay6459 : Numerics.SpanFeatureBounds (atomOwner ⟨6459,by decide⟩) (atomSpan ⟨6459,by decide⟩) (atomLeft ⟨6459,by decide⟩) (atomRight ⟨6459,by decide⟩) := by
  have hs : atomSpan ⟨6459,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6459,by decide⟩ = (⟨29560356521,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6459,by decide⟩ = (⟨11547187,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6459_0_0j0
  · exact n6459_0_0j1
  · exact n6459_0_0j2
  · exact n6459_0_0j3
  · exact n6459_0_0j4
  · exact n6459_0_0j5
  · exact n6459_0_0j6
  · exact n6459_0_0j7
  · exact n6459_0_0j8
  · exact n6459_0_0j9
  · exact n6459_0_0j10
private theorem n6460_0_0j0 : SpanFeatureComponent (atomOwner ⟨6460,by decide⟩) 130 (⟨11547187,17694720,by decide,by decide⟩ : ℚ) (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6460_0_0v (by simp) n6460_0_0t0
private theorem n6460_0_0j1 : SpanFeatureComponent (atomOwner ⟨6460,by decide⟩) 130 (⟨11547187,17694720,by decide,by decide⟩ : ℚ) (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6460_0_0v (by simp) n6460_0_0t1
private theorem n6460_0_0j2 : SpanFeatureComponent (atomOwner ⟨6460,by decide⟩) 130 (⟨11547187,17694720,by decide,by decide⟩ : ℚ) (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6460_0_0v (by simp) n6460_0_0t2
private theorem n6460_0_0j3 : SpanFeatureComponent (atomOwner ⟨6460,by decide⟩) 130 (⟨11547187,17694720,by decide,by decide⟩ : ℚ) (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6460_0_0v (by simp) n6460_0_0t3
private theorem n6460_0_0j5 : SpanFeatureComponent (atomOwner ⟨6460,by decide⟩) 130 (⟨11547187,17694720,by decide,by decide⟩ : ℚ) (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6460_0_0v (by simp) n6460_0_0t5
private theorem n6460_0_0j6 : SpanFeatureComponent (atomOwner ⟨6460,by decide⟩) 130 (⟨11547187,17694720,by decide,by decide⟩ : ℚ) (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6460_0_0v (fun _ => activeSpan130) n6460_0_0t6
private theorem n6460_0_0j7 : SpanFeatureComponent (atomOwner ⟨6460,by decide⟩) 130 (⟨11547187,17694720,by decide,by decide⟩ : ℚ) (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6460_0_0v (by simp) n6460_0_0t7
private theorem n6460_0_0j8 : SpanFeatureComponent (atomOwner ⟨6460,by decide⟩) 130 (⟨11547187,17694720,by decide,by decide⟩ : ℚ) (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6460_0_0v (by simp) n6460_0_0t8
private theorem n6460_0_0j9 : SpanFeatureComponent (atomOwner ⟨6460,by decide⟩) 130 (⟨11547187,17694720,by decide,by decide⟩ : ℚ) (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6460_0_0v (by simp) n6460_0_0t9
private theorem n6460_0_0j4 : SpanFeatureComponent (atomOwner ⟨6460,by decide⟩) 130 (⟨11547187,17694720,by decide,by decide⟩ : ℚ) (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6460_valid endpointValue6461_valid endpointPass6460_4
private theorem n6460_0_0j10 : SpanFeatureComponent (atomOwner ⟨6460,by decide⟩) 130 (⟨11547187,17694720,by decide,by decide⟩ : ℚ) (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6460_valid endpointValue6461_valid endpointPass6460_10
theorem atomReplay6460 : Numerics.SpanFeatureBounds (atomOwner ⟨6460,by decide⟩) (atomSpan ⟨6460,by decide⟩) (atomLeft ⟨6460,by decide⟩) (atomRight ⟨6460,by decide⟩) := by
  have hs : atomSpan ⟨6460,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6460,by decide⟩ = (⟨11547187,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6460,by decide⟩ = (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6460_0_0j0
  · exact n6460_0_0j1
  · exact n6460_0_0j2
  · exact n6460_0_0j3
  · exact n6460_0_0j4
  · exact n6460_0_0j5
  · exact n6460_0_0j6
  · exact n6460_0_0j7
  · exact n6460_0_0j8
  · exact n6460_0_0j9
  · exact n6460_0_0j10
private theorem n6461_0_0j0 : SpanFeatureComponent (atomOwner ⟨6461,by decide⟩) 130 (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6461_0_0v (by simp) n6461_0_0t0
private theorem n6461_0_0j1 : SpanFeatureComponent (atomOwner ⟨6461,by decide⟩) 130 (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6461_0_0v (by simp) n6461_0_0t1
private theorem n6461_0_0j2 : SpanFeatureComponent (atomOwner ⟨6461,by decide⟩) 130 (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6461_0_0v (by simp) n6461_0_0t2
private theorem n6461_0_0j3 : SpanFeatureComponent (atomOwner ⟨6461,by decide⟩) 130 (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6461_0_0v (by simp) n6461_0_0t3
private theorem n6461_0_0j5 : SpanFeatureComponent (atomOwner ⟨6461,by decide⟩) 130 (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6461_0_0v (by simp) n6461_0_0t5
private theorem n6461_0_0j6 : SpanFeatureComponent (atomOwner ⟨6461,by decide⟩) 130 (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6461_0_0v (fun _ => activeSpan130) n6461_0_0t6
private theorem n6461_0_0j7 : SpanFeatureComponent (atomOwner ⟨6461,by decide⟩) 130 (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6461_0_0v (by simp) n6461_0_0t7
private theorem n6461_0_0j8 : SpanFeatureComponent (atomOwner ⟨6461,by decide⟩) 130 (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6461_0_0v (by simp) n6461_0_0t8
private theorem n6461_0_0j9 : SpanFeatureComponent (atomOwner ⟨6461,by decide⟩) 130 (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6461_0_0v (by simp) n6461_0_0t9
private theorem n6461_0_0j4 : SpanFeatureComponent (atomOwner ⟨6461,by decide⟩) 130 (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6461_valid endpointValue6462_valid endpointPass6461_4
private theorem n6461_0_0j10 : SpanFeatureComponent (atomOwner ⟨6461,by decide⟩) 130 (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6461_valid endpointValue6462_valid endpointPass6461_10
theorem atomReplay6461 : Numerics.SpanFeatureBounds (atomOwner ⟨6461,by decide⟩) (atomSpan ⟨6461,by decide⟩) (atomLeft ⟨6461,by decide⟩) (atomRight ⟨6461,by decide⟩) := by
  have hs : atomSpan ⟨6461,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6461,by decide⟩ = (⟨1094860773,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6461,by decide⟩ = (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6461_0_0j0
  · exact n6461_0_0j1
  · exact n6461_0_0j2
  · exact n6461_0_0j3
  · exact n6461_0_0j4
  · exact n6461_0_0j5
  · exact n6461_0_0j6
  · exact n6461_0_0j7
  · exact n6461_0_0j8
  · exact n6461_0_0j9
  · exact n6461_0_0j10
private theorem n6462_0_0j0 : SpanFeatureComponent (atomOwner ⟨6462,by decide⟩) 130 (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6462_0_0v (by simp) n6462_0_0t0
private theorem n6462_0_0j1 : SpanFeatureComponent (atomOwner ⟨6462,by decide⟩) 130 (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6462_0_0v (by simp) n6462_0_0t1
private theorem n6462_0_0j2 : SpanFeatureComponent (atomOwner ⟨6462,by decide⟩) 130 (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6462_0_0v (by simp) n6462_0_0t2
private theorem n6462_0_0j3 : SpanFeatureComponent (atomOwner ⟨6462,by decide⟩) 130 (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6462_0_0v (by simp) n6462_0_0t3
private theorem n6462_0_0j5 : SpanFeatureComponent (atomOwner ⟨6462,by decide⟩) 130 (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6462_0_0v (by simp) n6462_0_0t5
private theorem n6462_0_0j6 : SpanFeatureComponent (atomOwner ⟨6462,by decide⟩) 130 (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6462_0_0v (fun _ => activeSpan130) n6462_0_0t6
private theorem n6462_0_0j7 : SpanFeatureComponent (atomOwner ⟨6462,by decide⟩) 130 (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6462_0_0v (by simp) n6462_0_0t7
private theorem n6462_0_0j8 : SpanFeatureComponent (atomOwner ⟨6462,by decide⟩) 130 (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6462_0_0v (by simp) n6462_0_0t8
private theorem n6462_0_0j9 : SpanFeatureComponent (atomOwner ⟨6462,by decide⟩) 130 (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6462_0_0v (by simp) n6462_0_0t9
private theorem n6462_0_0j4 : SpanFeatureComponent (atomOwner ⟨6462,by decide⟩) 130 (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6462_valid endpointValue6463_valid endpointPass6462_4
private theorem n6462_0_0j10 : SpanFeatureComponent (atomOwner ⟨6462,by decide⟩) 130 (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6462_valid endpointValue6463_valid endpointPass6462_10
theorem atomReplay6462 : Numerics.SpanFeatureBounds (atomOwner ⟨6462,by decide⟩) (atomSpan ⟨6462,by decide⟩) (atomLeft ⟨6462,by decide⟩) (atomRight ⟨6462,by decide⟩) := by
  have hs : atomSpan ⟨6462,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6462,by decide⟩ = (⟨3695210371,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6462,by decide⟩ = (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6462_0_0j0
  · exact n6462_0_0j1
  · exact n6462_0_0j2
  · exact n6462_0_0j3
  · exact n6462_0_0j4
  · exact n6462_0_0j5
  · exact n6462_0_0j6
  · exact n6462_0_0j7
  · exact n6462_0_0j8
  · exact n6462_0_0j9
  · exact n6462_0_0j10
private theorem n6463_0_0j0 : SpanFeatureComponent (atomOwner ⟨6463,by decide⟩) 130 (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) (⟨17107967,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6463_0_0v (by simp) n6463_0_0t0
private theorem n6463_0_0j1 : SpanFeatureComponent (atomOwner ⟨6463,by decide⟩) 130 (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) (⟨17107967,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6463_0_0v (by simp) n6463_0_0t1
private theorem n6463_0_0j2 : SpanFeatureComponent (atomOwner ⟨6463,by decide⟩) 130 (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) (⟨17107967,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6463_0_0v (by simp) n6463_0_0t2
private theorem n6463_0_0j3 : SpanFeatureComponent (atomOwner ⟨6463,by decide⟩) 130 (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) (⟨17107967,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6463_0_0v (by simp) n6463_0_0t3
private theorem n6463_0_0j5 : SpanFeatureComponent (atomOwner ⟨6463,by decide⟩) 130 (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) (⟨17107967,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6463_0_0v (by simp) n6463_0_0t5
private theorem n6463_0_0j6 : SpanFeatureComponent (atomOwner ⟨6463,by decide⟩) 130 (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) (⟨17107967,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6463_0_0v (fun _ => activeSpan130) n6463_0_0t6
private theorem n6463_0_0j7 : SpanFeatureComponent (atomOwner ⟨6463,by decide⟩) 130 (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) (⟨17107967,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6463_0_0v (by simp) n6463_0_0t7
private theorem n6463_0_0j8 : SpanFeatureComponent (atomOwner ⟨6463,by decide⟩) 130 (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) (⟨17107967,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6463_0_0v (by simp) n6463_0_0t8
private theorem n6463_0_0j9 : SpanFeatureComponent (atomOwner ⟨6463,by decide⟩) 130 (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) (⟨17107967,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6463_0_0v (by simp) n6463_0_0t9
private theorem n6463_0_0j4 : SpanFeatureComponent (atomOwner ⟨6463,by decide⟩) 130 (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) (⟨17107967,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6463_valid endpointValue6464_valid endpointPass6463_4
private theorem n6463_0_0j10 : SpanFeatureComponent (atomOwner ⟨6463,by decide⟩) 130 (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) (⟨17107967,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6463_valid endpointValue6464_valid endpointPass6463_10
theorem atomReplay6463 : Numerics.SpanFeatureBounds (atomOwner ⟨6463,by decide⟩) (atomSpan ⟨6463,by decide⟩) (atomLeft ⟨6463,by decide⟩) (atomRight ⟨6463,by decide⟩) := by
  have hs : atomSpan ⟨6463,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6463,by decide⟩ = (⟨5912425001,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6463,by decide⟩ = (⟨17107967,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6463_0_0j0
  · exact n6463_0_0j1
  · exact n6463_0_0j2
  · exact n6463_0_0j3
  · exact n6463_0_0j4
  · exact n6463_0_0j5
  · exact n6463_0_0j6
  · exact n6463_0_0j7
  · exact n6463_0_0j8
  · exact n6463_0_0j9
  · exact n6463_0_0j10

theorem replayPart201 : CoversIndices AtomReplayed 6432 6464 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6432 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6432
  · intro h
    exact atomReplay6433
  · intro h
    exact atomReplay6434
  · intro h
    exact atomReplay6435
  · intro h
    exact atomReplay6436
  · intro h
    exact atomReplay6437
  · intro h
    exact atomReplay6438
  · intro h
    exact atomReplay6439
  · intro h
    exact atomReplay6440
  · intro h
    exact atomReplay6441
  · intro h
    exact atomReplay6442
  · intro h
    exact atomReplay6443
  · intro h
    exact atomReplay6444
  · intro h
    exact atomReplay6445
  · intro h
    exact atomReplay6446
  · intro h
    exact atomReplay6447
  · intro h
    exact atomReplay6448
  · intro h
    exact atomReplay6449
  · intro h
    exact atomReplay6450
  · intro h
    exact atomReplay6451
  · intro h
    exact atomReplay6452
  · intro h
    exact atomReplay6453
  · intro h
    exact atomReplay6454
  · intro h
    exact atomReplay6455
  · intro h
    exact atomReplay6456
  · intro h
    exact atomReplay6457
  · intro h
    exact atomReplay6458
  · intro h
    exact atomReplay6459
  · intro h
    exact atomReplay6460
  · intro h
    exact atomReplay6461
  · intro h
    exact atomReplay6462
  · intro h
    exact atomReplay6463
end Frankl.CertificateFeature
