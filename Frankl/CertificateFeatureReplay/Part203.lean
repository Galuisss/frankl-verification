import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part203
import Frankl.CertificateFeatureReplay.Part201
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6496_0_0j0 : SpanFeatureComponent (atomOwner ⟨6496,by decide⟩) 130 (⟨462134989,707788800,by decide,by decide⟩ : ℚ) (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6496_0_0v (by simp) n6496_0_0t0
private theorem n6496_0_0j1 : SpanFeatureComponent (atomOwner ⟨6496,by decide⟩) 130 (⟨462134989,707788800,by decide,by decide⟩ : ℚ) (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6496_0_0v (by simp) n6496_0_0t1
private theorem n6496_0_0j2 : SpanFeatureComponent (atomOwner ⟨6496,by decide⟩) 130 (⟨462134989,707788800,by decide,by decide⟩ : ℚ) (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6496_0_0v (by simp) n6496_0_0t2
private theorem n6496_0_0j3 : SpanFeatureComponent (atomOwner ⟨6496,by decide⟩) 130 (⟨462134989,707788800,by decide,by decide⟩ : ℚ) (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6496_0_0v (by simp) n6496_0_0t3
private theorem n6496_0_0j5 : SpanFeatureComponent (atomOwner ⟨6496,by decide⟩) 130 (⟨462134989,707788800,by decide,by decide⟩ : ℚ) (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6496_0_0v (by simp) n6496_0_0t5
private theorem n6496_0_0j6 : SpanFeatureComponent (atomOwner ⟨6496,by decide⟩) 130 (⟨462134989,707788800,by decide,by decide⟩ : ℚ) (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6496_0_0v (fun _ => activeSpan130) n6496_0_0t6
private theorem n6496_0_0j7 : SpanFeatureComponent (atomOwner ⟨6496,by decide⟩) 130 (⟨462134989,707788800,by decide,by decide⟩ : ℚ) (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6496_0_0v (by simp) n6496_0_0t7
private theorem n6496_0_0j8 : SpanFeatureComponent (atomOwner ⟨6496,by decide⟩) 130 (⟨462134989,707788800,by decide,by decide⟩ : ℚ) (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6496_0_0v (by simp) n6496_0_0t8
private theorem n6496_0_0j9 : SpanFeatureComponent (atomOwner ⟨6496,by decide⟩) 130 (⟨462134989,707788800,by decide,by decide⟩ : ℚ) (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6496_0_0v (by simp) n6496_0_0t9
private theorem n6496_0_0j4 : SpanFeatureComponent (atomOwner ⟨6496,by decide⟩) 130 (⟨462134989,707788800,by decide,by decide⟩ : ℚ) (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6496_valid endpointValue6497_valid endpointPass6496_4
private theorem n6496_0_0j10 : SpanFeatureComponent (atomOwner ⟨6496,by decide⟩) 130 (⟨462134989,707788800,by decide,by decide⟩ : ℚ) (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6496_valid endpointValue6497_valid endpointPass6496_10
theorem atomReplay6496 : Numerics.SpanFeatureBounds (atomOwner ⟨6496,by decide⟩) (atomSpan ⟨6496,by decide⟩) (atomLeft ⟨6496,by decide⟩) (atomRight ⟨6496,by decide⟩) := by
  have hs : atomSpan ⟨6496,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6496,by decide⟩ = (⟨462134989,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6496,by decide⟩ = (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6496_0_0j0
  · exact n6496_0_0j1
  · exact n6496_0_0j2
  · exact n6496_0_0j3
  · exact n6496_0_0j4
  · exact n6496_0_0j5
  · exact n6496_0_0j6
  · exact n6496_0_0j7
  · exact n6496_0_0j8
  · exact n6496_0_0j9
  · exact n6496_0_0j10
private theorem n6497_0_0j0 : SpanFeatureComponent (atomOwner ⟨6497,by decide⟩) 130 (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6497_0_0v (by simp) n6497_0_0t0
private theorem n6497_0_0j1 : SpanFeatureComponent (atomOwner ⟨6497,by decide⟩) 130 (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6497_0_0v (by simp) n6497_0_0t1
private theorem n6497_0_0j2 : SpanFeatureComponent (atomOwner ⟨6497,by decide⟩) 130 (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6497_0_0v (by simp) n6497_0_0t2
private theorem n6497_0_0j3 : SpanFeatureComponent (atomOwner ⟨6497,by decide⟩) 130 (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6497_0_0v (by simp) n6497_0_0t3
private theorem n6497_0_0j5 : SpanFeatureComponent (atomOwner ⟨6497,by decide⟩) 130 (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6497_0_0v (by simp) n6497_0_0t5
private theorem n6497_0_0j6 : SpanFeatureComponent (atomOwner ⟨6497,by decide⟩) 130 (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6497_0_0v (fun _ => activeSpan130) n6497_0_0t6
private theorem n6497_0_0j7 : SpanFeatureComponent (atomOwner ⟨6497,by decide⟩) 130 (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6497_0_0v (by simp) n6497_0_0t7
private theorem n6497_0_0j8 : SpanFeatureComponent (atomOwner ⟨6497,by decide⟩) 130 (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6497_0_0v (by simp) n6497_0_0t8
private theorem n6497_0_0j9 : SpanFeatureComponent (atomOwner ⟨6497,by decide⟩) 130 (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6497_0_0v (by simp) n6497_0_0t9
private theorem n6497_0_0j4 : SpanFeatureComponent (atomOwner ⟨6497,by decide⟩) 130 (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6497_valid endpointValue6498_valid endpointPass6497_4
private theorem n6497_0_0j10 : SpanFeatureComponent (atomOwner ⟨6497,by decide⟩) 130 (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6497_valid endpointValue6498_valid endpointPass6497_10
theorem atomReplay6497 : Numerics.SpanFeatureBounds (atomOwner ⟨6497,by decide⟩) (atomSpan ⟨6497,by decide⟩) (atomLeft ⟨6497,by decide⟩) (atomRight ⟨6497,by decide⟩) := by
  have hs : atomSpan ⟨6497,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6497,by decide⟩ = (⟨1095447249,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6497,by decide⟩ = (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6497_0_0j0
  · exact n6497_0_0j1
  · exact n6497_0_0j2
  · exact n6497_0_0j3
  · exact n6497_0_0j4
  · exact n6497_0_0j5
  · exact n6497_0_0j6
  · exact n6497_0_0j7
  · exact n6497_0_0j8
  · exact n6497_0_0j9
  · exact n6497_0_0j10
private theorem n6498_0_0j0 : SpanFeatureComponent (atomOwner ⟨6498,by decide⟩) 130 (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6498_0_0v (by simp) n6498_0_0t0
private theorem n6498_0_0j1 : SpanFeatureComponent (atomOwner ⟨6498,by decide⟩) 130 (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6498_0_0v (by simp) n6498_0_0t1
private theorem n6498_0_0j2 : SpanFeatureComponent (atomOwner ⟨6498,by decide⟩) 130 (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6498_0_0v (by simp) n6498_0_0t2
private theorem n6498_0_0j3 : SpanFeatureComponent (atomOwner ⟨6498,by decide⟩) 130 (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6498_0_0v (by simp) n6498_0_0t3
private theorem n6498_0_0j5 : SpanFeatureComponent (atomOwner ⟨6498,by decide⟩) 130 (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6498_0_0v (by simp) n6498_0_0t5
private theorem n6498_0_0j6 : SpanFeatureComponent (atomOwner ⟨6498,by decide⟩) 130 (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6498_0_0v (fun _ => activeSpan130) n6498_0_0t6
private theorem n6498_0_0j7 : SpanFeatureComponent (atomOwner ⟨6498,by decide⟩) 130 (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6498_0_0v (by simp) n6498_0_0t7
private theorem n6498_0_0j8 : SpanFeatureComponent (atomOwner ⟨6498,by decide⟩) 130 (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6498_0_0v (by simp) n6498_0_0t8
private theorem n6498_0_0j9 : SpanFeatureComponent (atomOwner ⟨6498,by decide⟩) 130 (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6498_0_0v (by simp) n6498_0_0t9
private theorem n6498_0_0j4 : SpanFeatureComponent (atomOwner ⟨6498,by decide⟩) 130 (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6498_valid endpointValue6499_valid endpointPass6498_4
private theorem n6498_0_0j10 : SpanFeatureComponent (atomOwner ⟨6498,by decide⟩) 130 (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6498_valid endpointValue6499_valid endpointPass6498_10
theorem atomReplay6498 : Numerics.SpanFeatureBounds (atomOwner ⟨6498,by decide⟩) (atomSpan ⟨6498,by decide⟩) (atomLeft ⟨6498,by decide⟩) (atomRight ⟨6498,by decide⟩) := by
  have hs : atomSpan ⟨6498,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6498,by decide⟩ = (⟨739437797,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6498,by decide⟩ = (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6498_0_0j0
  · exact n6498_0_0j1
  · exact n6498_0_0j2
  · exact n6498_0_0j3
  · exact n6498_0_0j4
  · exact n6498_0_0j5
  · exact n6498_0_0j6
  · exact n6498_0_0j7
  · exact n6498_0_0j8
  · exact n6498_0_0j9
  · exact n6498_0_0j10
private theorem n6499_0_0j0 : SpanFeatureComponent (atomOwner ⟨6499,by decide⟩) 130 (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) (⟨53491,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6499_0_0v (by simp) n6499_0_0t0
private theorem n6499_0_0j1 : SpanFeatureComponent (atomOwner ⟨6499,by decide⟩) 130 (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) (⟨53491,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6499_0_0v (by simp) n6499_0_0t1
private theorem n6499_0_0j2 : SpanFeatureComponent (atomOwner ⟨6499,by decide⟩) 130 (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) (⟨53491,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6499_0_0v (by simp) n6499_0_0t2
private theorem n6499_0_0j3 : SpanFeatureComponent (atomOwner ⟨6499,by decide⟩) 130 (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) (⟨53491,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6499_0_0v (by simp) n6499_0_0t3
private theorem n6499_0_0j5 : SpanFeatureComponent (atomOwner ⟨6499,by decide⟩) 130 (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) (⟨53491,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6499_0_0v (by simp) n6499_0_0t5
private theorem n6499_0_0j6 : SpanFeatureComponent (atomOwner ⟨6499,by decide⟩) 130 (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) (⟨53491,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6499_0_0v (fun _ => activeSpan130) n6499_0_0t6
private theorem n6499_0_0j7 : SpanFeatureComponent (atomOwner ⟨6499,by decide⟩) 130 (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) (⟨53491,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6499_0_0v (by simp) n6499_0_0t7
private theorem n6499_0_0j8 : SpanFeatureComponent (atomOwner ⟨6499,by decide⟩) 130 (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) (⟨53491,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6499_0_0v (by simp) n6499_0_0t8
private theorem n6499_0_0j9 : SpanFeatureComponent (atomOwner ⟨6499,by decide⟩) 130 (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) (⟨53491,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6499_0_0v (by simp) n6499_0_0t9
private theorem n6499_0_0j4 : SpanFeatureComponent (atomOwner ⟨6499,by decide⟩) 130 (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) (⟨53491,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6499_valid endpointValue6500_valid endpointPass6499_4
private theorem n6499_0_0j10 : SpanFeatureComponent (atomOwner ⟨6499,by decide⟩) 130 (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) (⟨53491,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6499_valid endpointValue6500_valid endpointPass6499_10
theorem atomReplay6499 : Numerics.SpanFeatureBounds (atomOwner ⟨6499,by decide⟩) (atomSpan ⟨6499,by decide⟩) (atomLeft ⟨6499,by decide⟩) (atomRight ⟨6499,by decide⟩) := by
  have hs : atomSpan ⟨6499,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6499,by decide⟩ = (⟨29577947761,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6499,by decide⟩ = (⟨53491,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6499_0_0j0
  · exact n6499_0_0j1
  · exact n6499_0_0j2
  · exact n6499_0_0j3
  · exact n6499_0_0j4
  · exact n6499_0_0j5
  · exact n6499_0_0j6
  · exact n6499_0_0j7
  · exact n6499_0_0j8
  · exact n6499_0_0j9
  · exact n6499_0_0j10
private theorem n6500_0_0j0 : SpanFeatureComponent (atomOwner ⟨6500,by decide⟩) 130 (⟨53491,81920,by decide,by decide⟩ : ℚ) (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6500_0_0v (by simp) n6500_0_0t0
private theorem n6500_0_0j1 : SpanFeatureComponent (atomOwner ⟨6500,by decide⟩) 130 (⟨53491,81920,by decide,by decide⟩ : ℚ) (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6500_0_0v (by simp) n6500_0_0t1
private theorem n6500_0_0j2 : SpanFeatureComponent (atomOwner ⟨6500,by decide⟩) 130 (⟨53491,81920,by decide,by decide⟩ : ℚ) (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6500_0_0v (by simp) n6500_0_0t2
private theorem n6500_0_0j3 : SpanFeatureComponent (atomOwner ⟨6500,by decide⟩) 130 (⟨53491,81920,by decide,by decide⟩ : ℚ) (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6500_0_0v (by simp) n6500_0_0t3
private theorem n6500_0_0j5 : SpanFeatureComponent (atomOwner ⟨6500,by decide⟩) 130 (⟨53491,81920,by decide,by decide⟩ : ℚ) (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6500_0_0v (by simp) n6500_0_0t5
private theorem n6500_0_0j6 : SpanFeatureComponent (atomOwner ⟨6500,by decide⟩) 130 (⟨53491,81920,by decide,by decide⟩ : ℚ) (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6500_0_0v (fun _ => activeSpan130) n6500_0_0t6
private theorem n6500_0_0j7 : SpanFeatureComponent (atomOwner ⟨6500,by decide⟩) 130 (⟨53491,81920,by decide,by decide⟩ : ℚ) (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6500_0_0v (by simp) n6500_0_0t7
private theorem n6500_0_0j8 : SpanFeatureComponent (atomOwner ⟨6500,by decide⟩) 130 (⟨53491,81920,by decide,by decide⟩ : ℚ) (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6500_0_0v (by simp) n6500_0_0t8
private theorem n6500_0_0j9 : SpanFeatureComponent (atomOwner ⟨6500,by decide⟩) 130 (⟨53491,81920,by decide,by decide⟩ : ℚ) (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6500_0_0v (by simp) n6500_0_0t9
private theorem n6500_0_0j4 : SpanFeatureComponent (atomOwner ⟨6500,by decide⟩) 130 (⟨53491,81920,by decide,by decide⟩ : ℚ) (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6500_valid endpointValue6501_valid endpointPass6500_4
private theorem n6500_0_0j10 : SpanFeatureComponent (atomOwner ⟨6500,by decide⟩) 130 (⟨53491,81920,by decide,by decide⟩ : ℚ) (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6500_valid endpointValue6501_valid endpointPass6500_10
theorem atomReplay6500 : Numerics.SpanFeatureBounds (atomOwner ⟨6500,by decide⟩) (atomSpan ⟨6500,by decide⟩) (atomLeft ⟨6500,by decide⟩) (atomRight ⟨6500,by decide⟩) := by
  have hs : atomSpan ⟨6500,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6500,by decide⟩ = (⟨53491,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6500,by decide⟩ = (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6500_0_0j0
  · exact n6500_0_0j1
  · exact n6500_0_0j2
  · exact n6500_0_0j3
  · exact n6500_0_0j4
  · exact n6500_0_0j5
  · exact n6500_0_0j6
  · exact n6500_0_0j7
  · exact n6500_0_0j8
  · exact n6500_0_0j9
  · exact n6500_0_0j10
private theorem n6501_0_0j0 : SpanFeatureComponent (atomOwner ⟨6501,by decide⟩) 130 (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6501_0_0v (by simp) n6501_0_0t0
private theorem n6501_0_0j1 : SpanFeatureComponent (atomOwner ⟨6501,by decide⟩) 130 (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6501_0_0v (by simp) n6501_0_0t1
private theorem n6501_0_0j2 : SpanFeatureComponent (atomOwner ⟨6501,by decide⟩) 130 (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6501_0_0v (by simp) n6501_0_0t2
private theorem n6501_0_0j3 : SpanFeatureComponent (atomOwner ⟨6501,by decide⟩) 130 (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6501_0_0v (by simp) n6501_0_0t3
private theorem n6501_0_0j5 : SpanFeatureComponent (atomOwner ⟨6501,by decide⟩) 130 (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6501_0_0v (by simp) n6501_0_0t5
private theorem n6501_0_0j6 : SpanFeatureComponent (atomOwner ⟨6501,by decide⟩) 130 (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6501_0_0v (fun _ => activeSpan130) n6501_0_0t6
private theorem n6501_0_0j7 : SpanFeatureComponent (atomOwner ⟨6501,by decide⟩) 130 (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6501_0_0v (by simp) n6501_0_0t7
private theorem n6501_0_0j8 : SpanFeatureComponent (atomOwner ⟨6501,by decide⟩) 130 (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6501_0_0v (by simp) n6501_0_0t8
private theorem n6501_0_0j9 : SpanFeatureComponent (atomOwner ⟨6501,by decide⟩) 130 (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6501_0_0v (by simp) n6501_0_0t9
private theorem n6501_0_0j4 : SpanFeatureComponent (atomOwner ⟨6501,by decide⟩) 130 (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6501_valid endpointValue6502_valid endpointPass6501_4
private theorem n6501_0_0j10 : SpanFeatureComponent (atomOwner ⟨6501,by decide⟩) 130 (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6501_valid endpointValue6502_valid endpointPass6501_10
theorem atomReplay6501 : Numerics.SpanFeatureBounds (atomOwner ⟨6501,by decide⟩) (atomSpan ⟨6501,by decide⟩) (atomLeft ⟨6501,by decide⟩) (atomRight ⟨6501,by decide⟩) := by
  have hs : atomSpan ⟨6501,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6501,by decide⟩ = (⟨29578818671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6501,by decide⟩ = (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6501_0_0j0
  · exact n6501_0_0j1
  · exact n6501_0_0j2
  · exact n6501_0_0j3
  · exact n6501_0_0j4
  · exact n6501_0_0j5
  · exact n6501_0_0j6
  · exact n6501_0_0j7
  · exact n6501_0_0j8
  · exact n6501_0_0j9
  · exact n6501_0_0j10
private theorem n6502_0_0j0 : SpanFeatureComponent (atomOwner ⟨6502,by decide⟩) 130 (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) (⟨219108803,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6502_0_0v (by simp) n6502_0_0t0
private theorem n6502_0_0j1 : SpanFeatureComponent (atomOwner ⟨6502,by decide⟩) 130 (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) (⟨219108803,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6502_0_0v (by simp) n6502_0_0t1
private theorem n6502_0_0j2 : SpanFeatureComponent (atomOwner ⟨6502,by decide⟩) 130 (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) (⟨219108803,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6502_0_0v (by simp) n6502_0_0t2
private theorem n6502_0_0j3 : SpanFeatureComponent (atomOwner ⟨6502,by decide⟩) 130 (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) (⟨219108803,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6502_0_0v (by simp) n6502_0_0t3
private theorem n6502_0_0j5 : SpanFeatureComponent (atomOwner ⟨6502,by decide⟩) 130 (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) (⟨219108803,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6502_0_0v (by simp) n6502_0_0t5
private theorem n6502_0_0j6 : SpanFeatureComponent (atomOwner ⟨6502,by decide⟩) 130 (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) (⟨219108803,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6502_0_0v (fun _ => activeSpan130) n6502_0_0t6
private theorem n6502_0_0j7 : SpanFeatureComponent (atomOwner ⟨6502,by decide⟩) 130 (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) (⟨219108803,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6502_0_0v (by simp) n6502_0_0t7
private theorem n6502_0_0j8 : SpanFeatureComponent (atomOwner ⟨6502,by decide⟩) 130 (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) (⟨219108803,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6502_0_0v (by simp) n6502_0_0t8
private theorem n6502_0_0j9 : SpanFeatureComponent (atomOwner ⟨6502,by decide⟩) 130 (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) (⟨219108803,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6502_0_0v (by simp) n6502_0_0t9
private theorem n6502_0_0j4 : SpanFeatureComponent (atomOwner ⟨6502,by decide⟩) 130 (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) (⟨219108803,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6502_valid endpointValue6503_valid endpointPass6502_4
private theorem n6502_0_0j10 : SpanFeatureComponent (atomOwner ⟨6502,by decide⟩) 130 (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) (⟨219108803,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6502_valid endpointValue6503_valid endpointPass6502_10
theorem atomReplay6502 : Numerics.SpanFeatureBounds (atomOwner ⟨6502,by decide⟩) (atomSpan ⟨6502,by decide⟩) (atomLeft ⟨6502,by decide⟩) (atomRight ⟨6502,by decide⟩) := by
  have hs : atomSpan ⟨6502,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6502,by decide⟩ = (⟨3697406711,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6502,by decide⟩ = (⟨219108803,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6502_0_0j0
  · exact n6502_0_0j1
  · exact n6502_0_0j2
  · exact n6502_0_0j3
  · exact n6502_0_0j4
  · exact n6502_0_0j5
  · exact n6502_0_0j6
  · exact n6502_0_0j7
  · exact n6502_0_0j8
  · exact n6502_0_0j9
  · exact n6502_0_0j10
private theorem n6503_0_0j0 : SpanFeatureComponent (atomOwner ⟨6503,by decide⟩) 130 (⟨219108803,335544320,by decide,by decide⟩ : ℚ) (⟨462189419,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6503_0_0v (by simp) n6503_0_0t0
private theorem n6503_0_0j1 : SpanFeatureComponent (atomOwner ⟨6503,by decide⟩) 130 (⟨219108803,335544320,by decide,by decide⟩ : ℚ) (⟨462189419,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6503_0_0v (by simp) n6503_0_0t1
private theorem n6503_0_0j2 : SpanFeatureComponent (atomOwner ⟨6503,by decide⟩) 130 (⟨219108803,335544320,by decide,by decide⟩ : ℚ) (⟨462189419,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6503_0_0v (by simp) n6503_0_0t2
private theorem n6503_0_0j3 : SpanFeatureComponent (atomOwner ⟨6503,by decide⟩) 130 (⟨219108803,335544320,by decide,by decide⟩ : ℚ) (⟨462189419,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6503_0_0v (by simp) n6503_0_0t3
private theorem n6503_0_0j5 : SpanFeatureComponent (atomOwner ⟨6503,by decide⟩) 130 (⟨219108803,335544320,by decide,by decide⟩ : ℚ) (⟨462189419,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6503_0_0v (by simp) n6503_0_0t5
private theorem n6503_0_0j6 : SpanFeatureComponent (atomOwner ⟨6503,by decide⟩) 130 (⟨219108803,335544320,by decide,by decide⟩ : ℚ) (⟨462189419,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6503_0_0v (fun _ => activeSpan130) n6503_0_0t6
private theorem n6503_0_0j7 : SpanFeatureComponent (atomOwner ⟨6503,by decide⟩) 130 (⟨219108803,335544320,by decide,by decide⟩ : ℚ) (⟨462189419,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6503_0_0v (by simp) n6503_0_0t7
private theorem n6503_0_0j8 : SpanFeatureComponent (atomOwner ⟨6503,by decide⟩) 130 (⟨219108803,335544320,by decide,by decide⟩ : ℚ) (⟨462189419,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6503_0_0v (by simp) n6503_0_0t8
private theorem n6503_0_0j9 : SpanFeatureComponent (atomOwner ⟨6503,by decide⟩) 130 (⟨219108803,335544320,by decide,by decide⟩ : ℚ) (⟨462189419,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6503_0_0v (by simp) n6503_0_0t9
private theorem n6503_0_0j4 : SpanFeatureComponent (atomOwner ⟨6503,by decide⟩) 130 (⟨219108803,335544320,by decide,by decide⟩ : ℚ) (⟨462189419,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6503_valid endpointValue6504_valid endpointPass6503_4
private theorem n6503_0_0j10 : SpanFeatureComponent (atomOwner ⟨6503,by decide⟩) 130 (⟨219108803,335544320,by decide,by decide⟩ : ℚ) (⟨462189419,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6503_valid endpointValue6504_valid endpointPass6503_10
theorem atomReplay6503 : Numerics.SpanFeatureBounds (atomOwner ⟨6503,by decide⟩) (atomSpan ⟨6503,by decide⟩) (atomLeft ⟨6503,by decide⟩) (atomRight ⟨6503,by decide⟩) := by
  have hs : atomSpan ⟨6503,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6503,by decide⟩ = (⟨219108803,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6503,by decide⟩ = (⟨462189419,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6503_0_0j0
  · exact n6503_0_0j1
  · exact n6503_0_0j2
  · exact n6503_0_0j3
  · exact n6503_0_0j4
  · exact n6503_0_0j5
  · exact n6503_0_0j6
  · exact n6503_0_0j7
  · exact n6503_0_0j8
  · exact n6503_0_0j9
  · exact n6503_0_0j10
private theorem n6504_0_0j0 : SpanFeatureComponent (atomOwner ⟨6504,by decide⟩) 130 (⟨462189419,707788800,by decide,by decide⟩ : ℚ) (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6504_0_0v (by simp) n6504_0_0t0
private theorem n6504_0_0j1 : SpanFeatureComponent (atomOwner ⟨6504,by decide⟩) 130 (⟨462189419,707788800,by decide,by decide⟩ : ℚ) (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6504_0_0v (by simp) n6504_0_0t1
private theorem n6504_0_0j2 : SpanFeatureComponent (atomOwner ⟨6504,by decide⟩) 130 (⟨462189419,707788800,by decide,by decide⟩ : ℚ) (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6504_0_0v (by simp) n6504_0_0t2
private theorem n6504_0_0j3 : SpanFeatureComponent (atomOwner ⟨6504,by decide⟩) 130 (⟨462189419,707788800,by decide,by decide⟩ : ℚ) (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6504_0_0v (by simp) n6504_0_0t3
private theorem n6504_0_0j5 : SpanFeatureComponent (atomOwner ⟨6504,by decide⟩) 130 (⟨462189419,707788800,by decide,by decide⟩ : ℚ) (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6504_0_0v (by simp) n6504_0_0t5
private theorem n6504_0_0j6 : SpanFeatureComponent (atomOwner ⟨6504,by decide⟩) 130 (⟨462189419,707788800,by decide,by decide⟩ : ℚ) (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6504_0_0v (fun _ => activeSpan130) n6504_0_0t6
private theorem n6504_0_0j7 : SpanFeatureComponent (atomOwner ⟨6504,by decide⟩) 130 (⟨462189419,707788800,by decide,by decide⟩ : ℚ) (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6504_0_0v (by simp) n6504_0_0t7
private theorem n6504_0_0j8 : SpanFeatureComponent (atomOwner ⟨6504,by decide⟩) 130 (⟨462189419,707788800,by decide,by decide⟩ : ℚ) (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6504_0_0v (by simp) n6504_0_0t8
private theorem n6504_0_0j9 : SpanFeatureComponent (atomOwner ⟨6504,by decide⟩) 130 (⟨462189419,707788800,by decide,by decide⟩ : ℚ) (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6504_0_0v (by simp) n6504_0_0t9
private theorem n6504_0_0j4 : SpanFeatureComponent (atomOwner ⟨6504,by decide⟩) 130 (⟨462189419,707788800,by decide,by decide⟩ : ℚ) (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6504_valid endpointValue6505_valid endpointPass6504_4
private theorem n6504_0_0j10 : SpanFeatureComponent (atomOwner ⟨6504,by decide⟩) 130 (⟨462189419,707788800,by decide,by decide⟩ : ℚ) (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6504_valid endpointValue6505_valid endpointPass6504_10
theorem atomReplay6504 : Numerics.SpanFeatureBounds (atomOwner ⟨6504,by decide⟩) (atomSpan ⟨6504,by decide⟩) (atomLeft ⟨6504,by decide⟩) (atomRight ⟨6504,by decide⟩) := by
  have hs : atomSpan ⟨6504,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6504,by decide⟩ = (⟨462189419,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6504,by decide⟩ = (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6504_0_0j0
  · exact n6504_0_0j1
  · exact n6504_0_0j2
  · exact n6504_0_0j3
  · exact n6504_0_0j4
  · exact n6504_0_0j5
  · exact n6504_0_0j6
  · exact n6504_0_0j7
  · exact n6504_0_0j8
  · exact n6504_0_0j9
  · exact n6504_0_0j10
private theorem n6505_0_0j0 : SpanFeatureComponent (atomOwner ⟨6505,by decide⟩) 130 (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) (⟨136949031,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6505_0_0v (by simp) n6505_0_0t0
private theorem n6505_0_0j1 : SpanFeatureComponent (atomOwner ⟨6505,by decide⟩) 130 (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) (⟨136949031,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6505_0_0v (by simp) n6505_0_0t1
private theorem n6505_0_0j2 : SpanFeatureComponent (atomOwner ⟨6505,by decide⟩) 130 (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) (⟨136949031,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6505_0_0v (by simp) n6505_0_0t2
private theorem n6505_0_0j3 : SpanFeatureComponent (atomOwner ⟨6505,by decide⟩) 130 (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) (⟨136949031,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6505_0_0v (by simp) n6505_0_0t3
private theorem n6505_0_0j5 : SpanFeatureComponent (atomOwner ⟨6505,by decide⟩) 130 (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) (⟨136949031,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6505_0_0v (by simp) n6505_0_0t5
private theorem n6505_0_0j6 : SpanFeatureComponent (atomOwner ⟨6505,by decide⟩) 130 (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) (⟨136949031,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6505_0_0v (fun _ => activeSpan130) n6505_0_0t6
private theorem n6505_0_0j7 : SpanFeatureComponent (atomOwner ⟨6505,by decide⟩) 130 (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) (⟨136949031,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6505_0_0v (by simp) n6505_0_0t7
private theorem n6505_0_0j8 : SpanFeatureComponent (atomOwner ⟨6505,by decide⟩) 130 (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) (⟨136949031,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6505_0_0v (by simp) n6505_0_0t8
private theorem n6505_0_0j9 : SpanFeatureComponent (atomOwner ⟨6505,by decide⟩) 130 (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) (⟨136949031,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6505_0_0v (by simp) n6505_0_0t9
private theorem n6505_0_0j4 : SpanFeatureComponent (atomOwner ⟨6505,by decide⟩) 130 (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) (⟨136949031,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6505_valid endpointValue6506_valid endpointPass6505_4
private theorem n6505_0_0j10 : SpanFeatureComponent (atomOwner ⟨6505,by decide⟩) 130 (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) (⟨136949031,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6505_valid endpointValue6506_valid endpointPass6505_10
theorem atomReplay6505 : Numerics.SpanFeatureBounds (atomOwner ⟨6505,by decide⟩) (atomSpan ⟨6505,by decide⟩) (atomLeft ⟨6505,by decide⟩) (atomRight ⟨6505,by decide⟩) := by
  have hs : atomSpan ⟨6505,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6505,by decide⟩ = (⟨5916111383,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6505,by decide⟩ = (⟨136949031,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6505_0_0j0
  · exact n6505_0_0j1
  · exact n6505_0_0j2
  · exact n6505_0_0j3
  · exact n6505_0_0j4
  · exact n6505_0_0j5
  · exact n6505_0_0j6
  · exact n6505_0_0j7
  · exact n6505_0_0j8
  · exact n6505_0_0j9
  · exact n6505_0_0j10
private theorem n6506_0_0j0 : SpanFeatureComponent (atomOwner ⟨6506,by decide⟩) 130 (⟨136949031,209715200,by decide,by decide⟩ : ℚ) (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6506_0_0v (by simp) n6506_0_0t0
private theorem n6506_0_0j1 : SpanFeatureComponent (atomOwner ⟨6506,by decide⟩) 130 (⟨136949031,209715200,by decide,by decide⟩ : ℚ) (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6506_0_0v (by simp) n6506_0_0t1
private theorem n6506_0_0j2 : SpanFeatureComponent (atomOwner ⟨6506,by decide⟩) 130 (⟨136949031,209715200,by decide,by decide⟩ : ℚ) (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6506_0_0v (by simp) n6506_0_0t2
private theorem n6506_0_0j3 : SpanFeatureComponent (atomOwner ⟨6506,by decide⟩) 130 (⟨136949031,209715200,by decide,by decide⟩ : ℚ) (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6506_0_0v (by simp) n6506_0_0t3
private theorem n6506_0_0j5 : SpanFeatureComponent (atomOwner ⟨6506,by decide⟩) 130 (⟨136949031,209715200,by decide,by decide⟩ : ℚ) (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6506_0_0v (by simp) n6506_0_0t5
private theorem n6506_0_0j6 : SpanFeatureComponent (atomOwner ⟨6506,by decide⟩) 130 (⟨136949031,209715200,by decide,by decide⟩ : ℚ) (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6506_0_0v (fun _ => activeSpan130) n6506_0_0t6
private theorem n6506_0_0j7 : SpanFeatureComponent (atomOwner ⟨6506,by decide⟩) 130 (⟨136949031,209715200,by decide,by decide⟩ : ℚ) (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6506_0_0v (by simp) n6506_0_0t7
private theorem n6506_0_0j8 : SpanFeatureComponent (atomOwner ⟨6506,by decide⟩) 130 (⟨136949031,209715200,by decide,by decide⟩ : ℚ) (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6506_0_0v (by simp) n6506_0_0t8
private theorem n6506_0_0j9 : SpanFeatureComponent (atomOwner ⟨6506,by decide⟩) 130 (⟨136949031,209715200,by decide,by decide⟩ : ℚ) (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6506_0_0v (by simp) n6506_0_0t9
private theorem n6506_0_0j4 : SpanFeatureComponent (atomOwner ⟨6506,by decide⟩) 130 (⟨136949031,209715200,by decide,by decide⟩ : ℚ) (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6506_valid endpointValue6507_valid endpointPass6506_4
private theorem n6506_0_0j10 : SpanFeatureComponent (atomOwner ⟨6506,by decide⟩) 130 (⟨136949031,209715200,by decide,by decide⟩ : ℚ) (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6506_valid endpointValue6507_valid endpointPass6506_10
theorem atomReplay6506 : Numerics.SpanFeatureBounds (atomOwner ⟨6506,by decide⟩) (atomSpan ⟨6506,by decide⟩) (atomLeft ⟨6506,by decide⟩) (atomRight ⟨6506,by decide⟩) := by
  have hs : atomSpan ⟨6506,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6506,by decide⟩ = (⟨136949031,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6506,by decide⟩ = (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6506_0_0j0
  · exact n6506_0_0j1
  · exact n6506_0_0j2
  · exact n6506_0_0j3
  · exact n6506_0_0j4
  · exact n6506_0_0j5
  · exact n6506_0_0j6
  · exact n6506_0_0j7
  · exact n6506_0_0j8
  · exact n6506_0_0j9
  · exact n6506_0_0j10
private theorem n6507_0_0j0 : SpanFeatureComponent (atomOwner ⟨6507,by decide⟩) 130 (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) (⟨11555413,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6507_0_0v (by simp) n6507_0_0t0
private theorem n6507_0_0j1 : SpanFeatureComponent (atomOwner ⟨6507,by decide⟩) 130 (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) (⟨11555413,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6507_0_0v (by simp) n6507_0_0t1
private theorem n6507_0_0j2 : SpanFeatureComponent (atomOwner ⟨6507,by decide⟩) 130 (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) (⟨11555413,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6507_0_0v (by simp) n6507_0_0t2
private theorem n6507_0_0j3 : SpanFeatureComponent (atomOwner ⟨6507,by decide⟩) 130 (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) (⟨11555413,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6507_0_0v (by simp) n6507_0_0t3
private theorem n6507_0_0j5 : SpanFeatureComponent (atomOwner ⟨6507,by decide⟩) 130 (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) (⟨11555413,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6507_0_0v (by simp) n6507_0_0t5
private theorem n6507_0_0j6 : SpanFeatureComponent (atomOwner ⟨6507,by decide⟩) 130 (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) (⟨11555413,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6507_0_0v (fun _ => activeSpan130) n6507_0_0t6
private theorem n6507_0_0j7 : SpanFeatureComponent (atomOwner ⟨6507,by decide⟩) 130 (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) (⟨11555413,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6507_0_0v (by simp) n6507_0_0t7
private theorem n6507_0_0j8 : SpanFeatureComponent (atomOwner ⟨6507,by decide⟩) 130 (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) (⟨11555413,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6507_0_0v (by simp) n6507_0_0t8
private theorem n6507_0_0j9 : SpanFeatureComponent (atomOwner ⟨6507,by decide⟩) 130 (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) (⟨11555413,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6507_0_0v (by simp) n6507_0_0t9
private theorem n6507_0_0j4 : SpanFeatureComponent (atomOwner ⟨6507,by decide⟩) 130 (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) (⟨11555413,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6507_valid endpointValue6508_valid endpointPass6507_4
private theorem n6507_0_0j10 : SpanFeatureComponent (atomOwner ⟨6507,by decide⟩) 130 (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) (⟨11555413,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6507_valid endpointValue6508_valid endpointPass6507_10
theorem atomReplay6507 : Numerics.SpanFeatureBounds (atomOwner ⟨6507,by decide⟩) (atomSpan ⟨6507,by decide⟩) (atomLeft ⟨6507,by decide⟩) (atomRight ⟨6507,by decide⟩) := by
  have hs : atomSpan ⟨6507,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6507,by decide⟩ = (⟨29581424153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6507,by decide⟩ = (⟨11555413,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6507_0_0j0
  · exact n6507_0_0j1
  · exact n6507_0_0j2
  · exact n6507_0_0j3
  · exact n6507_0_0j4
  · exact n6507_0_0j5
  · exact n6507_0_0j6
  · exact n6507_0_0j7
  · exact n6507_0_0j8
  · exact n6507_0_0j9
  · exact n6507_0_0j10
private theorem n6508_0_0j0 : SpanFeatureComponent (atomOwner ⟨6508,by decide⟩) 130 (⟨11555413,17694720,by decide,by decide⟩ : ℚ) (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6508_0_0v (by simp) n6508_0_0t0
private theorem n6508_0_0j1 : SpanFeatureComponent (atomOwner ⟨6508,by decide⟩) 130 (⟨11555413,17694720,by decide,by decide⟩ : ℚ) (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6508_0_0v (by simp) n6508_0_0t1
private theorem n6508_0_0j2 : SpanFeatureComponent (atomOwner ⟨6508,by decide⟩) 130 (⟨11555413,17694720,by decide,by decide⟩ : ℚ) (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6508_0_0v (by simp) n6508_0_0t2
private theorem n6508_0_0j3 : SpanFeatureComponent (atomOwner ⟨6508,by decide⟩) 130 (⟨11555413,17694720,by decide,by decide⟩ : ℚ) (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6508_0_0v (by simp) n6508_0_0t3
private theorem n6508_0_0j5 : SpanFeatureComponent (atomOwner ⟨6508,by decide⟩) 130 (⟨11555413,17694720,by decide,by decide⟩ : ℚ) (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6508_0_0v (by simp) n6508_0_0t5
private theorem n6508_0_0j6 : SpanFeatureComponent (atomOwner ⟨6508,by decide⟩) 130 (⟨11555413,17694720,by decide,by decide⟩ : ℚ) (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6508_0_0v (fun _ => activeSpan130) n6508_0_0t6
private theorem n6508_0_0j7 : SpanFeatureComponent (atomOwner ⟨6508,by decide⟩) 130 (⟨11555413,17694720,by decide,by decide⟩ : ℚ) (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6508_0_0v (by simp) n6508_0_0t7
private theorem n6508_0_0j8 : SpanFeatureComponent (atomOwner ⟨6508,by decide⟩) 130 (⟨11555413,17694720,by decide,by decide⟩ : ℚ) (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6508_0_0v (by simp) n6508_0_0t8
private theorem n6508_0_0j9 : SpanFeatureComponent (atomOwner ⟨6508,by decide⟩) 130 (⟨11555413,17694720,by decide,by decide⟩ : ℚ) (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6508_0_0v (by simp) n6508_0_0t9
private theorem n6508_0_0j4 : SpanFeatureComponent (atomOwner ⟨6508,by decide⟩) 130 (⟨11555413,17694720,by decide,by decide⟩ : ℚ) (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6508_valid endpointValue6509_valid endpointPass6508_4
private theorem n6508_0_0j10 : SpanFeatureComponent (atomOwner ⟨6508,by decide⟩) 130 (⟨11555413,17694720,by decide,by decide⟩ : ℚ) (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6508_valid endpointValue6509_valid endpointPass6508_10
theorem atomReplay6508 : Numerics.SpanFeatureBounds (atomOwner ⟨6508,by decide⟩) (atomSpan ⟨6508,by decide⟩) (atomLeft ⟨6508,by decide⟩) (atomRight ⟨6508,by decide⟩) := by
  have hs : atomSpan ⟨6508,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6508,by decide⟩ = (⟨11555413,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6508,by decide⟩ = (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6508_0_0j0
  · exact n6508_0_0j1
  · exact n6508_0_0j2
  · exact n6508_0_0j3
  · exact n6508_0_0j4
  · exact n6508_0_0j5
  · exact n6508_0_0j6
  · exact n6508_0_0j7
  · exact n6508_0_0j8
  · exact n6508_0_0j9
  · exact n6508_0_0j10
private theorem n6509_0_0j0 : SpanFeatureComponent (atomOwner ⟨6509,by decide⟩) 130 (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6509_0_0v (by simp) n6509_0_0t0
private theorem n6509_0_0j1 : SpanFeatureComponent (atomOwner ⟨6509,by decide⟩) 130 (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6509_0_0v (by simp) n6509_0_0t1
private theorem n6509_0_0j2 : SpanFeatureComponent (atomOwner ⟨6509,by decide⟩) 130 (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6509_0_0v (by simp) n6509_0_0t2
private theorem n6509_0_0j3 : SpanFeatureComponent (atomOwner ⟨6509,by decide⟩) 130 (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6509_0_0v (by simp) n6509_0_0t3
private theorem n6509_0_0j5 : SpanFeatureComponent (atomOwner ⟨6509,by decide⟩) 130 (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6509_0_0v (by simp) n6509_0_0t5
private theorem n6509_0_0j6 : SpanFeatureComponent (atomOwner ⟨6509,by decide⟩) 130 (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6509_0_0v (fun _ => activeSpan130) n6509_0_0t6
private theorem n6509_0_0j7 : SpanFeatureComponent (atomOwner ⟨6509,by decide⟩) 130 (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6509_0_0v (by simp) n6509_0_0t7
private theorem n6509_0_0j8 : SpanFeatureComponent (atomOwner ⟨6509,by decide⟩) 130 (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6509_0_0v (by simp) n6509_0_0t8
private theorem n6509_0_0j9 : SpanFeatureComponent (atomOwner ⟨6509,by decide⟩) 130 (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6509_0_0v (by simp) n6509_0_0t9
private theorem n6509_0_0j4 : SpanFeatureComponent (atomOwner ⟨6509,by decide⟩) 130 (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6509_valid endpointValue6510_valid endpointPass6509_4
private theorem n6509_0_0j10 : SpanFeatureComponent (atomOwner ⟨6509,by decide⟩) 130 (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6509_valid endpointValue6510_valid endpointPass6509_10
theorem atomReplay6509 : Numerics.SpanFeatureBounds (atomOwner ⟨6509,by decide⟩) (atomSpan ⟨6509,by decide⟩) (atomLeft ⟨6509,by decide⟩) (atomRight ⟨6509,by decide⟩) := by
  have hs : atomSpan ⟨6509,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6509,by decide⟩ = (⟨1095640373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6509,by decide⟩ = (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6509_0_0j0
  · exact n6509_0_0j1
  · exact n6509_0_0j2
  · exact n6509_0_0j3
  · exact n6509_0_0j4
  · exact n6509_0_0j5
  · exact n6509_0_0j6
  · exact n6509_0_0j7
  · exact n6509_0_0j8
  · exact n6509_0_0j9
  · exact n6509_0_0j10
private theorem n6510_0_0j0 : SpanFeatureComponent (atomOwner ⟨6510,by decide⟩) 130 (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6510_0_0v (by simp) n6510_0_0t0
private theorem n6510_0_0j1 : SpanFeatureComponent (atomOwner ⟨6510,by decide⟩) 130 (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6510_0_0v (by simp) n6510_0_0t1
private theorem n6510_0_0j2 : SpanFeatureComponent (atomOwner ⟨6510,by decide⟩) 130 (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6510_0_0v (by simp) n6510_0_0t2
private theorem n6510_0_0j3 : SpanFeatureComponent (atomOwner ⟨6510,by decide⟩) 130 (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6510_0_0v (by simp) n6510_0_0t3
private theorem n6510_0_0j5 : SpanFeatureComponent (atomOwner ⟨6510,by decide⟩) 130 (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6510_0_0v (by simp) n6510_0_0t5
private theorem n6510_0_0j6 : SpanFeatureComponent (atomOwner ⟨6510,by decide⟩) 130 (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6510_0_0v (fun _ => activeSpan130) n6510_0_0t6
private theorem n6510_0_0j7 : SpanFeatureComponent (atomOwner ⟨6510,by decide⟩) 130 (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6510_0_0v (by simp) n6510_0_0t7
private theorem n6510_0_0j8 : SpanFeatureComponent (atomOwner ⟨6510,by decide⟩) 130 (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6510_0_0v (by simp) n6510_0_0t8
private theorem n6510_0_0j9 : SpanFeatureComponent (atomOwner ⟨6510,by decide⟩) 130 (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6510_0_0v (by simp) n6510_0_0t9
private theorem n6510_0_0j4 : SpanFeatureComponent (atomOwner ⟨6510,by decide⟩) 130 (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6510_valid endpointValue6511_valid endpointPass6510_4
private theorem n6510_0_0j10 : SpanFeatureComponent (atomOwner ⟨6510,by decide⟩) 130 (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6510_valid endpointValue6511_valid endpointPass6510_10
theorem atomReplay6510 : Numerics.SpanFeatureBounds (atomOwner ⟨6510,by decide⟩) (atomSpan ⟨6510,by decide⟩) (atomLeft ⟨6510,by decide⟩) (atomRight ⟨6510,by decide⟩) := by
  have hs : atomSpan ⟨6510,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6510,by decide⟩ = (⟨739568063,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6510,by decide⟩ = (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6510_0_0j0
  · exact n6510_0_0j1
  · exact n6510_0_0j2
  · exact n6510_0_0j3
  · exact n6510_0_0j4
  · exact n6510_0_0j5
  · exact n6510_0_0j6
  · exact n6510_0_0j7
  · exact n6510_0_0j8
  · exact n6510_0_0j9
  · exact n6510_0_0j10
private theorem n6511_0_0j0 : SpanFeatureComponent (atomOwner ⟨6511,by decide⟩) 130 (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) (⟨17120131,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6511_0_0v (by simp) n6511_0_0t0
private theorem n6511_0_0j1 : SpanFeatureComponent (atomOwner ⟨6511,by decide⟩) 130 (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) (⟨17120131,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6511_0_0v (by simp) n6511_0_0t1
private theorem n6511_0_0j2 : SpanFeatureComponent (atomOwner ⟨6511,by decide⟩) 130 (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) (⟨17120131,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6511_0_0v (by simp) n6511_0_0t2
private theorem n6511_0_0j3 : SpanFeatureComponent (atomOwner ⟨6511,by decide⟩) 130 (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) (⟨17120131,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6511_0_0v (by simp) n6511_0_0t3
private theorem n6511_0_0j5 : SpanFeatureComponent (atomOwner ⟨6511,by decide⟩) 130 (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) (⟨17120131,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6511_0_0v (by simp) n6511_0_0t5
private theorem n6511_0_0j6 : SpanFeatureComponent (atomOwner ⟨6511,by decide⟩) 130 (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) (⟨17120131,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6511_0_0v (fun _ => activeSpan130) n6511_0_0t6
private theorem n6511_0_0j7 : SpanFeatureComponent (atomOwner ⟨6511,by decide⟩) 130 (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) (⟨17120131,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6511_0_0v (by simp) n6511_0_0t7
private theorem n6511_0_0j8 : SpanFeatureComponent (atomOwner ⟨6511,by decide⟩) 130 (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) (⟨17120131,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6511_0_0v (by simp) n6511_0_0t8
private theorem n6511_0_0j9 : SpanFeatureComponent (atomOwner ⟨6511,by decide⟩) 130 (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) (⟨17120131,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6511_0_0v (by simp) n6511_0_0t9
private theorem n6511_0_0j4 : SpanFeatureComponent (atomOwner ⟨6511,by decide⟩) 130 (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) (⟨17120131,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6511_valid endpointValue6512_valid endpointPass6511_4
private theorem n6511_0_0j10 : SpanFeatureComponent (atomOwner ⟨6511,by decide⟩) 130 (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) (⟨17120131,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6511_valid endpointValue6512_valid endpointPass6511_10
theorem atomReplay6511 : Numerics.SpanFeatureBounds (atomOwner ⟨6511,by decide⟩) (atomSpan ⟨6511,by decide⟩) (atomLeft ⟨6511,by decide⟩) (atomRight ⟨6511,by decide⟩) := by
  have hs : atomSpan ⟨6511,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6511,by decide⟩ = (⟨29583154621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6511,by decide⟩ = (⟨17120131,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6511_0_0j0
  · exact n6511_0_0j1
  · exact n6511_0_0j2
  · exact n6511_0_0j3
  · exact n6511_0_0j4
  · exact n6511_0_0j5
  · exact n6511_0_0j6
  · exact n6511_0_0j7
  · exact n6511_0_0j8
  · exact n6511_0_0j9
  · exact n6511_0_0j10
private theorem n6512_0_0j0 : SpanFeatureComponent (atomOwner ⟨6512,by decide⟩) 130 (⟨17120131,26214400,by decide,by decide⟩ : ℚ) (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6512_0_0v (by simp) n6512_0_0t0
private theorem n6512_0_0j1 : SpanFeatureComponent (atomOwner ⟨6512,by decide⟩) 130 (⟨17120131,26214400,by decide,by decide⟩ : ℚ) (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6512_0_0v (by simp) n6512_0_0t1
private theorem n6512_0_0j2 : SpanFeatureComponent (atomOwner ⟨6512,by decide⟩) 130 (⟨17120131,26214400,by decide,by decide⟩ : ℚ) (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6512_0_0v (by simp) n6512_0_0t2
private theorem n6512_0_0j3 : SpanFeatureComponent (atomOwner ⟨6512,by decide⟩) 130 (⟨17120131,26214400,by decide,by decide⟩ : ℚ) (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6512_0_0v (by simp) n6512_0_0t3
private theorem n6512_0_0j5 : SpanFeatureComponent (atomOwner ⟨6512,by decide⟩) 130 (⟨17120131,26214400,by decide,by decide⟩ : ℚ) (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6512_0_0v (by simp) n6512_0_0t5
private theorem n6512_0_0j6 : SpanFeatureComponent (atomOwner ⟨6512,by decide⟩) 130 (⟨17120131,26214400,by decide,by decide⟩ : ℚ) (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6512_0_0v (fun _ => activeSpan130) n6512_0_0t6
private theorem n6512_0_0j7 : SpanFeatureComponent (atomOwner ⟨6512,by decide⟩) 130 (⟨17120131,26214400,by decide,by decide⟩ : ℚ) (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6512_0_0v (by simp) n6512_0_0t7
private theorem n6512_0_0j8 : SpanFeatureComponent (atomOwner ⟨6512,by decide⟩) 130 (⟨17120131,26214400,by decide,by decide⟩ : ℚ) (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6512_0_0v (by simp) n6512_0_0t8
private theorem n6512_0_0j9 : SpanFeatureComponent (atomOwner ⟨6512,by decide⟩) 130 (⟨17120131,26214400,by decide,by decide⟩ : ℚ) (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6512_0_0v (by simp) n6512_0_0t9
private theorem n6512_0_0j4 : SpanFeatureComponent (atomOwner ⟨6512,by decide⟩) 130 (⟨17120131,26214400,by decide,by decide⟩ : ℚ) (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6512_valid endpointValue6513_valid endpointPass6512_4
private theorem n6512_0_0j10 : SpanFeatureComponent (atomOwner ⟨6512,by decide⟩) 130 (⟨17120131,26214400,by decide,by decide⟩ : ℚ) (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6512_valid endpointValue6513_valid endpointPass6512_10
theorem atomReplay6512 : Numerics.SpanFeatureBounds (atomOwner ⟨6512,by decide⟩) (atomSpan ⟨6512,by decide⟩) (atomLeft ⟨6512,by decide⟩) (atomRight ⟨6512,by decide⟩) := by
  have hs : atomSpan ⟨6512,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6512,by decide⟩ = (⟨17120131,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6512,by decide⟩ = (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6512_0_0j0
  · exact n6512_0_0j1
  · exact n6512_0_0j2
  · exact n6512_0_0j3
  · exact n6512_0_0j4
  · exact n6512_0_0j5
  · exact n6512_0_0j6
  · exact n6512_0_0j7
  · exact n6512_0_0j8
  · exact n6512_0_0j9
  · exact n6512_0_0j10
private theorem n6513_0_0j0 : SpanFeatureComponent (atomOwner ⟨6513,by decide⟩) 130 (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6513_0_0v (by simp) n6513_0_0t0
private theorem n6513_0_0j1 : SpanFeatureComponent (atomOwner ⟨6513,by decide⟩) 130 (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6513_0_0v (by simp) n6513_0_0t1
private theorem n6513_0_0j2 : SpanFeatureComponent (atomOwner ⟨6513,by decide⟩) 130 (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6513_0_0v (by simp) n6513_0_0t2
private theorem n6513_0_0j3 : SpanFeatureComponent (atomOwner ⟨6513,by decide⟩) 130 (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6513_0_0v (by simp) n6513_0_0t3
private theorem n6513_0_0j5 : SpanFeatureComponent (atomOwner ⟨6513,by decide⟩) 130 (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6513_0_0v (by simp) n6513_0_0t5
private theorem n6513_0_0j6 : SpanFeatureComponent (atomOwner ⟨6513,by decide⟩) 130 (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6513_0_0v (fun _ => activeSpan130) n6513_0_0t6
private theorem n6513_0_0j7 : SpanFeatureComponent (atomOwner ⟨6513,by decide⟩) 130 (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6513_0_0v (by simp) n6513_0_0t7
private theorem n6513_0_0j8 : SpanFeatureComponent (atomOwner ⟨6513,by decide⟩) 130 (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6513_0_0v (by simp) n6513_0_0t8
private theorem n6513_0_0j9 : SpanFeatureComponent (atomOwner ⟨6513,by decide⟩) 130 (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6513_0_0v (by simp) n6513_0_0t9
private theorem n6513_0_0j4 : SpanFeatureComponent (atomOwner ⟨6513,by decide⟩) 130 (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6513_valid endpointValue6514_valid endpointPass6513_4
private theorem n6513_0_0j10 : SpanFeatureComponent (atomOwner ⟨6513,by decide⟩) 130 (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6513_valid endpointValue6514_valid endpointPass6513_10
theorem atomReplay6513 : Numerics.SpanFeatureBounds (atomOwner ⟨6513,by decide⟩) (atomSpan ⟨6513,by decide⟩) (atomLeft ⟨6513,by decide⟩) (atomRight ⟨6513,by decide⟩) := by
  have hs : atomSpan ⟨6513,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6513,by decide⟩ = (⟨5916803551,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6513,by decide⟩ = (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6513_0_0j0
  · exact n6513_0_0j1
  · exact n6513_0_0j2
  · exact n6513_0_0j3
  · exact n6513_0_0j4
  · exact n6513_0_0j5
  · exact n6513_0_0j6
  · exact n6513_0_0j7
  · exact n6513_0_0j8
  · exact n6513_0_0j9
  · exact n6513_0_0j10
private theorem n6514_0_0j0 : SpanFeatureComponent (atomOwner ⟨6514,by decide⟩) 130 (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) (⟨43829451,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6514_0_0v (by simp) n6514_0_0t0
private theorem n6514_0_0j1 : SpanFeatureComponent (atomOwner ⟨6514,by decide⟩) 130 (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) (⟨43829451,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6514_0_0v (by simp) n6514_0_0t1
private theorem n6514_0_0j2 : SpanFeatureComponent (atomOwner ⟨6514,by decide⟩) 130 (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) (⟨43829451,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6514_0_0v (by simp) n6514_0_0t2
private theorem n6514_0_0j3 : SpanFeatureComponent (atomOwner ⟨6514,by decide⟩) 130 (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) (⟨43829451,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6514_0_0v (by simp) n6514_0_0t3
private theorem n6514_0_0j5 : SpanFeatureComponent (atomOwner ⟨6514,by decide⟩) 130 (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) (⟨43829451,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6514_0_0v (by simp) n6514_0_0t5
private theorem n6514_0_0j6 : SpanFeatureComponent (atomOwner ⟨6514,by decide⟩) 130 (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) (⟨43829451,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6514_0_0v (fun _ => activeSpan130) n6514_0_0t6
private theorem n6514_0_0j7 : SpanFeatureComponent (atomOwner ⟨6514,by decide⟩) 130 (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) (⟨43829451,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6514_0_0v (by simp) n6514_0_0t7
private theorem n6514_0_0j8 : SpanFeatureComponent (atomOwner ⟨6514,by decide⟩) 130 (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) (⟨43829451,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6514_0_0v (by simp) n6514_0_0t8
private theorem n6514_0_0j9 : SpanFeatureComponent (atomOwner ⟨6514,by decide⟩) 130 (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) (⟨43829451,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6514_0_0v (by simp) n6514_0_0t9
private theorem n6514_0_0j4 : SpanFeatureComponent (atomOwner ⟨6514,by decide⟩) 130 (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) (⟨43829451,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6514_valid endpointValue6515_valid endpointPass6514_4
private theorem n6514_0_0j10 : SpanFeatureComponent (atomOwner ⟨6514,by decide⟩) 130 (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) (⟨43829451,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6514_valid endpointValue6515_valid endpointPass6514_10
theorem atomReplay6514 : Numerics.SpanFeatureBounds (atomOwner ⟨6514,by decide⟩) (atomSpan ⟨6514,by decide⟩) (atomLeft ⟨6514,by decide⟩) (atomRight ⟨6514,by decide⟩) := by
  have hs : atomSpan ⟨6514,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6514,by decide⟩ = (⟨3698056097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6514,by decide⟩ = (⟨43829451,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6514_0_0j0
  · exact n6514_0_0j1
  · exact n6514_0_0j2
  · exact n6514_0_0j3
  · exact n6514_0_0j4
  · exact n6514_0_0j5
  · exact n6514_0_0j6
  · exact n6514_0_0j7
  · exact n6514_0_0j8
  · exact n6514_0_0j9
  · exact n6514_0_0j10
private theorem n6515_0_0j0 : SpanFeatureComponent (atomOwner ⟨6515,by decide⟩) 130 (⟨43829451,67108864,by decide,by decide⟩ : ℚ) (⟨112859,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6515_0_0v (by simp) n6515_0_0t0
private theorem n6515_0_0j1 : SpanFeatureComponent (atomOwner ⟨6515,by decide⟩) 130 (⟨43829451,67108864,by decide,by decide⟩ : ℚ) (⟨112859,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6515_0_0v (by simp) n6515_0_0t1
private theorem n6515_0_0j2 : SpanFeatureComponent (atomOwner ⟨6515,by decide⟩) 130 (⟨43829451,67108864,by decide,by decide⟩ : ℚ) (⟨112859,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6515_0_0v (by simp) n6515_0_0t2
private theorem n6515_0_0j3 : SpanFeatureComponent (atomOwner ⟨6515,by decide⟩) 130 (⟨43829451,67108864,by decide,by decide⟩ : ℚ) (⟨112859,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6515_0_0v (by simp) n6515_0_0t3
private theorem n6515_0_0j5 : SpanFeatureComponent (atomOwner ⟨6515,by decide⟩) 130 (⟨43829451,67108864,by decide,by decide⟩ : ℚ) (⟨112859,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6515_0_0v (by simp) n6515_0_0t5
private theorem n6515_0_0j6 : SpanFeatureComponent (atomOwner ⟨6515,by decide⟩) 130 (⟨43829451,67108864,by decide,by decide⟩ : ℚ) (⟨112859,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6515_0_0v (fun _ => activeSpan130) n6515_0_0t6
private theorem n6515_0_0j7 : SpanFeatureComponent (atomOwner ⟨6515,by decide⟩) 130 (⟨43829451,67108864,by decide,by decide⟩ : ℚ) (⟨112859,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6515_0_0v (by simp) n6515_0_0t7
private theorem n6515_0_0j8 : SpanFeatureComponent (atomOwner ⟨6515,by decide⟩) 130 (⟨43829451,67108864,by decide,by decide⟩ : ℚ) (⟨112859,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6515_0_0v (by simp) n6515_0_0t8
private theorem n6515_0_0j9 : SpanFeatureComponent (atomOwner ⟨6515,by decide⟩) 130 (⟨43829451,67108864,by decide,by decide⟩ : ℚ) (⟨112859,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6515_0_0v (by simp) n6515_0_0t9
private theorem n6515_0_0j4 : SpanFeatureComponent (atomOwner ⟨6515,by decide⟩) 130 (⟨43829451,67108864,by decide,by decide⟩ : ℚ) (⟨112859,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6515_valid endpointValue6516_valid endpointPass6515_4
private theorem n6515_0_0j10 : SpanFeatureComponent (atomOwner ⟨6515,by decide⟩) 130 (⟨43829451,67108864,by decide,by decide⟩ : ℚ) (⟨112859,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6515_valid endpointValue6516_valid endpointPass6515_10
theorem atomReplay6515 : Numerics.SpanFeatureBounds (atomOwner ⟨6515,by decide⟩) (atomSpan ⟨6515,by decide⟩) (atomLeft ⟨6515,by decide⟩) (atomRight ⟨6515,by decide⟩) := by
  have hs : atomSpan ⟨6515,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6515,by decide⟩ = (⟨43829451,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6515,by decide⟩ = (⟨112859,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6515_0_0j0
  · exact n6515_0_0j1
  · exact n6515_0_0j2
  · exact n6515_0_0j3
  · exact n6515_0_0j4
  · exact n6515_0_0j5
  · exact n6515_0_0j6
  · exact n6515_0_0j7
  · exact n6515_0_0j8
  · exact n6515_0_0j9
  · exact n6515_0_0j10
private theorem n6516_0_0j0 : SpanFeatureComponent (atomOwner ⟨6516,by decide⟩) 130 (⟨112859,172800,by decide,by decide⟩ : ℚ) (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6516_0_0v (by simp) n6516_0_0t0
private theorem n6516_0_0j1 : SpanFeatureComponent (atomOwner ⟨6516,by decide⟩) 130 (⟨112859,172800,by decide,by decide⟩ : ℚ) (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6516_0_0v (by simp) n6516_0_0t1
private theorem n6516_0_0j2 : SpanFeatureComponent (atomOwner ⟨6516,by decide⟩) 130 (⟨112859,172800,by decide,by decide⟩ : ℚ) (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6516_0_0v (by simp) n6516_0_0t2
private theorem n6516_0_0j3 : SpanFeatureComponent (atomOwner ⟨6516,by decide⟩) 130 (⟨112859,172800,by decide,by decide⟩ : ℚ) (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6516_0_0v (by simp) n6516_0_0t3
private theorem n6516_0_0j5 : SpanFeatureComponent (atomOwner ⟨6516,by decide⟩) 130 (⟨112859,172800,by decide,by decide⟩ : ℚ) (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6516_0_0v (by simp) n6516_0_0t5
private theorem n6516_0_0j6 : SpanFeatureComponent (atomOwner ⟨6516,by decide⟩) 130 (⟨112859,172800,by decide,by decide⟩ : ℚ) (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6516_0_0v (fun _ => activeSpan130) n6516_0_0t6
private theorem n6516_0_0j7 : SpanFeatureComponent (atomOwner ⟨6516,by decide⟩) 130 (⟨112859,172800,by decide,by decide⟩ : ℚ) (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6516_0_0v (by simp) n6516_0_0t7
private theorem n6516_0_0j8 : SpanFeatureComponent (atomOwner ⟨6516,by decide⟩) 130 (⟨112859,172800,by decide,by decide⟩ : ℚ) (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6516_0_0v (by simp) n6516_0_0t8
private theorem n6516_0_0j9 : SpanFeatureComponent (atomOwner ⟨6516,by decide⟩) 130 (⟨112859,172800,by decide,by decide⟩ : ℚ) (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6516_0_0v (by simp) n6516_0_0t9
private theorem n6516_0_0j4 : SpanFeatureComponent (atomOwner ⟨6516,by decide⟩) 130 (⟨112859,172800,by decide,by decide⟩ : ℚ) (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6516_valid endpointValue6517_valid endpointPass6516_4
private theorem n6516_0_0j10 : SpanFeatureComponent (atomOwner ⟨6516,by decide⟩) 130 (⟨112859,172800,by decide,by decide⟩ : ℚ) (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6516_valid endpointValue6517_valid endpointPass6516_10
theorem atomReplay6516 : Numerics.SpanFeatureBounds (atomOwner ⟨6516,by decide⟩) (atomSpan ⟨6516,by decide⟩) (atomLeft ⟨6516,by decide⟩) (atomRight ⟨6516,by decide⟩) := by
  have hs : atomSpan ⟨6516,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6516,by decide⟩ = (⟨112859,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6516,by decide⟩ = (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6516_0_0j0
  · exact n6516_0_0j1
  · exact n6516_0_0j2
  · exact n6516_0_0j3
  · exact n6516_0_0j4
  · exact n6516_0_0j5
  · exact n6516_0_0j6
  · exact n6516_0_0j7
  · exact n6516_0_0j8
  · exact n6516_0_0j9
  · exact n6516_0_0j10
private theorem n6517_0_0j0 : SpanFeatureComponent (atomOwner ⟨6517,by decide⟩) 130 (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) (⟨27394601,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6517_0_0v (by simp) n6517_0_0t0
private theorem n6517_0_0j1 : SpanFeatureComponent (atomOwner ⟨6517,by decide⟩) 130 (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) (⟨27394601,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6517_0_0v (by simp) n6517_0_0t1
private theorem n6517_0_0j2 : SpanFeatureComponent (atomOwner ⟨6517,by decide⟩) 130 (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) (⟨27394601,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6517_0_0v (by simp) n6517_0_0t2
private theorem n6517_0_0j3 : SpanFeatureComponent (atomOwner ⟨6517,by decide⟩) 130 (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) (⟨27394601,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6517_0_0v (by simp) n6517_0_0t3
private theorem n6517_0_0j5 : SpanFeatureComponent (atomOwner ⟨6517,by decide⟩) 130 (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) (⟨27394601,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6517_0_0v (by simp) n6517_0_0t5
private theorem n6517_0_0j6 : SpanFeatureComponent (atomOwner ⟨6517,by decide⟩) 130 (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) (⟨27394601,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6517_0_0v (fun _ => activeSpan130) n6517_0_0t6
private theorem n6517_0_0j7 : SpanFeatureComponent (atomOwner ⟨6517,by decide⟩) 130 (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) (⟨27394601,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6517_0_0v (by simp) n6517_0_0t7
private theorem n6517_0_0j8 : SpanFeatureComponent (atomOwner ⟨6517,by decide⟩) 130 (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) (⟨27394601,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6517_0_0v (by simp) n6517_0_0t8
private theorem n6517_0_0j9 : SpanFeatureComponent (atomOwner ⟨6517,by decide⟩) 130 (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) (⟨27394601,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6517_0_0v (by simp) n6517_0_0t9
private theorem n6517_0_0j4 : SpanFeatureComponent (atomOwner ⟨6517,by decide⟩) 130 (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) (⟨27394601,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6517_valid endpointValue6518_valid endpointPass6517_4
private theorem n6517_0_0j10 : SpanFeatureComponent (atomOwner ⟨6517,by decide⟩) 130 (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) (⟨27394601,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6517_valid endpointValue6518_valid endpointPass6517_10
theorem atomReplay6517 : Numerics.SpanFeatureBounds (atomOwner ⟨6517,by decide⟩) (atomSpan ⟨6517,by decide⟩) (atomLeft ⟨6517,by decide⟩) (atomRight ⟨6517,by decide⟩) := by
  have hs : atomSpan ⟨6517,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6517,by decide⟩ = (⟨29585739583,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6517,by decide⟩ = (⟨27394601,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6517_0_0j0
  · exact n6517_0_0j1
  · exact n6517_0_0j2
  · exact n6517_0_0j3
  · exact n6517_0_0j4
  · exact n6517_0_0j5
  · exact n6517_0_0j6
  · exact n6517_0_0j7
  · exact n6517_0_0j8
  · exact n6517_0_0j9
  · exact n6517_0_0j10
private theorem n6518_0_0j0 : SpanFeatureComponent (atomOwner ⟨6518,by decide⟩) 130 (⟨27394601,41943040,by decide,by decide⟩ : ℚ) (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6518_0_0v (by simp) n6518_0_0t0
private theorem n6518_0_0j1 : SpanFeatureComponent (atomOwner ⟨6518,by decide⟩) 130 (⟨27394601,41943040,by decide,by decide⟩ : ℚ) (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6518_0_0v (by simp) n6518_0_0t1
private theorem n6518_0_0j2 : SpanFeatureComponent (atomOwner ⟨6518,by decide⟩) 130 (⟨27394601,41943040,by decide,by decide⟩ : ℚ) (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6518_0_0v (by simp) n6518_0_0t2
private theorem n6518_0_0j3 : SpanFeatureComponent (atomOwner ⟨6518,by decide⟩) 130 (⟨27394601,41943040,by decide,by decide⟩ : ℚ) (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6518_0_0v (by simp) n6518_0_0t3
private theorem n6518_0_0j5 : SpanFeatureComponent (atomOwner ⟨6518,by decide⟩) 130 (⟨27394601,41943040,by decide,by decide⟩ : ℚ) (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6518_0_0v (by simp) n6518_0_0t5
private theorem n6518_0_0j6 : SpanFeatureComponent (atomOwner ⟨6518,by decide⟩) 130 (⟨27394601,41943040,by decide,by decide⟩ : ℚ) (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6518_0_0v (fun _ => activeSpan130) n6518_0_0t6
private theorem n6518_0_0j7 : SpanFeatureComponent (atomOwner ⟨6518,by decide⟩) 130 (⟨27394601,41943040,by decide,by decide⟩ : ℚ) (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6518_0_0v (by simp) n6518_0_0t7
private theorem n6518_0_0j8 : SpanFeatureComponent (atomOwner ⟨6518,by decide⟩) 130 (⟨27394601,41943040,by decide,by decide⟩ : ℚ) (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6518_0_0v (by simp) n6518_0_0t8
private theorem n6518_0_0j9 : SpanFeatureComponent (atomOwner ⟨6518,by decide⟩) 130 (⟨27394601,41943040,by decide,by decide⟩ : ℚ) (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6518_0_0v (by simp) n6518_0_0t9
private theorem n6518_0_0j4 : SpanFeatureComponent (atomOwner ⟨6518,by decide⟩) 130 (⟨27394601,41943040,by decide,by decide⟩ : ℚ) (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6518_valid endpointValue6519_valid endpointPass6518_4
private theorem n6518_0_0j10 : SpanFeatureComponent (atomOwner ⟨6518,by decide⟩) 130 (⟨27394601,41943040,by decide,by decide⟩ : ℚ) (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6518_valid endpointValue6519_valid endpointPass6518_10
theorem atomReplay6518 : Numerics.SpanFeatureBounds (atomOwner ⟨6518,by decide⟩) (atomSpan ⟨6518,by decide⟩) (atomLeft ⟨6518,by decide⟩) (atomRight ⟨6518,by decide⟩) := by
  have hs : atomSpan ⟨6518,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6518,by decide⟩ = (⟨27394601,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6518,by decide⟩ = (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6518_0_0j0
  · exact n6518_0_0j1
  · exact n6518_0_0j2
  · exact n6518_0_0j3
  · exact n6518_0_0j4
  · exact n6518_0_0j5
  · exact n6518_0_0j6
  · exact n6518_0_0j7
  · exact n6518_0_0j8
  · exact n6518_0_0j9
  · exact n6518_0_0j10
private theorem n6519_0_0j0 : SpanFeatureComponent (atomOwner ⟨6519,by decide⟩) 130 (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) (⟨92459459,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6519_0_0v (by simp) n6519_0_0t0
private theorem n6519_0_0j1 : SpanFeatureComponent (atomOwner ⟨6519,by decide⟩) 130 (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) (⟨92459459,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6519_0_0v (by simp) n6519_0_0t1
private theorem n6519_0_0j2 : SpanFeatureComponent (atomOwner ⟨6519,by decide⟩) 130 (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) (⟨92459459,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6519_0_0v (by simp) n6519_0_0t2
private theorem n6519_0_0j3 : SpanFeatureComponent (atomOwner ⟨6519,by decide⟩) 130 (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) (⟨92459459,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6519_0_0v (by simp) n6519_0_0t3
private theorem n6519_0_0j5 : SpanFeatureComponent (atomOwner ⟨6519,by decide⟩) 130 (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) (⟨92459459,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6519_0_0v (by simp) n6519_0_0t5
private theorem n6519_0_0j6 : SpanFeatureComponent (atomOwner ⟨6519,by decide⟩) 130 (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) (⟨92459459,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6519_0_0v (fun _ => activeSpan130) n6519_0_0t6
private theorem n6519_0_0j7 : SpanFeatureComponent (atomOwner ⟨6519,by decide⟩) 130 (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) (⟨92459459,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6519_0_0v (by simp) n6519_0_0t7
private theorem n6519_0_0j8 : SpanFeatureComponent (atomOwner ⟨6519,by decide⟩) 130 (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) (⟨92459459,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6519_0_0v (by simp) n6519_0_0t8
private theorem n6519_0_0j9 : SpanFeatureComponent (atomOwner ⟨6519,by decide⟩) 130 (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) (⟨92459459,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6519_0_0v (by simp) n6519_0_0t9
private theorem n6519_0_0j4 : SpanFeatureComponent (atomOwner ⟨6519,by decide⟩) 130 (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) (⟨92459459,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6519_valid endpointValue6520_valid endpointPass6519_4
private theorem n6519_0_0j10 : SpanFeatureComponent (atomOwner ⟨6519,by decide⟩) 130 (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) (⟨92459459,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6519_valid endpointValue6520_valid endpointPass6519_10
theorem atomReplay6519 : Numerics.SpanFeatureBounds (atomOwner ⟨6519,by decide⟩) (atomSpan ⟨6519,by decide⟩) (atomLeft ⟨6519,by decide⟩) (atomRight ⟨6519,by decide⟩) := by
  have hs : atomSpan ⟨6519,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6519,by decide⟩ = (⟨29586598181,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6519,by decide⟩ = (⟨92459459,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6519_0_0j0
  · exact n6519_0_0j1
  · exact n6519_0_0j2
  · exact n6519_0_0j3
  · exact n6519_0_0j4
  · exact n6519_0_0j5
  · exact n6519_0_0j6
  · exact n6519_0_0j7
  · exact n6519_0_0j8
  · exact n6519_0_0j9
  · exact n6519_0_0j10
private theorem n6520_0_0j0 : SpanFeatureComponent (atomOwner ⟨6520,by decide⟩) 130 (⟨92459459,141557760,by decide,by decide⟩ : ℚ) (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6520_0_0v (by simp) n6520_0_0t0
private theorem n6520_0_0j1 : SpanFeatureComponent (atomOwner ⟨6520,by decide⟩) 130 (⟨92459459,141557760,by decide,by decide⟩ : ℚ) (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6520_0_0v (by simp) n6520_0_0t1
private theorem n6520_0_0j2 : SpanFeatureComponent (atomOwner ⟨6520,by decide⟩) 130 (⟨92459459,141557760,by decide,by decide⟩ : ℚ) (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6520_0_0v (by simp) n6520_0_0t2
private theorem n6520_0_0j3 : SpanFeatureComponent (atomOwner ⟨6520,by decide⟩) 130 (⟨92459459,141557760,by decide,by decide⟩ : ℚ) (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6520_0_0v (by simp) n6520_0_0t3
private theorem n6520_0_0j5 : SpanFeatureComponent (atomOwner ⟨6520,by decide⟩) 130 (⟨92459459,141557760,by decide,by decide⟩ : ℚ) (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6520_0_0v (by simp) n6520_0_0t5
private theorem n6520_0_0j6 : SpanFeatureComponent (atomOwner ⟨6520,by decide⟩) 130 (⟨92459459,141557760,by decide,by decide⟩ : ℚ) (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6520_0_0v (fun _ => activeSpan130) n6520_0_0t6
private theorem n6520_0_0j7 : SpanFeatureComponent (atomOwner ⟨6520,by decide⟩) 130 (⟨92459459,141557760,by decide,by decide⟩ : ℚ) (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6520_0_0v (by simp) n6520_0_0t7
private theorem n6520_0_0j8 : SpanFeatureComponent (atomOwner ⟨6520,by decide⟩) 130 (⟨92459459,141557760,by decide,by decide⟩ : ℚ) (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6520_0_0v (by simp) n6520_0_0t8
private theorem n6520_0_0j9 : SpanFeatureComponent (atomOwner ⟨6520,by decide⟩) 130 (⟨92459459,141557760,by decide,by decide⟩ : ℚ) (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6520_0_0v (by simp) n6520_0_0t9
private theorem n6520_0_0j4 : SpanFeatureComponent (atomOwner ⟨6520,by decide⟩) 130 (⟨92459459,141557760,by decide,by decide⟩ : ℚ) (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6520_valid endpointValue6521_valid endpointPass6520_4
private theorem n6520_0_0j10 : SpanFeatureComponent (atomOwner ⟨6520,by decide⟩) 130 (⟨92459459,141557760,by decide,by decide⟩ : ℚ) (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6520_valid endpointValue6521_valid endpointPass6520_10
theorem atomReplay6520 : Numerics.SpanFeatureBounds (atomOwner ⟨6520,by decide⟩) (atomSpan ⟨6520,by decide⟩) (atomLeft ⟨6520,by decide⟩) (atomRight ⟨6520,by decide⟩) := by
  have hs : atomSpan ⟨6520,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6520,by decide⟩ = (⟨92459459,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6520,by decide⟩ = (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6520_0_0j0
  · exact n6520_0_0j1
  · exact n6520_0_0j2
  · exact n6520_0_0j3
  · exact n6520_0_0j4
  · exact n6520_0_0j5
  · exact n6520_0_0j6
  · exact n6520_0_0j7
  · exact n6520_0_0j8
  · exact n6520_0_0j9
  · exact n6520_0_0j10
private theorem n6521_0_0j0 : SpanFeatureComponent (atomOwner ⟨6521,by decide⟩) 130 (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6521_0_0v (by simp) n6521_0_0t0
private theorem n6521_0_0j1 : SpanFeatureComponent (atomOwner ⟨6521,by decide⟩) 130 (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6521_0_0v (by simp) n6521_0_0t1
private theorem n6521_0_0j2 : SpanFeatureComponent (atomOwner ⟨6521,by decide⟩) 130 (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6521_0_0v (by simp) n6521_0_0t2
private theorem n6521_0_0j3 : SpanFeatureComponent (atomOwner ⟨6521,by decide⟩) 130 (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6521_0_0v (by simp) n6521_0_0t3
private theorem n6521_0_0j5 : SpanFeatureComponent (atomOwner ⟨6521,by decide⟩) 130 (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6521_0_0v (by simp) n6521_0_0t5
private theorem n6521_0_0j6 : SpanFeatureComponent (atomOwner ⟨6521,by decide⟩) 130 (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6521_0_0v (fun _ => activeSpan130) n6521_0_0t6
private theorem n6521_0_0j7 : SpanFeatureComponent (atomOwner ⟨6521,by decide⟩) 130 (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6521_0_0v (by simp) n6521_0_0t7
private theorem n6521_0_0j8 : SpanFeatureComponent (atomOwner ⟨6521,by decide⟩) 130 (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6521_0_0v (by simp) n6521_0_0t8
private theorem n6521_0_0j9 : SpanFeatureComponent (atomOwner ⟨6521,by decide⟩) 130 (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6521_0_0v (by simp) n6521_0_0t9
private theorem n6521_0_0j4 : SpanFeatureComponent (atomOwner ⟨6521,by decide⟩) 130 (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6521_valid endpointValue6522_valid endpointPass6521_4
private theorem n6521_0_0j10 : SpanFeatureComponent (atomOwner ⟨6521,by decide⟩) 130 (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6521_valid endpointValue6522_valid endpointPass6521_10
theorem atomReplay6521 : Numerics.SpanFeatureBounds (atomOwner ⟨6521,by decide⟩) (atomSpan ⟨6521,by decide⟩) (atomLeft ⟨6521,by decide⟩) (atomRight ⟨6521,by decide⟩) := by
  have hs : atomSpan ⟨6521,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6521,by decide⟩ = (⟨1095831673,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6521,by decide⟩ = (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6521_0_0j0
  · exact n6521_0_0j1
  · exact n6521_0_0j2
  · exact n6521_0_0j3
  · exact n6521_0_0j4
  · exact n6521_0_0j5
  · exact n6521_0_0j6
  · exact n6521_0_0j7
  · exact n6521_0_0j8
  · exact n6521_0_0j9
  · exact n6521_0_0j10
private theorem n6522_0_0j0 : SpanFeatureComponent (atomOwner ⟨6522,by decide⟩) 130 (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6522_0_0v (by simp) n6522_0_0t0
private theorem n6522_0_0j1 : SpanFeatureComponent (atomOwner ⟨6522,by decide⟩) 130 (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6522_0_0v (by simp) n6522_0_0t1
private theorem n6522_0_0j2 : SpanFeatureComponent (atomOwner ⟨6522,by decide⟩) 130 (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6522_0_0v (by simp) n6522_0_0t2
private theorem n6522_0_0j3 : SpanFeatureComponent (atomOwner ⟨6522,by decide⟩) 130 (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6522_0_0v (by simp) n6522_0_0t3
private theorem n6522_0_0j5 : SpanFeatureComponent (atomOwner ⟨6522,by decide⟩) 130 (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6522_0_0v (by simp) n6522_0_0t5
private theorem n6522_0_0j6 : SpanFeatureComponent (atomOwner ⟨6522,by decide⟩) 130 (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6522_0_0v (fun _ => activeSpan130) n6522_0_0t6
private theorem n6522_0_0j7 : SpanFeatureComponent (atomOwner ⟨6522,by decide⟩) 130 (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6522_0_0v (by simp) n6522_0_0t7
private theorem n6522_0_0j8 : SpanFeatureComponent (atomOwner ⟨6522,by decide⟩) 130 (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6522_0_0v (by simp) n6522_0_0t8
private theorem n6522_0_0j9 : SpanFeatureComponent (atomOwner ⟨6522,by decide⟩) 130 (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6522_0_0v (by simp) n6522_0_0t9
private theorem n6522_0_0j4 : SpanFeatureComponent (atomOwner ⟨6522,by decide⟩) 130 (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6522_valid endpointValue6523_valid endpointPass6522_4
private theorem n6522_0_0j10 : SpanFeatureComponent (atomOwner ⟨6522,by decide⟩) 130 (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6522_valid endpointValue6523_valid endpointPass6522_10
theorem atomReplay6522 : Numerics.SpanFeatureBounds (atomOwner ⟨6522,by decide⟩) (atomSpan ⟨6522,by decide⟩) (atomLeft ⟨6522,by decide⟩) (atomRight ⟨6522,by decide⟩) := by
  have hs : atomSpan ⟨6522,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6522,by decide⟩ = (⟨3698485381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6522,by decide⟩ = (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6522_0_0j0
  · exact n6522_0_0j1
  · exact n6522_0_0j2
  · exact n6522_0_0j3
  · exact n6522_0_0j4
  · exact n6522_0_0j5
  · exact n6522_0_0j6
  · exact n6522_0_0j7
  · exact n6522_0_0j8
  · exact n6522_0_0j9
  · exact n6522_0_0j10
private theorem n6523_0_0j0 : SpanFeatureComponent (atomOwner ⟨6523,by decide⟩) 130 (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) (⟨2140389,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6523_0_0v (by simp) n6523_0_0t0
private theorem n6523_0_0j1 : SpanFeatureComponent (atomOwner ⟨6523,by decide⟩) 130 (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) (⟨2140389,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6523_0_0v (by simp) n6523_0_0t1
private theorem n6523_0_0j2 : SpanFeatureComponent (atomOwner ⟨6523,by decide⟩) 130 (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) (⟨2140389,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6523_0_0v (by simp) n6523_0_0t2
private theorem n6523_0_0j3 : SpanFeatureComponent (atomOwner ⟨6523,by decide⟩) 130 (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) (⟨2140389,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6523_0_0v (by simp) n6523_0_0t3
private theorem n6523_0_0j5 : SpanFeatureComponent (atomOwner ⟨6523,by decide⟩) 130 (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) (⟨2140389,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6523_0_0v (by simp) n6523_0_0t5
private theorem n6523_0_0j6 : SpanFeatureComponent (atomOwner ⟨6523,by decide⟩) 130 (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) (⟨2140389,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6523_0_0v (fun _ => activeSpan130) n6523_0_0t6
private theorem n6523_0_0j7 : SpanFeatureComponent (atomOwner ⟨6523,by decide⟩) 130 (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) (⟨2140389,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6523_0_0v (by simp) n6523_0_0t7
private theorem n6523_0_0j8 : SpanFeatureComponent (atomOwner ⟨6523,by decide⟩) 130 (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) (⟨2140389,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6523_0_0v (by simp) n6523_0_0t8
private theorem n6523_0_0j9 : SpanFeatureComponent (atomOwner ⟨6523,by decide⟩) 130 (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) (⟨2140389,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6523_0_0v (by simp) n6523_0_0t9
private theorem n6523_0_0j4 : SpanFeatureComponent (atomOwner ⟨6523,by decide⟩) 130 (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) (⟨2140389,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6523_valid endpointValue6524_valid endpointPass6523_4
private theorem n6523_0_0j10 : SpanFeatureComponent (atomOwner ⟨6523,by decide⟩) 130 (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) (⟨2140389,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6523_valid endpointValue6524_valid endpointPass6523_10
theorem atomReplay6523 : Numerics.SpanFeatureBounds (atomOwner ⟨6523,by decide⟩) (atomSpan ⟨6523,by decide⟩) (atomLeft ⟨6523,by decide⟩) (atomRight ⟨6523,by decide⟩) := by
  have hs : atomSpan ⟨6523,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6523,by decide⟩ = (⟨5917662101,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6523,by decide⟩ = (⟨2140389,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6523_0_0j0
  · exact n6523_0_0j1
  · exact n6523_0_0j2
  · exact n6523_0_0j3
  · exact n6523_0_0j4
  · exact n6523_0_0j5
  · exact n6523_0_0j6
  · exact n6523_0_0j7
  · exact n6523_0_0j8
  · exact n6523_0_0j9
  · exact n6523_0_0j10
private theorem n6524_0_0j0 : SpanFeatureComponent (atomOwner ⟨6524,by decide⟩) 130 (⟨2140389,3276800,by decide,by decide⟩ : ℚ) (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6524_0_0v (by simp) n6524_0_0t0
private theorem n6524_0_0j1 : SpanFeatureComponent (atomOwner ⟨6524,by decide⟩) 130 (⟨2140389,3276800,by decide,by decide⟩ : ℚ) (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6524_0_0v (by simp) n6524_0_0t1
private theorem n6524_0_0j2 : SpanFeatureComponent (atomOwner ⟨6524,by decide⟩) 130 (⟨2140389,3276800,by decide,by decide⟩ : ℚ) (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6524_0_0v (by simp) n6524_0_0t2
private theorem n6524_0_0j3 : SpanFeatureComponent (atomOwner ⟨6524,by decide⟩) 130 (⟨2140389,3276800,by decide,by decide⟩ : ℚ) (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6524_0_0v (by simp) n6524_0_0t3
private theorem n6524_0_0j5 : SpanFeatureComponent (atomOwner ⟨6524,by decide⟩) 130 (⟨2140389,3276800,by decide,by decide⟩ : ℚ) (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6524_0_0v (by simp) n6524_0_0t5
private theorem n6524_0_0j6 : SpanFeatureComponent (atomOwner ⟨6524,by decide⟩) 130 (⟨2140389,3276800,by decide,by decide⟩ : ℚ) (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6524_0_0v (fun _ => activeSpan130) n6524_0_0t6
private theorem n6524_0_0j7 : SpanFeatureComponent (atomOwner ⟨6524,by decide⟩) 130 (⟨2140389,3276800,by decide,by decide⟩ : ℚ) (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6524_0_0v (by simp) n6524_0_0t7
private theorem n6524_0_0j8 : SpanFeatureComponent (atomOwner ⟨6524,by decide⟩) 130 (⟨2140389,3276800,by decide,by decide⟩ : ℚ) (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6524_0_0v (by simp) n6524_0_0t8
private theorem n6524_0_0j9 : SpanFeatureComponent (atomOwner ⟨6524,by decide⟩) 130 (⟨2140389,3276800,by decide,by decide⟩ : ℚ) (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6524_0_0v (by simp) n6524_0_0t9
private theorem n6524_0_0j4 : SpanFeatureComponent (atomOwner ⟨6524,by decide⟩) 130 (⟨2140389,3276800,by decide,by decide⟩ : ℚ) (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6524_valid endpointValue6525_valid endpointPass6524_4
private theorem n6524_0_0j10 : SpanFeatureComponent (atomOwner ⟨6524,by decide⟩) 130 (⟨2140389,3276800,by decide,by decide⟩ : ℚ) (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6524_valid endpointValue6525_valid endpointPass6524_10
theorem atomReplay6524 : Numerics.SpanFeatureBounds (atomOwner ⟨6524,by decide⟩) (atomSpan ⟨6524,by decide⟩) (atomLeft ⟨6524,by decide⟩) (atomRight ⟨6524,by decide⟩) := by
  have hs : atomSpan ⟨6524,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6524,by decide⟩ = (⟨2140389,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6524,by decide⟩ = (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6524_0_0j0
  · exact n6524_0_0j1
  · exact n6524_0_0j2
  · exact n6524_0_0j3
  · exact n6524_0_0j4
  · exact n6524_0_0j5
  · exact n6524_0_0j6
  · exact n6524_0_0j7
  · exact n6524_0_0j8
  · exact n6524_0_0j9
  · exact n6524_0_0j10
private theorem n6525_0_0j0 : SpanFeatureComponent (atomOwner ⟨6525,by decide⟩) 130 (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6525_0_0v (by simp) n6525_0_0t0
private theorem n6525_0_0j1 : SpanFeatureComponent (atomOwner ⟨6525,by decide⟩) 130 (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6525_0_0v (by simp) n6525_0_0t1
private theorem n6525_0_0j2 : SpanFeatureComponent (atomOwner ⟨6525,by decide⟩) 130 (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6525_0_0v (by simp) n6525_0_0t2
private theorem n6525_0_0j3 : SpanFeatureComponent (atomOwner ⟨6525,by decide⟩) 130 (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6525_0_0v (by simp) n6525_0_0t3
private theorem n6525_0_0j5 : SpanFeatureComponent (atomOwner ⟨6525,by decide⟩) 130 (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6525_0_0v (by simp) n6525_0_0t5
private theorem n6525_0_0j6 : SpanFeatureComponent (atomOwner ⟨6525,by decide⟩) 130 (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6525_0_0v (fun _ => activeSpan130) n6525_0_0t6
private theorem n6525_0_0j7 : SpanFeatureComponent (atomOwner ⟨6525,by decide⟩) 130 (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6525_0_0v (by simp) n6525_0_0t7
private theorem n6525_0_0j8 : SpanFeatureComponent (atomOwner ⟨6525,by decide⟩) 130 (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6525_0_0v (by simp) n6525_0_0t8
private theorem n6525_0_0j9 : SpanFeatureComponent (atomOwner ⟨6525,by decide⟩) 130 (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6525_0_0v (by simp) n6525_0_0t9
private theorem n6525_0_0j4 : SpanFeatureComponent (atomOwner ⟨6525,by decide⟩) 130 (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6525_valid endpointValue6526_valid endpointPass6525_4
private theorem n6525_0_0j10 : SpanFeatureComponent (atomOwner ⟨6525,by decide⟩) 130 (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6525_valid endpointValue6526_valid endpointPass6525_10
theorem atomReplay6525 : Numerics.SpanFeatureBounds (atomOwner ⟨6525,by decide⟩) (atomSpan ⟨6525,by decide⟩) (atomLeft ⟨6525,by decide⟩) (atomRight ⟨6525,by decide⟩) := by
  have hs : atomSpan ⟨6525,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6525,by decide⟩ = (⟨5917832827,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6525,by decide⟩ = (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6525_0_0j0
  · exact n6525_0_0j1
  · exact n6525_0_0j2
  · exact n6525_0_0j3
  · exact n6525_0_0j4
  · exact n6525_0_0j5
  · exact n6525_0_0j6
  · exact n6525_0_0j7
  · exact n6525_0_0j8
  · exact n6525_0_0j9
  · exact n6525_0_0j10
private theorem n6526_0_0j0 : SpanFeatureComponent (atomOwner ⟨6526,by decide⟩) 130 (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6526_0_0v (by simp) n6526_0_0t0
private theorem n6526_0_0j1 : SpanFeatureComponent (atomOwner ⟨6526,by decide⟩) 130 (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6526_0_0v (by simp) n6526_0_0t1
private theorem n6526_0_0j2 : SpanFeatureComponent (atomOwner ⟨6526,by decide⟩) 130 (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6526_0_0v (by simp) n6526_0_0t2
private theorem n6526_0_0j3 : SpanFeatureComponent (atomOwner ⟨6526,by decide⟩) 130 (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6526_0_0v (by simp) n6526_0_0t3
private theorem n6526_0_0j5 : SpanFeatureComponent (atomOwner ⟨6526,by decide⟩) 130 (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6526_0_0v (by simp) n6526_0_0t5
private theorem n6526_0_0j6 : SpanFeatureComponent (atomOwner ⟨6526,by decide⟩) 130 (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6526_0_0v (fun _ => activeSpan130) n6526_0_0t6
private theorem n6526_0_0j7 : SpanFeatureComponent (atomOwner ⟨6526,by decide⟩) 130 (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6526_0_0v (by simp) n6526_0_0t7
private theorem n6526_0_0j8 : SpanFeatureComponent (atomOwner ⟨6526,by decide⟩) 130 (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6526_0_0v (by simp) n6526_0_0t8
private theorem n6526_0_0j9 : SpanFeatureComponent (atomOwner ⟨6526,by decide⟩) 130 (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6526_0_0v (by simp) n6526_0_0t9
private theorem n6526_0_0j4 : SpanFeatureComponent (atomOwner ⟨6526,by decide⟩) 130 (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6526_valid endpointValue6527_valid endpointPass6526_4
private theorem n6526_0_0j10 : SpanFeatureComponent (atomOwner ⟨6526,by decide⟩) 130 (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6526_valid endpointValue6527_valid endpointPass6526_10
theorem atomReplay6526 : Numerics.SpanFeatureBounds (atomOwner ⟨6526,by decide⟩) (atomSpan ⟨6526,by decide⟩) (atomLeft ⟨6526,by decide⟩) (atomRight ⟨6526,by decide⟩) := by
  have hs : atomSpan ⟨6526,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6526,by decide⟩ = (⟨3698698787,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6526,by decide⟩ = (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6526_0_0j0
  · exact n6526_0_0j1
  · exact n6526_0_0j2
  · exact n6526_0_0j3
  · exact n6526_0_0j4
  · exact n6526_0_0j5
  · exact n6526_0_0j6
  · exact n6526_0_0j7
  · exact n6526_0_0j8
  · exact n6526_0_0j9
  · exact n6526_0_0j10
private theorem n6527_0_0j0 : SpanFeatureComponent (atomOwner ⟨6527,by decide⟩) 130 (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) (⟨92470129,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6527_0_0v (by simp) n6527_0_0t0
private theorem n6527_0_0j1 : SpanFeatureComponent (atomOwner ⟨6527,by decide⟩) 130 (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) (⟨92470129,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6527_0_0v (by simp) n6527_0_0t1
private theorem n6527_0_0j2 : SpanFeatureComponent (atomOwner ⟨6527,by decide⟩) 130 (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) (⟨92470129,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6527_0_0v (by simp) n6527_0_0t2
private theorem n6527_0_0j3 : SpanFeatureComponent (atomOwner ⟨6527,by decide⟩) 130 (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) (⟨92470129,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6527_0_0v (by simp) n6527_0_0t3
private theorem n6527_0_0j5 : SpanFeatureComponent (atomOwner ⟨6527,by decide⟩) 130 (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) (⟨92470129,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6527_0_0v (by simp) n6527_0_0t5
private theorem n6527_0_0j6 : SpanFeatureComponent (atomOwner ⟨6527,by decide⟩) 130 (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) (⟨92470129,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6527_0_0v (fun _ => activeSpan130) n6527_0_0t6
private theorem n6527_0_0j7 : SpanFeatureComponent (atomOwner ⟨6527,by decide⟩) 130 (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) (⟨92470129,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6527_0_0v (by simp) n6527_0_0t7
private theorem n6527_0_0j8 : SpanFeatureComponent (atomOwner ⟨6527,by decide⟩) 130 (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) (⟨92470129,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6527_0_0v (by simp) n6527_0_0t8
private theorem n6527_0_0j9 : SpanFeatureComponent (atomOwner ⟨6527,by decide⟩) 130 (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) (⟨92470129,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6527_0_0v (by simp) n6527_0_0t9
private theorem n6527_0_0j4 : SpanFeatureComponent (atomOwner ⟨6527,by decide⟩) 130 (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) (⟨92470129,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6527_valid endpointValue6528_valid endpointPass6527_4
private theorem n6527_0_0j10 : SpanFeatureComponent (atomOwner ⟨6527,by decide⟩) 130 (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) (⟨92470129,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6527_valid endpointValue6528_valid endpointPass6527_10
theorem atomReplay6527 : Numerics.SpanFeatureBounds (atomOwner ⟨6527,by decide⟩) (atomSpan ⟨6527,by decide⟩) (atomLeft ⟨6527,by decide⟩) (atomRight ⟨6527,by decide⟩) := by
  have hs : atomSpan ⟨6527,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6527,by decide⟩ = (⟨1095926519,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6527,by decide⟩ = (⟨92470129,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6527_0_0j0
  · exact n6527_0_0j1
  · exact n6527_0_0j2
  · exact n6527_0_0j3
  · exact n6527_0_0j4
  · exact n6527_0_0j5
  · exact n6527_0_0j6
  · exact n6527_0_0j7
  · exact n6527_0_0j8
  · exact n6527_0_0j9
  · exact n6527_0_0j10

theorem replayPart203 : CoversIndices AtomReplayed 6496 6528 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6496 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6496
  · intro h
    exact atomReplay6497
  · intro h
    exact atomReplay6498
  · intro h
    exact atomReplay6499
  · intro h
    exact atomReplay6500
  · intro h
    exact atomReplay6501
  · intro h
    exact atomReplay6502
  · intro h
    exact atomReplay6503
  · intro h
    exact atomReplay6504
  · intro h
    exact atomReplay6505
  · intro h
    exact atomReplay6506
  · intro h
    exact atomReplay6507
  · intro h
    exact atomReplay6508
  · intro h
    exact atomReplay6509
  · intro h
    exact atomReplay6510
  · intro h
    exact atomReplay6511
  · intro h
    exact atomReplay6512
  · intro h
    exact atomReplay6513
  · intro h
    exact atomReplay6514
  · intro h
    exact atomReplay6515
  · intro h
    exact atomReplay6516
  · intro h
    exact atomReplay6517
  · intro h
    exact atomReplay6518
  · intro h
    exact atomReplay6519
  · intro h
    exact atomReplay6520
  · intro h
    exact atomReplay6521
  · intro h
    exact atomReplay6522
  · intro h
    exact atomReplay6523
  · intro h
    exact atomReplay6524
  · intro h
    exact atomReplay6525
  · intro h
    exact atomReplay6526
  · intro h
    exact atomReplay6527
end Frankl.CertificateFeature
