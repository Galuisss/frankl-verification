import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part246
import Frankl.CertificateFeatureReplay.Part244
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7872_0_0j0 : SpanFeatureComponent (atomOwner ⟨7872,by decide⟩) 132 (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7872_0_0v (by simp) n7872_0_0t0
private theorem n7872_0_0j1 : SpanFeatureComponent (atomOwner ⟨7872,by decide⟩) 132 (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7872_0_0v (by simp) n7872_0_0t1
private theorem n7872_0_0j2 : SpanFeatureComponent (atomOwner ⟨7872,by decide⟩) 132 (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7872_0_0v (by simp) n7872_0_0t2
private theorem n7872_0_0j3 : SpanFeatureComponent (atomOwner ⟨7872,by decide⟩) 132 (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7872_0_0v (by simp) n7872_0_0t3
private theorem n7872_0_0j5 : SpanFeatureComponent (atomOwner ⟨7872,by decide⟩) 132 (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7872_0_0v (by simp) n7872_0_0t5
private theorem n7872_0_0j6 : SpanFeatureComponent (atomOwner ⟨7872,by decide⟩) 132 (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7872_0_0v (fun _ => activeSpan132) n7872_0_0t6
private theorem n7872_0_0j7 : SpanFeatureComponent (atomOwner ⟨7872,by decide⟩) 132 (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7872_0_0v (by simp) n7872_0_0t7
private theorem n7872_0_0j8 : SpanFeatureComponent (atomOwner ⟨7872,by decide⟩) 132 (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7872_0_0v (by simp) n7872_0_0t8
private theorem n7872_0_0j9 : SpanFeatureComponent (atomOwner ⟨7872,by decide⟩) 132 (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7872_0_0v (by simp) n7872_0_0t9
private theorem n7872_0_0j4 : SpanFeatureComponent (atomOwner ⟨7872,by decide⟩) 132 (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7872_valid endpointValue7873_valid endpointPass7872_4
private theorem n7872_0_0j10 : SpanFeatureComponent (atomOwner ⟨7872,by decide⟩) 132 (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7872_valid endpointValue7873_valid endpointPass7872_10
theorem atomReplay7872 : Numerics.SpanFeatureBounds (atomOwner ⟨7872,by decide⟩) (atomSpan ⟨7872,by decide⟩) (atomLeft ⟨7872,by decide⟩) (atomRight ⟨7872,by decide⟩) := by
  have hs : atomSpan ⟨7872,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7872,by decide⟩ = (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7872,by decide⟩ = (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7872_0_0j0
  · exact n7872_0_0j1
  · exact n7872_0_0j2
  · exact n7872_0_0j3
  · exact n7872_0_0j4
  · exact n7872_0_0j5
  · exact n7872_0_0j6
  · exact n7872_0_0j7
  · exact n7872_0_0j8
  · exact n7872_0_0j9
  · exact n7872_0_0j10
private theorem n7873_0_0j0 : SpanFeatureComponent (atomOwner ⟨7873,by decide⟩) 132 (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7873_0_0v (by simp) n7873_0_0t0
private theorem n7873_0_0j1 : SpanFeatureComponent (atomOwner ⟨7873,by decide⟩) 132 (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7873_0_0v (by simp) n7873_0_0t1
private theorem n7873_0_0j2 : SpanFeatureComponent (atomOwner ⟨7873,by decide⟩) 132 (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7873_0_0v (by simp) n7873_0_0t2
private theorem n7873_0_0j3 : SpanFeatureComponent (atomOwner ⟨7873,by decide⟩) 132 (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7873_0_0v (by simp) n7873_0_0t3
private theorem n7873_0_0j5 : SpanFeatureComponent (atomOwner ⟨7873,by decide⟩) 132 (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7873_0_0v (by simp) n7873_0_0t5
private theorem n7873_0_0j6 : SpanFeatureComponent (atomOwner ⟨7873,by decide⟩) 132 (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7873_0_0v (fun _ => activeSpan132) n7873_0_0t6
private theorem n7873_0_0j7 : SpanFeatureComponent (atomOwner ⟨7873,by decide⟩) 132 (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7873_0_0v (by simp) n7873_0_0t7
private theorem n7873_0_0j8 : SpanFeatureComponent (atomOwner ⟨7873,by decide⟩) 132 (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7873_0_0v (by simp) n7873_0_0t8
private theorem n7873_0_0j9 : SpanFeatureComponent (atomOwner ⟨7873,by decide⟩) 132 (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7873_0_0v (by simp) n7873_0_0t9
private theorem n7873_0_0j4 : SpanFeatureComponent (atomOwner ⟨7873,by decide⟩) 132 (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7873_valid endpointValue7874_valid endpointPass7873_4
private theorem n7873_0_0j10 : SpanFeatureComponent (atomOwner ⟨7873,by decide⟩) 132 (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7873_valid endpointValue7874_valid endpointPass7873_10
theorem atomReplay7873 : Numerics.SpanFeatureBounds (atomOwner ⟨7873,by decide⟩) (atomSpan ⟨7873,by decide⟩) (atomLeft ⟨7873,by decide⟩) (atomRight ⟨7873,by decide⟩) := by
  have hs : atomSpan ⟨7873,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7873,by decide⟩ = (⟨3760418359,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7873,by decide⟩ = (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7873_0_0j0
  · exact n7873_0_0j1
  · exact n7873_0_0j2
  · exact n7873_0_0j3
  · exact n7873_0_0j4
  · exact n7873_0_0j5
  · exact n7873_0_0j6
  · exact n7873_0_0j7
  · exact n7873_0_0j8
  · exact n7873_0_0j9
  · exact n7873_0_0j10
private theorem n7874_0_0j0 : SpanFeatureComponent (atomOwner ⟨7874,by decide⟩) 132 (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) (⟨3481949,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7874_0_0v (by simp) n7874_0_0t0
private theorem n7874_0_0j1 : SpanFeatureComponent (atomOwner ⟨7874,by decide⟩) 132 (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) (⟨3481949,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7874_0_0v (by simp) n7874_0_0t1
private theorem n7874_0_0j2 : SpanFeatureComponent (atomOwner ⟨7874,by decide⟩) 132 (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) (⟨3481949,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7874_0_0v (by simp) n7874_0_0t2
private theorem n7874_0_0j3 : SpanFeatureComponent (atomOwner ⟨7874,by decide⟩) 132 (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) (⟨3481949,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7874_0_0v (by simp) n7874_0_0t3
private theorem n7874_0_0j5 : SpanFeatureComponent (atomOwner ⟨7874,by decide⟩) 132 (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) (⟨3481949,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7874_0_0v (by simp) n7874_0_0t5
private theorem n7874_0_0j6 : SpanFeatureComponent (atomOwner ⟨7874,by decide⟩) 132 (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) (⟨3481949,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7874_0_0v (fun _ => activeSpan132) n7874_0_0t6
private theorem n7874_0_0j7 : SpanFeatureComponent (atomOwner ⟨7874,by decide⟩) 132 (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) (⟨3481949,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7874_0_0v (by simp) n7874_0_0t7
private theorem n7874_0_0j8 : SpanFeatureComponent (atomOwner ⟨7874,by decide⟩) 132 (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) (⟨3481949,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7874_0_0v (by simp) n7874_0_0t8
private theorem n7874_0_0j9 : SpanFeatureComponent (atomOwner ⟨7874,by decide⟩) 132 (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) (⟨3481949,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7874_0_0v (by simp) n7874_0_0t9
private theorem n7874_0_0j4 : SpanFeatureComponent (atomOwner ⟨7874,by decide⟩) 132 (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) (⟨3481949,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7874_valid endpointValue7875_valid endpointPass7874_4
private theorem n7874_0_0j10 : SpanFeatureComponent (atomOwner ⟨7874,by decide⟩) 132 (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) (⟨3481949,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7874_valid endpointValue7875_valid endpointPass7874_10
theorem atomReplay7874 : Numerics.SpanFeatureBounds (atomOwner ⟨7874,by decide⟩) (atomSpan ⟨7874,by decide⟩) (atomLeft ⟨7874,by decide⟩) (atomRight ⟨7874,by decide⟩) := by
  have hs : atomSpan ⟨7874,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7874,by decide⟩ = (⟨30083693653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7874,by decide⟩ = (⟨3481949,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7874_0_0j0
  · exact n7874_0_0j1
  · exact n7874_0_0j2
  · exact n7874_0_0j3
  · exact n7874_0_0j4
  · exact n7874_0_0j5
  · exact n7874_0_0j6
  · exact n7874_0_0j7
  · exact n7874_0_0j8
  · exact n7874_0_0j9
  · exact n7874_0_0j10
private theorem n7875_0_0j0 : SpanFeatureComponent (atomOwner ⟨7875,by decide⟩) 132 (⟨3481949,5242880,by decide,by decide⟩ : ℚ) (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7875_0_0v (by simp) n7875_0_0t0
private theorem n7875_0_0j1 : SpanFeatureComponent (atomOwner ⟨7875,by decide⟩) 132 (⟨3481949,5242880,by decide,by decide⟩ : ℚ) (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7875_0_0v (by simp) n7875_0_0t1
private theorem n7875_0_0j2 : SpanFeatureComponent (atomOwner ⟨7875,by decide⟩) 132 (⟨3481949,5242880,by decide,by decide⟩ : ℚ) (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7875_0_0v (by simp) n7875_0_0t2
private theorem n7875_0_0j3 : SpanFeatureComponent (atomOwner ⟨7875,by decide⟩) 132 (⟨3481949,5242880,by decide,by decide⟩ : ℚ) (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7875_0_0v (by simp) n7875_0_0t3
private theorem n7875_0_0j5 : SpanFeatureComponent (atomOwner ⟨7875,by decide⟩) 132 (⟨3481949,5242880,by decide,by decide⟩ : ℚ) (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7875_0_0v (by simp) n7875_0_0t5
private theorem n7875_0_0j6 : SpanFeatureComponent (atomOwner ⟨7875,by decide⟩) 132 (⟨3481949,5242880,by decide,by decide⟩ : ℚ) (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7875_0_0v (fun _ => activeSpan132) n7875_0_0t6
private theorem n7875_0_0j7 : SpanFeatureComponent (atomOwner ⟨7875,by decide⟩) 132 (⟨3481949,5242880,by decide,by decide⟩ : ℚ) (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7875_0_0v (by simp) n7875_0_0t7
private theorem n7875_0_0j8 : SpanFeatureComponent (atomOwner ⟨7875,by decide⟩) 132 (⟨3481949,5242880,by decide,by decide⟩ : ℚ) (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7875_0_0v (by simp) n7875_0_0t8
private theorem n7875_0_0j9 : SpanFeatureComponent (atomOwner ⟨7875,by decide⟩) 132 (⟨3481949,5242880,by decide,by decide⟩ : ℚ) (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7875_0_0v (by simp) n7875_0_0t9
private theorem n7875_0_0j4 : SpanFeatureComponent (atomOwner ⟨7875,by decide⟩) 132 (⟨3481949,5242880,by decide,by decide⟩ : ℚ) (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7875_valid endpointValue7876_valid endpointPass7875_4
private theorem n7875_0_0j10 : SpanFeatureComponent (atomOwner ⟨7875,by decide⟩) 132 (⟨3481949,5242880,by decide,by decide⟩ : ℚ) (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7875_valid endpointValue7876_valid endpointPass7875_10
theorem atomReplay7875 : Numerics.SpanFeatureBounds (atomOwner ⟨7875,by decide⟩) (atomSpan ⟨7875,by decide⟩) (atomLeft ⟨7875,by decide⟩) (atomRight ⟨7875,by decide⟩) := by
  have hs : atomSpan ⟨7875,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7875,by decide⟩ = (⟨3481949,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7875,by decide⟩ = (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7875_0_0j0
  · exact n7875_0_0j1
  · exact n7875_0_0j2
  · exact n7875_0_0j3
  · exact n7875_0_0j4
  · exact n7875_0_0j5
  · exact n7875_0_0j6
  · exact n7875_0_0j7
  · exact n7875_0_0j8
  · exact n7875_0_0j9
  · exact n7875_0_0j10
private theorem n7876_0_0j0 : SpanFeatureComponent (atomOwner ⟨7876,by decide⟩) 132 (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7876_0_0v (by simp) n7876_0_0t0
private theorem n7876_0_0j1 : SpanFeatureComponent (atomOwner ⟨7876,by decide⟩) 132 (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7876_0_0v (by simp) n7876_0_0t1
private theorem n7876_0_0j2 : SpanFeatureComponent (atomOwner ⟨7876,by decide⟩) 132 (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7876_0_0v (by simp) n7876_0_0t2
private theorem n7876_0_0j3 : SpanFeatureComponent (atomOwner ⟨7876,by decide⟩) 132 (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7876_0_0v (by simp) n7876_0_0t3
private theorem n7876_0_0j5 : SpanFeatureComponent (atomOwner ⟨7876,by decide⟩) 132 (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7876_0_0v (by simp) n7876_0_0t5
private theorem n7876_0_0j6 : SpanFeatureComponent (atomOwner ⟨7876,by decide⟩) 132 (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7876_0_0v (fun _ => activeSpan132) n7876_0_0t6
private theorem n7876_0_0j7 : SpanFeatureComponent (atomOwner ⟨7876,by decide⟩) 132 (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7876_0_0v (by simp) n7876_0_0t7
private theorem n7876_0_0j8 : SpanFeatureComponent (atomOwner ⟨7876,by decide⟩) 132 (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7876_0_0v (by simp) n7876_0_0t8
private theorem n7876_0_0j9 : SpanFeatureComponent (atomOwner ⟨7876,by decide⟩) 132 (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7876_0_0v (by simp) n7876_0_0t9
private theorem n7876_0_0j4 : SpanFeatureComponent (atomOwner ⟨7876,by decide⟩) 132 (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7876_valid endpointValue7877_valid endpointPass7876_4
private theorem n7876_0_0j10 : SpanFeatureComponent (atomOwner ⟨7876,by decide⟩) 132 (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7876_valid endpointValue7877_valid endpointPass7876_10
theorem atomReplay7876 : Numerics.SpanFeatureBounds (atomOwner ⟨7876,by decide⟩) (atomSpan ⟨7876,by decide⟩) (atomLeft ⟨7876,by decide⟩) (atomRight ⟨7876,by decide⟩) := by
  have hs : atomSpan ⟨7876,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7876,by decide⟩ = (⟨30084383987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7876,by decide⟩ = (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7876_0_0j0
  · exact n7876_0_0j1
  · exact n7876_0_0j2
  · exact n7876_0_0j3
  · exact n7876_0_0j4
  · exact n7876_0_0j5
  · exact n7876_0_0j6
  · exact n7876_0_0j7
  · exact n7876_0_0j8
  · exact n7876_0_0j9
  · exact n7876_0_0j10
private theorem n7877_0_0j0 : SpanFeatureComponent (atomOwner ⟨7877,by decide⟩) 132 (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7877_0_0v (by simp) n7877_0_0t0
private theorem n7877_0_0j1 : SpanFeatureComponent (atomOwner ⟨7877,by decide⟩) 132 (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7877_0_0v (by simp) n7877_0_0t1
private theorem n7877_0_0j2 : SpanFeatureComponent (atomOwner ⟨7877,by decide⟩) 132 (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7877_0_0v (by simp) n7877_0_0t2
private theorem n7877_0_0j3 : SpanFeatureComponent (atomOwner ⟨7877,by decide⟩) 132 (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7877_0_0v (by simp) n7877_0_0t3
private theorem n7877_0_0j5 : SpanFeatureComponent (atomOwner ⟨7877,by decide⟩) 132 (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7877_0_0v (by simp) n7877_0_0t5
private theorem n7877_0_0j6 : SpanFeatureComponent (atomOwner ⟨7877,by decide⟩) 132 (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7877_0_0v (fun _ => activeSpan132) n7877_0_0t6
private theorem n7877_0_0j7 : SpanFeatureComponent (atomOwner ⟨7877,by decide⟩) 132 (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7877_0_0v (by simp) n7877_0_0t7
private theorem n7877_0_0j8 : SpanFeatureComponent (atomOwner ⟨7877,by decide⟩) 132 (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7877_0_0v (by simp) n7877_0_0t8
private theorem n7877_0_0j9 : SpanFeatureComponent (atomOwner ⟨7877,by decide⟩) 132 (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7877_0_0v (by simp) n7877_0_0t9
private theorem n7877_0_0j4 : SpanFeatureComponent (atomOwner ⟨7877,by decide⟩) 132 (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7877_valid endpointValue7878_valid endpointPass7877_4
private theorem n7877_0_0j10 : SpanFeatureComponent (atomOwner ⟨7877,by decide⟩) 132 (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7877_valid endpointValue7878_valid endpointPass7877_10
theorem atomReplay7877 : Numerics.SpanFeatureBounds (atomOwner ⟨7877,by decide⟩) (atomSpan ⟨7877,by decide⟩) (atomLeft ⟨7877,by decide⟩) (atomRight ⟨7877,by decide⟩) := by
  have hs : atomSpan ⟨7877,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7877,by decide⟩ = (⟨3760590941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7877,by decide⟩ = (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7877_0_0j0
  · exact n7877_0_0j1
  · exact n7877_0_0j2
  · exact n7877_0_0j3
  · exact n7877_0_0j4
  · exact n7877_0_0j5
  · exact n7877_0_0j6
  · exact n7877_0_0j7
  · exact n7877_0_0j8
  · exact n7877_0_0j9
  · exact n7877_0_0j10
private theorem n7878_0_0j0 : SpanFeatureComponent (atomOwner ⟨7878,by decide⟩) 132 (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) (⟨58760569,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7878_0_0v (by simp) n7878_0_0t0
private theorem n7878_0_0j1 : SpanFeatureComponent (atomOwner ⟨7878,by decide⟩) 132 (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) (⟨58760569,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7878_0_0v (by simp) n7878_0_0t1
private theorem n7878_0_0j2 : SpanFeatureComponent (atomOwner ⟨7878,by decide⟩) 132 (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) (⟨58760569,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7878_0_0v (by simp) n7878_0_0t2
private theorem n7878_0_0j3 : SpanFeatureComponent (atomOwner ⟨7878,by decide⟩) 132 (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) (⟨58760569,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7878_0_0v (by simp) n7878_0_0t3
private theorem n7878_0_0j5 : SpanFeatureComponent (atomOwner ⟨7878,by decide⟩) 132 (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) (⟨58760569,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7878_0_0v (by simp) n7878_0_0t5
private theorem n7878_0_0j6 : SpanFeatureComponent (atomOwner ⟨7878,by decide⟩) 132 (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) (⟨58760569,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7878_0_0v (fun _ => activeSpan132) n7878_0_0t6
private theorem n7878_0_0j7 : SpanFeatureComponent (atomOwner ⟨7878,by decide⟩) 132 (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) (⟨58760569,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7878_0_0v (by simp) n7878_0_0t7
private theorem n7878_0_0j8 : SpanFeatureComponent (atomOwner ⟨7878,by decide⟩) 132 (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) (⟨58760569,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7878_0_0v (by simp) n7878_0_0t8
private theorem n7878_0_0j9 : SpanFeatureComponent (atomOwner ⟨7878,by decide⟩) 132 (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) (⟨58760569,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7878_0_0v (by simp) n7878_0_0t9
private theorem n7878_0_0j4 : SpanFeatureComponent (atomOwner ⟨7878,by decide⟩) 132 (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) (⟨58760569,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7878_valid endpointValue7879_valid endpointPass7878_4
private theorem n7878_0_0j10 : SpanFeatureComponent (atomOwner ⟨7878,by decide⟩) 132 (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) (⟨58760569,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7878_valid endpointValue7879_valid endpointPass7878_10
theorem atomReplay7878 : Numerics.SpanFeatureBounds (atomOwner ⟨7878,by decide⟩) (atomSpan ⟨7878,by decide⟩) (atomLeft ⟨7878,by decide⟩) (atomRight ⟨7878,by decide⟩) := by
  have hs : atomSpan ⟨7878,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7878,by decide⟩ = (⟨1114261851,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7878,by decide⟩ = (⟨58760569,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7878_0_0j0
  · exact n7878_0_0j1
  · exact n7878_0_0j2
  · exact n7878_0_0j3
  · exact n7878_0_0j4
  · exact n7878_0_0j5
  · exact n7878_0_0j6
  · exact n7878_0_0j7
  · exact n7878_0_0j8
  · exact n7878_0_0j9
  · exact n7878_0_0j10
private theorem n7879_0_0j0 : SpanFeatureComponent (atomOwner ⟨7879,by decide⟩) 132 (⟨58760569,88473600,by decide,by decide⟩ : ℚ) (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7879_0_0v (by simp) n7879_0_0t0
private theorem n7879_0_0j1 : SpanFeatureComponent (atomOwner ⟨7879,by decide⟩) 132 (⟨58760569,88473600,by decide,by decide⟩ : ℚ) (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7879_0_0v (by simp) n7879_0_0t1
private theorem n7879_0_0j2 : SpanFeatureComponent (atomOwner ⟨7879,by decide⟩) 132 (⟨58760569,88473600,by decide,by decide⟩ : ℚ) (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7879_0_0v (by simp) n7879_0_0t2
private theorem n7879_0_0j3 : SpanFeatureComponent (atomOwner ⟨7879,by decide⟩) 132 (⟨58760569,88473600,by decide,by decide⟩ : ℚ) (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7879_0_0v (by simp) n7879_0_0t3
private theorem n7879_0_0j5 : SpanFeatureComponent (atomOwner ⟨7879,by decide⟩) 132 (⟨58760569,88473600,by decide,by decide⟩ : ℚ) (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7879_0_0v (by simp) n7879_0_0t5
private theorem n7879_0_0j6 : SpanFeatureComponent (atomOwner ⟨7879,by decide⟩) 132 (⟨58760569,88473600,by decide,by decide⟩ : ℚ) (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7879_0_0v (fun _ => activeSpan132) n7879_0_0t6
private theorem n7879_0_0j7 : SpanFeatureComponent (atomOwner ⟨7879,by decide⟩) 132 (⟨58760569,88473600,by decide,by decide⟩ : ℚ) (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7879_0_0v (by simp) n7879_0_0t7
private theorem n7879_0_0j8 : SpanFeatureComponent (atomOwner ⟨7879,by decide⟩) 132 (⟨58760569,88473600,by decide,by decide⟩ : ℚ) (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7879_0_0v (by simp) n7879_0_0t8
private theorem n7879_0_0j9 : SpanFeatureComponent (atomOwner ⟨7879,by decide⟩) 132 (⟨58760569,88473600,by decide,by decide⟩ : ℚ) (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7879_0_0v (by simp) n7879_0_0t9
private theorem n7879_0_0j4 : SpanFeatureComponent (atomOwner ⟨7879,by decide⟩) 132 (⟨58760569,88473600,by decide,by decide⟩ : ℚ) (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7879_valid endpointValue7880_valid endpointPass7879_4
private theorem n7879_0_0j10 : SpanFeatureComponent (atomOwner ⟨7879,by decide⟩) 132 (⟨58760569,88473600,by decide,by decide⟩ : ℚ) (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7879_valid endpointValue7880_valid endpointPass7879_10
theorem atomReplay7879 : Numerics.SpanFeatureBounds (atomOwner ⟨7879,by decide⟩) (atomSpan ⟨7879,by decide⟩) (atomLeft ⟨7879,by decide⟩) (atomRight ⟨7879,by decide⟩) := by
  have hs : atomSpan ⟨7879,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7879,by decide⟩ = (⟨58760569,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7879,by decide⟩ = (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7879_0_0j0
  · exact n7879_0_0j1
  · exact n7879_0_0j2
  · exact n7879_0_0j3
  · exact n7879_0_0j4
  · exact n7879_0_0j5
  · exact n7879_0_0j6
  · exact n7879_0_0j7
  · exact n7879_0_0j8
  · exact n7879_0_0j9
  · exact n7879_0_0j10
private theorem n7880_0_0j0 : SpanFeatureComponent (atomOwner ⟨7880,by decide⟩) 132 (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) (⟨139287457,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7880_0_0v (by simp) n7880_0_0t0
private theorem n7880_0_0j1 : SpanFeatureComponent (atomOwner ⟨7880,by decide⟩) 132 (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) (⟨139287457,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7880_0_0v (by simp) n7880_0_0t1
private theorem n7880_0_0j2 : SpanFeatureComponent (atomOwner ⟨7880,by decide⟩) 132 (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) (⟨139287457,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7880_0_0v (by simp) n7880_0_0t2
private theorem n7880_0_0j3 : SpanFeatureComponent (atomOwner ⟨7880,by decide⟩) 132 (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) (⟨139287457,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7880_0_0v (by simp) n7880_0_0t3
private theorem n7880_0_0j5 : SpanFeatureComponent (atomOwner ⟨7880,by decide⟩) 132 (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) (⟨139287457,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7880_0_0v (by simp) n7880_0_0t5
private theorem n7880_0_0j6 : SpanFeatureComponent (atomOwner ⟨7880,by decide⟩) 132 (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) (⟨139287457,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7880_0_0v (fun _ => activeSpan132) n7880_0_0t6
private theorem n7880_0_0j7 : SpanFeatureComponent (atomOwner ⟨7880,by decide⟩) 132 (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) (⟨139287457,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7880_0_0v (by simp) n7880_0_0t7
private theorem n7880_0_0j8 : SpanFeatureComponent (atomOwner ⟨7880,by decide⟩) 132 (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) (⟨139287457,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7880_0_0v (by simp) n7880_0_0t8
private theorem n7880_0_0j9 : SpanFeatureComponent (atomOwner ⟨7880,by decide⟩) 132 (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) (⟨139287457,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7880_0_0v (by simp) n7880_0_0t9
private theorem n7880_0_0j4 : SpanFeatureComponent (atomOwner ⟨7880,by decide⟩) 132 (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) (⟨139287457,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7880_valid endpointValue7881_valid endpointPass7880_4
private theorem n7880_0_0j10 : SpanFeatureComponent (atomOwner ⟨7880,by decide⟩) 132 (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) (⟨139287457,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7880_valid endpointValue7881_valid endpointPass7880_10
theorem atomReplay7880 : Numerics.SpanFeatureBounds (atomOwner ⟨7880,by decide⟩) (atomSpan ⟨7880,by decide⟩) (atomLeft ⟨7880,by decide⟩) (atomRight ⟨7880,by decide⟩) := by
  have hs : atomSpan ⟨7880,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7880,by decide⟩ = (⟨1203430063,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7880,by decide⟩ = (⟨139287457,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7880_0_0j0
  · exact n7880_0_0j1
  · exact n7880_0_0j2
  · exact n7880_0_0j3
  · exact n7880_0_0j4
  · exact n7880_0_0j5
  · exact n7880_0_0j6
  · exact n7880_0_0j7
  · exact n7880_0_0j8
  · exact n7880_0_0j9
  · exact n7880_0_0j10
private theorem n7881_0_0j0 : SpanFeatureComponent (atomOwner ⟨7881,by decide⟩) 132 (⟨139287457,209715200,by decide,by decide⟩ : ℚ) (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7881_0_0v (by simp) n7881_0_0t0
private theorem n7881_0_0j1 : SpanFeatureComponent (atomOwner ⟨7881,by decide⟩) 132 (⟨139287457,209715200,by decide,by decide⟩ : ℚ) (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7881_0_0v (by simp) n7881_0_0t1
private theorem n7881_0_0j2 : SpanFeatureComponent (atomOwner ⟨7881,by decide⟩) 132 (⟨139287457,209715200,by decide,by decide⟩ : ℚ) (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7881_0_0v (by simp) n7881_0_0t2
private theorem n7881_0_0j3 : SpanFeatureComponent (atomOwner ⟨7881,by decide⟩) 132 (⟨139287457,209715200,by decide,by decide⟩ : ℚ) (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7881_0_0v (by simp) n7881_0_0t3
private theorem n7881_0_0j5 : SpanFeatureComponent (atomOwner ⟨7881,by decide⟩) 132 (⟨139287457,209715200,by decide,by decide⟩ : ℚ) (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7881_0_0v (by simp) n7881_0_0t5
private theorem n7881_0_0j6 : SpanFeatureComponent (atomOwner ⟨7881,by decide⟩) 132 (⟨139287457,209715200,by decide,by decide⟩ : ℚ) (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7881_0_0v (fun _ => activeSpan132) n7881_0_0t6
private theorem n7881_0_0j7 : SpanFeatureComponent (atomOwner ⟨7881,by decide⟩) 132 (⟨139287457,209715200,by decide,by decide⟩ : ℚ) (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7881_0_0v (by simp) n7881_0_0t7
private theorem n7881_0_0j8 : SpanFeatureComponent (atomOwner ⟨7881,by decide⟩) 132 (⟨139287457,209715200,by decide,by decide⟩ : ℚ) (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7881_0_0v (by simp) n7881_0_0t8
private theorem n7881_0_0j9 : SpanFeatureComponent (atomOwner ⟨7881,by decide⟩) 132 (⟨139287457,209715200,by decide,by decide⟩ : ℚ) (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7881_0_0v (by simp) n7881_0_0t9
private theorem n7881_0_0j4 : SpanFeatureComponent (atomOwner ⟨7881,by decide⟩) 132 (⟨139287457,209715200,by decide,by decide⟩ : ℚ) (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7881_valid endpointValue7882_valid endpointPass7881_4
private theorem n7881_0_0j10 : SpanFeatureComponent (atomOwner ⟨7881,by decide⟩) 132 (⟨139287457,209715200,by decide,by decide⟩ : ℚ) (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7881_valid endpointValue7882_valid endpointPass7881_10
theorem atomReplay7881 : Numerics.SpanFeatureBounds (atomOwner ⟨7881,by decide⟩) (atomSpan ⟨7881,by decide⟩) (atomLeft ⟨7881,by decide⟩) (atomRight ⟨7881,by decide⟩) := by
  have hs : atomSpan ⟨7881,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7881,by decide⟩ = (⟨139287457,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7881,by decide⟩ = (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7881_0_0j0
  · exact n7881_0_0j1
  · exact n7881_0_0j2
  · exact n7881_0_0j3
  · exact n7881_0_0j4
  · exact n7881_0_0j5
  · exact n7881_0_0j6
  · exact n7881_0_0j7
  · exact n7881_0_0j8
  · exact n7881_0_0j9
  · exact n7881_0_0j10
private theorem n7882_0_0j0 : SpanFeatureComponent (atomOwner ⟨7882,by decide⟩) 132 (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) (⟨470105713,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7882_0_0v (by simp) n7882_0_0t0
private theorem n7882_0_0j1 : SpanFeatureComponent (atomOwner ⟨7882,by decide⟩) 132 (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) (⟨470105713,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7882_0_0v (by simp) n7882_0_0t1
private theorem n7882_0_0j2 : SpanFeatureComponent (atomOwner ⟨7882,by decide⟩) 132 (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) (⟨470105713,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7882_0_0v (by simp) n7882_0_0t2
private theorem n7882_0_0j3 : SpanFeatureComponent (atomOwner ⟨7882,by decide⟩) 132 (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) (⟨470105713,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7882_0_0v (by simp) n7882_0_0t3
private theorem n7882_0_0j5 : SpanFeatureComponent (atomOwner ⟨7882,by decide⟩) 132 (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) (⟨470105713,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7882_0_0v (by simp) n7882_0_0t5
private theorem n7882_0_0j6 : SpanFeatureComponent (atomOwner ⟨7882,by decide⟩) 132 (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) (⟨470105713,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7882_0_0v (fun _ => activeSpan132) n7882_0_0t6
private theorem n7882_0_0j7 : SpanFeatureComponent (atomOwner ⟨7882,by decide⟩) 132 (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) (⟨470105713,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7882_0_0v (by simp) n7882_0_0t7
private theorem n7882_0_0j8 : SpanFeatureComponent (atomOwner ⟨7882,by decide⟩) 132 (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) (⟨470105713,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7882_0_0v (by simp) n7882_0_0t8
private theorem n7882_0_0j9 : SpanFeatureComponent (atomOwner ⟨7882,by decide⟩) 132 (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) (⟨470105713,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7882_0_0v (by simp) n7882_0_0t9
private theorem n7882_0_0j4 : SpanFeatureComponent (atomOwner ⟨7882,by decide⟩) 132 (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) (⟨470105713,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7882_valid endpointValue7883_valid endpointPass7882_4
private theorem n7882_0_0j10 : SpanFeatureComponent (atomOwner ⟨7882,by decide⟩) 132 (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) (⟨470105713,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7882_valid endpointValue7883_valid endpointPass7882_10
theorem atomReplay7882 : Numerics.SpanFeatureBounds (atomOwner ⟨7882,by decide⟩) (atomSpan ⟨7882,by decide⟩) (atomLeft ⟨7882,by decide⟩) (atomRight ⟨7882,by decide⟩) := by
  have hs : atomSpan ⟨7882,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7882,by decide⟩ = (⟨30086428733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7882,by decide⟩ = (⟨470105713,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7882_0_0j0
  · exact n7882_0_0j1
  · exact n7882_0_0j2
  · exact n7882_0_0j3
  · exact n7882_0_0j4
  · exact n7882_0_0j5
  · exact n7882_0_0j6
  · exact n7882_0_0j7
  · exact n7882_0_0j8
  · exact n7882_0_0j9
  · exact n7882_0_0j10
private theorem n7883_0_0j0 : SpanFeatureComponent (atomOwner ⟨7883,by decide⟩) 132 (⟨470105713,707788800,by decide,by decide⟩ : ℚ) (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7883_0_0v (by simp) n7883_0_0t0
private theorem n7883_0_0j1 : SpanFeatureComponent (atomOwner ⟨7883,by decide⟩) 132 (⟨470105713,707788800,by decide,by decide⟩ : ℚ) (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7883_0_0v (by simp) n7883_0_0t1
private theorem n7883_0_0j2 : SpanFeatureComponent (atomOwner ⟨7883,by decide⟩) 132 (⟨470105713,707788800,by decide,by decide⟩ : ℚ) (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7883_0_0v (by simp) n7883_0_0t2
private theorem n7883_0_0j3 : SpanFeatureComponent (atomOwner ⟨7883,by decide⟩) 132 (⟨470105713,707788800,by decide,by decide⟩ : ℚ) (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7883_0_0v (by simp) n7883_0_0t3
private theorem n7883_0_0j5 : SpanFeatureComponent (atomOwner ⟨7883,by decide⟩) 132 (⟨470105713,707788800,by decide,by decide⟩ : ℚ) (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7883_0_0v (by simp) n7883_0_0t5
private theorem n7883_0_0j6 : SpanFeatureComponent (atomOwner ⟨7883,by decide⟩) 132 (⟨470105713,707788800,by decide,by decide⟩ : ℚ) (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7883_0_0v (fun _ => activeSpan132) n7883_0_0t6
private theorem n7883_0_0j7 : SpanFeatureComponent (atomOwner ⟨7883,by decide⟩) 132 (⟨470105713,707788800,by decide,by decide⟩ : ℚ) (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7883_0_0v (by simp) n7883_0_0t7
private theorem n7883_0_0j8 : SpanFeatureComponent (atomOwner ⟨7883,by decide⟩) 132 (⟨470105713,707788800,by decide,by decide⟩ : ℚ) (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7883_0_0v (by simp) n7883_0_0t8
private theorem n7883_0_0j9 : SpanFeatureComponent (atomOwner ⟨7883,by decide⟩) 132 (⟨470105713,707788800,by decide,by decide⟩ : ℚ) (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7883_0_0v (by simp) n7883_0_0t9
private theorem n7883_0_0j4 : SpanFeatureComponent (atomOwner ⟨7883,by decide⟩) 132 (⟨470105713,707788800,by decide,by decide⟩ : ℚ) (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7883_valid endpointValue7884_valid endpointPass7883_4
private theorem n7883_0_0j10 : SpanFeatureComponent (atomOwner ⟨7883,by decide⟩) 132 (⟨470105713,707788800,by decide,by decide⟩ : ℚ) (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7883_valid endpointValue7884_valid endpointPass7883_10
theorem atomReplay7883 : Numerics.SpanFeatureBounds (atomOwner ⟨7883,by decide⟩) (atomSpan ⟨7883,by decide⟩) (atomLeft ⟨7883,by decide⟩) (atomRight ⟨7883,by decide⟩) := by
  have hs : atomSpan ⟨7883,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7883,by decide⟩ = (⟨470105713,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7883,by decide⟩ = (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7883_0_0j0
  · exact n7883_0_0j1
  · exact n7883_0_0j2
  · exact n7883_0_0j3
  · exact n7883_0_0j4
  · exact n7883_0_0j5
  · exact n7883_0_0j6
  · exact n7883_0_0j7
  · exact n7883_0_0j8
  · exact n7883_0_0j9
  · exact n7883_0_0j10
private theorem n7884_0_0j0 : SpanFeatureComponent (atomOwner ⟨7884,by decide⟩) 132 (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7884_0_0v (by simp) n7884_0_0t0
private theorem n7884_0_0j1 : SpanFeatureComponent (atomOwner ⟨7884,by decide⟩) 132 (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7884_0_0v (by simp) n7884_0_0t1
private theorem n7884_0_0j2 : SpanFeatureComponent (atomOwner ⟨7884,by decide⟩) 132 (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7884_0_0v (by simp) n7884_0_0t2
private theorem n7884_0_0j3 : SpanFeatureComponent (atomOwner ⟨7884,by decide⟩) 132 (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7884_0_0v (by simp) n7884_0_0t3
private theorem n7884_0_0j5 : SpanFeatureComponent (atomOwner ⟨7884,by decide⟩) 132 (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7884_0_0v (by simp) n7884_0_0t5
private theorem n7884_0_0j6 : SpanFeatureComponent (atomOwner ⟨7884,by decide⟩) 132 (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7884_0_0v (fun _ => activeSpan132) n7884_0_0t6
private theorem n7884_0_0j7 : SpanFeatureComponent (atomOwner ⟨7884,by decide⟩) 132 (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7884_0_0v (by simp) n7884_0_0t7
private theorem n7884_0_0j8 : SpanFeatureComponent (atomOwner ⟨7884,by decide⟩) 132 (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7884_0_0v (by simp) n7884_0_0t8
private theorem n7884_0_0j9 : SpanFeatureComponent (atomOwner ⟨7884,by decide⟩) 132 (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7884_0_0v (by simp) n7884_0_0t9
private theorem n7884_0_0j4 : SpanFeatureComponent (atomOwner ⟨7884,by decide⟩) 132 (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7884_valid endpointValue7885_valid endpointPass7884_4
private theorem n7884_0_0j10 : SpanFeatureComponent (atomOwner ⟨7884,by decide⟩) 132 (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7884_valid endpointValue7885_valid endpointPass7884_10
theorem atomReplay7884 : Numerics.SpanFeatureBounds (atomOwner ⟨7884,by decide⟩) (atomSpan ⟨7884,by decide⟩) (atomLeft ⟨7884,by decide⟩) (atomRight ⟨7884,by decide⟩) := by
  have hs : atomSpan ⟨7884,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7884,by decide⟩ = (⟨1114337089,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7884,by decide⟩ = (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7884_0_0j0
  · exact n7884_0_0j1
  · exact n7884_0_0j2
  · exact n7884_0_0j3
  · exact n7884_0_0j4
  · exact n7884_0_0j5
  · exact n7884_0_0j6
  · exact n7884_0_0j7
  · exact n7884_0_0j8
  · exact n7884_0_0j9
  · exact n7884_0_0j10
private theorem n7885_0_0j0 : SpanFeatureComponent (atomOwner ⟨7885,by decide⟩) 132 (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7885_0_0v (by simp) n7885_0_0t0
private theorem n7885_0_0j1 : SpanFeatureComponent (atomOwner ⟨7885,by decide⟩) 132 (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7885_0_0v (by simp) n7885_0_0t1
private theorem n7885_0_0j2 : SpanFeatureComponent (atomOwner ⟨7885,by decide⟩) 132 (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7885_0_0v (by simp) n7885_0_0t2
private theorem n7885_0_0j3 : SpanFeatureComponent (atomOwner ⟨7885,by decide⟩) 132 (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7885_0_0v (by simp) n7885_0_0t3
private theorem n7885_0_0j5 : SpanFeatureComponent (atomOwner ⟨7885,by decide⟩) 132 (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7885_0_0v (by simp) n7885_0_0t5
private theorem n7885_0_0j6 : SpanFeatureComponent (atomOwner ⟨7885,by decide⟩) 132 (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7885_0_0v (fun _ => activeSpan132) n7885_0_0t6
private theorem n7885_0_0j7 : SpanFeatureComponent (atomOwner ⟨7885,by decide⟩) 132 (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7885_0_0v (by simp) n7885_0_0t7
private theorem n7885_0_0j8 : SpanFeatureComponent (atomOwner ⟨7885,by decide⟩) 132 (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7885_0_0v (by simp) n7885_0_0t8
private theorem n7885_0_0j9 : SpanFeatureComponent (atomOwner ⟨7885,by decide⟩) 132 (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7885_0_0v (by simp) n7885_0_0t9
private theorem n7885_0_0j4 : SpanFeatureComponent (atomOwner ⟨7885,by decide⟩) 132 (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7885_valid endpointValue7886_valid endpointPass7885_4
private theorem n7885_0_0j10 : SpanFeatureComponent (atomOwner ⟨7885,by decide⟩) 132 (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7885_valid endpointValue7886_valid endpointPass7885_10
theorem atomReplay7885 : Numerics.SpanFeatureBounds (atomOwner ⟨7885,by decide⟩) (atomSpan ⟨7885,by decide⟩) (atomLeft ⟨7885,by decide⟩) (atomRight ⟨7885,by decide⟩) := by
  have hs : atomSpan ⟨7885,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7885,by decide⟩ = (⟨752185901,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7885,by decide⟩ = (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7885_0_0j0
  · exact n7885_0_0j1
  · exact n7885_0_0j2
  · exact n7885_0_0j3
  · exact n7885_0_0j4
  · exact n7885_0_0j5
  · exact n7885_0_0j6
  · exact n7885_0_0j7
  · exact n7885_0_0j8
  · exact n7885_0_0j9
  · exact n7885_0_0j10
private theorem n7886_0_0j0 : SpanFeatureComponent (atomOwner ⟨7886,by decide⟩) 132 (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) (⟨4251,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7886_0_0v (by simp) n7886_0_0t0
private theorem n7886_0_0j1 : SpanFeatureComponent (atomOwner ⟨7886,by decide⟩) 132 (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) (⟨4251,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7886_0_0v (by simp) n7886_0_0t1
private theorem n7886_0_0j2 : SpanFeatureComponent (atomOwner ⟨7886,by decide⟩) 132 (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) (⟨4251,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7886_0_0v (by simp) n7886_0_0t2
private theorem n7886_0_0j3 : SpanFeatureComponent (atomOwner ⟨7886,by decide⟩) 132 (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) (⟨4251,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7886_0_0v (by simp) n7886_0_0t3
private theorem n7886_0_0j5 : SpanFeatureComponent (atomOwner ⟨7886,by decide⟩) 132 (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) (⟨4251,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7886_0_0v (by simp) n7886_0_0t5
private theorem n7886_0_0j6 : SpanFeatureComponent (atomOwner ⟨7886,by decide⟩) 132 (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) (⟨4251,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7886_0_0v (fun _ => activeSpan132) n7886_0_0t6
private theorem n7886_0_0j7 : SpanFeatureComponent (atomOwner ⟨7886,by decide⟩) 132 (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) (⟨4251,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7886_0_0v (by simp) n7886_0_0t7
private theorem n7886_0_0j8 : SpanFeatureComponent (atomOwner ⟨7886,by decide⟩) 132 (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) (⟨4251,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7886_0_0v (by simp) n7886_0_0t8
private theorem n7886_0_0j9 : SpanFeatureComponent (atomOwner ⟨7886,by decide⟩) 132 (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) (⟨4251,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7886_0_0v (by simp) n7886_0_0t9
private theorem n7886_0_0j4 : SpanFeatureComponent (atomOwner ⟨7886,by decide⟩) 132 (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) (⟨4251,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7886_valid endpointValue7887_valid endpointPass7886_4
private theorem n7886_0_0j10 : SpanFeatureComponent (atomOwner ⟨7886,by decide⟩) 132 (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) (⟨4251,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7886_valid endpointValue7887_valid endpointPass7886_10
theorem atomReplay7886 : Numerics.SpanFeatureBounds (atomOwner ⟨7886,by decide⟩) (atomSpan ⟨7886,by decide⟩) (atomLeft ⟨7886,by decide⟩) (atomRight ⟨7886,by decide⟩) := by
  have hs : atomSpan ⟨7886,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7886,by decide⟩ = (⟨30087769537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7886,by decide⟩ = (⟨4251,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7886_0_0j0
  · exact n7886_0_0j1
  · exact n7886_0_0j2
  · exact n7886_0_0j3
  · exact n7886_0_0j4
  · exact n7886_0_0j5
  · exact n7886_0_0j6
  · exact n7886_0_0j7
  · exact n7886_0_0j8
  · exact n7886_0_0j9
  · exact n7886_0_0j10
private theorem n7887_0_0j0 : SpanFeatureComponent (atomOwner ⟨7887,by decide⟩) 132 (⟨4251,6400,by decide,by decide⟩ : ℚ) (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7887_0_0v (by simp) n7887_0_0t0
private theorem n7887_0_0j1 : SpanFeatureComponent (atomOwner ⟨7887,by decide⟩) 132 (⟨4251,6400,by decide,by decide⟩ : ℚ) (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7887_0_0v (by simp) n7887_0_0t1
private theorem n7887_0_0j2 : SpanFeatureComponent (atomOwner ⟨7887,by decide⟩) 132 (⟨4251,6400,by decide,by decide⟩ : ℚ) (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7887_0_0v (by simp) n7887_0_0t2
private theorem n7887_0_0j3 : SpanFeatureComponent (atomOwner ⟨7887,by decide⟩) 132 (⟨4251,6400,by decide,by decide⟩ : ℚ) (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7887_0_0v (by simp) n7887_0_0t3
private theorem n7887_0_0j5 : SpanFeatureComponent (atomOwner ⟨7887,by decide⟩) 132 (⟨4251,6400,by decide,by decide⟩ : ℚ) (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7887_0_0v (by simp) n7887_0_0t5
private theorem n7887_0_0j6 : SpanFeatureComponent (atomOwner ⟨7887,by decide⟩) 132 (⟨4251,6400,by decide,by decide⟩ : ℚ) (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7887_0_0v (fun _ => activeSpan132) n7887_0_0t6
private theorem n7887_0_0j7 : SpanFeatureComponent (atomOwner ⟨7887,by decide⟩) 132 (⟨4251,6400,by decide,by decide⟩ : ℚ) (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7887_0_0v (by simp) n7887_0_0t7
private theorem n7887_0_0j8 : SpanFeatureComponent (atomOwner ⟨7887,by decide⟩) 132 (⟨4251,6400,by decide,by decide⟩ : ℚ) (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7887_0_0v (by simp) n7887_0_0t8
private theorem n7887_0_0j9 : SpanFeatureComponent (atomOwner ⟨7887,by decide⟩) 132 (⟨4251,6400,by decide,by decide⟩ : ℚ) (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7887_0_0v (by simp) n7887_0_0t9
private theorem n7887_0_0j4 : SpanFeatureComponent (atomOwner ⟨7887,by decide⟩) 132 (⟨4251,6400,by decide,by decide⟩ : ℚ) (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7887_valid endpointValue7888_valid endpointPass7887_4
private theorem n7887_0_0j10 : SpanFeatureComponent (atomOwner ⟨7887,by decide⟩) 132 (⟨4251,6400,by decide,by decide⟩ : ℚ) (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7887_valid endpointValue7888_valid endpointPass7887_10
theorem atomReplay7887 : Numerics.SpanFeatureBounds (atomOwner ⟨7887,by decide⟩) (atomSpan ⟨7887,by decide⟩) (atomLeft ⟨7887,by decide⟩) (atomRight ⟨7887,by decide⟩) := by
  have hs : atomSpan ⟨7887,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7887,by decide⟩ = (⟨4251,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7887,by decide⟩ = (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7887_0_0j0
  · exact n7887_0_0j1
  · exact n7887_0_0j2
  · exact n7887_0_0j3
  · exact n7887_0_0j4
  · exact n7887_0_0j5
  · exact n7887_0_0j6
  · exact n7887_0_0j7
  · exact n7887_0_0j8
  · exact n7887_0_0j9
  · exact n7887_0_0j10
private theorem n7888_0_0j0 : SpanFeatureComponent (atomOwner ⟨7888,by decide⟩) 132 (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7888_0_0v (by simp) n7888_0_0t0
private theorem n7888_0_0j1 : SpanFeatureComponent (atomOwner ⟨7888,by decide⟩) 132 (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7888_0_0v (by simp) n7888_0_0t1
private theorem n7888_0_0j2 : SpanFeatureComponent (atomOwner ⟨7888,by decide⟩) 132 (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7888_0_0v (by simp) n7888_0_0t2
private theorem n7888_0_0j3 : SpanFeatureComponent (atomOwner ⟨7888,by decide⟩) 132 (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7888_0_0v (by simp) n7888_0_0t3
private theorem n7888_0_0j5 : SpanFeatureComponent (atomOwner ⟨7888,by decide⟩) 132 (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7888_0_0v (by simp) n7888_0_0t5
private theorem n7888_0_0j6 : SpanFeatureComponent (atomOwner ⟨7888,by decide⟩) 132 (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7888_0_0v (fun _ => activeSpan132) n7888_0_0t6
private theorem n7888_0_0j7 : SpanFeatureComponent (atomOwner ⟨7888,by decide⟩) 132 (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7888_0_0v (by simp) n7888_0_0t7
private theorem n7888_0_0j8 : SpanFeatureComponent (atomOwner ⟨7888,by decide⟩) 132 (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7888_0_0v (by simp) n7888_0_0t8
private theorem n7888_0_0j9 : SpanFeatureComponent (atomOwner ⟨7888,by decide⟩) 132 (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7888_0_0v (by simp) n7888_0_0t9
private theorem n7888_0_0j4 : SpanFeatureComponent (atomOwner ⟨7888,by decide⟩) 132 (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7888_valid endpointValue7889_valid endpointPass7888_4
private theorem n7888_0_0j10 : SpanFeatureComponent (atomOwner ⟨7888,by decide⟩) 132 (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7888_valid endpointValue7889_valid endpointPass7888_10
theorem atomReplay7888 : Numerics.SpanFeatureBounds (atomOwner ⟨7888,by decide⟩) (atomSpan ⟨7888,by decide⟩) (atomLeft ⟨7888,by decide⟩) (atomRight ⟨7888,by decide⟩) := by
  have hs : atomSpan ⟨7888,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7888,by decide⟩ = (⟨30088433087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7888,by decide⟩ = (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7888_0_0j0
  · exact n7888_0_0j1
  · exact n7888_0_0j2
  · exact n7888_0_0j3
  · exact n7888_0_0j4
  · exact n7888_0_0j5
  · exact n7888_0_0j6
  · exact n7888_0_0j7
  · exact n7888_0_0j8
  · exact n7888_0_0j9
  · exact n7888_0_0j10
private theorem n7889_0_0j0 : SpanFeatureComponent (atomOwner ⟨7889,by decide⟩) 132 (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) (⟨222882163,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7889_0_0v (by simp) n7889_0_0t0
private theorem n7889_0_0j1 : SpanFeatureComponent (atomOwner ⟨7889,by decide⟩) 132 (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) (⟨222882163,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7889_0_0v (by simp) n7889_0_0t1
private theorem n7889_0_0j2 : SpanFeatureComponent (atomOwner ⟨7889,by decide⟩) 132 (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) (⟨222882163,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7889_0_0v (by simp) n7889_0_0t2
private theorem n7889_0_0j3 : SpanFeatureComponent (atomOwner ⟨7889,by decide⟩) 132 (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) (⟨222882163,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7889_0_0v (by simp) n7889_0_0t3
private theorem n7889_0_0j5 : SpanFeatureComponent (atomOwner ⟨7889,by decide⟩) 132 (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) (⟨222882163,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7889_0_0v (by simp) n7889_0_0t5
private theorem n7889_0_0j6 : SpanFeatureComponent (atomOwner ⟨7889,by decide⟩) 132 (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) (⟨222882163,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7889_0_0v (fun _ => activeSpan132) n7889_0_0t6
private theorem n7889_0_0j7 : SpanFeatureComponent (atomOwner ⟨7889,by decide⟩) 132 (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) (⟨222882163,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7889_0_0v (by simp) n7889_0_0t7
private theorem n7889_0_0j8 : SpanFeatureComponent (atomOwner ⟨7889,by decide⟩) 132 (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) (⟨222882163,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7889_0_0v (by simp) n7889_0_0t8
private theorem n7889_0_0j9 : SpanFeatureComponent (atomOwner ⟨7889,by decide⟩) 132 (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) (⟨222882163,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7889_0_0v (by simp) n7889_0_0t9
private theorem n7889_0_0j4 : SpanFeatureComponent (atomOwner ⟨7889,by decide⟩) 132 (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) (⟨222882163,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7889_valid endpointValue7890_valid endpointPass7889_4
private theorem n7889_0_0j10 : SpanFeatureComponent (atomOwner ⟨7889,by decide⟩) 132 (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) (⟨222882163,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7889_valid endpointValue7890_valid endpointPass7889_10
theorem atomReplay7889 : Numerics.SpanFeatureBounds (atomOwner ⟨7889,by decide⟩) (atomSpan ⟨7889,by decide⟩) (atomLeft ⟨7889,by decide⟩) (atomRight ⟨7889,by decide⟩) := by
  have hs : atomSpan ⟨7889,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7889,by decide⟩ = (⟨3761095391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7889,by decide⟩ = (⟨222882163,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7889_0_0j0
  · exact n7889_0_0j1
  · exact n7889_0_0j2
  · exact n7889_0_0j3
  · exact n7889_0_0j4
  · exact n7889_0_0j5
  · exact n7889_0_0j6
  · exact n7889_0_0j7
  · exact n7889_0_0j8
  · exact n7889_0_0j9
  · exact n7889_0_0j10
private theorem n7890_0_0j0 : SpanFeatureComponent (atomOwner ⟨7890,by decide⟩) 132 (⟨222882163,335544320,by decide,by decide⟩ : ℚ) (⟨470147183,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7890_0_0v (by simp) n7890_0_0t0
private theorem n7890_0_0j1 : SpanFeatureComponent (atomOwner ⟨7890,by decide⟩) 132 (⟨222882163,335544320,by decide,by decide⟩ : ℚ) (⟨470147183,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7890_0_0v (by simp) n7890_0_0t1
private theorem n7890_0_0j2 : SpanFeatureComponent (atomOwner ⟨7890,by decide⟩) 132 (⟨222882163,335544320,by decide,by decide⟩ : ℚ) (⟨470147183,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7890_0_0v (by simp) n7890_0_0t2
private theorem n7890_0_0j3 : SpanFeatureComponent (atomOwner ⟨7890,by decide⟩) 132 (⟨222882163,335544320,by decide,by decide⟩ : ℚ) (⟨470147183,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7890_0_0v (by simp) n7890_0_0t3
private theorem n7890_0_0j5 : SpanFeatureComponent (atomOwner ⟨7890,by decide⟩) 132 (⟨222882163,335544320,by decide,by decide⟩ : ℚ) (⟨470147183,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7890_0_0v (by simp) n7890_0_0t5
private theorem n7890_0_0j6 : SpanFeatureComponent (atomOwner ⟨7890,by decide⟩) 132 (⟨222882163,335544320,by decide,by decide⟩ : ℚ) (⟨470147183,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7890_0_0v (fun _ => activeSpan132) n7890_0_0t6
private theorem n7890_0_0j7 : SpanFeatureComponent (atomOwner ⟨7890,by decide⟩) 132 (⟨222882163,335544320,by decide,by decide⟩ : ℚ) (⟨470147183,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7890_0_0v (by simp) n7890_0_0t7
private theorem n7890_0_0j8 : SpanFeatureComponent (atomOwner ⟨7890,by decide⟩) 132 (⟨222882163,335544320,by decide,by decide⟩ : ℚ) (⟨470147183,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7890_0_0v (by simp) n7890_0_0t8
private theorem n7890_0_0j9 : SpanFeatureComponent (atomOwner ⟨7890,by decide⟩) 132 (⟨222882163,335544320,by decide,by decide⟩ : ℚ) (⟨470147183,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7890_0_0v (by simp) n7890_0_0t9
private theorem n7890_0_0j4 : SpanFeatureComponent (atomOwner ⟨7890,by decide⟩) 132 (⟨222882163,335544320,by decide,by decide⟩ : ℚ) (⟨470147183,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7890_valid endpointValue7891_valid endpointPass7890_4
private theorem n7890_0_0j10 : SpanFeatureComponent (atomOwner ⟨7890,by decide⟩) 132 (⟨222882163,335544320,by decide,by decide⟩ : ℚ) (⟨470147183,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7890_valid endpointValue7891_valid endpointPass7890_10
theorem atomReplay7890 : Numerics.SpanFeatureBounds (atomOwner ⟨7890,by decide⟩) (atomSpan ⟨7890,by decide⟩) (atomLeft ⟨7890,by decide⟩) (atomRight ⟨7890,by decide⟩) := by
  have hs : atomSpan ⟨7890,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7890,by decide⟩ = (⟨222882163,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7890,by decide⟩ = (⟨470147183,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7890_0_0j0
  · exact n7890_0_0j1
  · exact n7890_0_0j2
  · exact n7890_0_0j3
  · exact n7890_0_0j4
  · exact n7890_0_0j5
  · exact n7890_0_0j6
  · exact n7890_0_0j7
  · exact n7890_0_0j8
  · exact n7890_0_0j9
  · exact n7890_0_0j10
private theorem n7891_0_0j0 : SpanFeatureComponent (atomOwner ⟨7891,by decide⟩) 132 (⟨470147183,707788800,by decide,by decide⟩ : ℚ) (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7891_0_0v (by simp) n7891_0_0t0
private theorem n7891_0_0j1 : SpanFeatureComponent (atomOwner ⟨7891,by decide⟩) 132 (⟨470147183,707788800,by decide,by decide⟩ : ℚ) (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7891_0_0v (by simp) n7891_0_0t1
private theorem n7891_0_0j2 : SpanFeatureComponent (atomOwner ⟨7891,by decide⟩) 132 (⟨470147183,707788800,by decide,by decide⟩ : ℚ) (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7891_0_0v (by simp) n7891_0_0t2
private theorem n7891_0_0j3 : SpanFeatureComponent (atomOwner ⟨7891,by decide⟩) 132 (⟨470147183,707788800,by decide,by decide⟩ : ℚ) (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7891_0_0v (by simp) n7891_0_0t3
private theorem n7891_0_0j5 : SpanFeatureComponent (atomOwner ⟨7891,by decide⟩) 132 (⟨470147183,707788800,by decide,by decide⟩ : ℚ) (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7891_0_0v (by simp) n7891_0_0t5
private theorem n7891_0_0j6 : SpanFeatureComponent (atomOwner ⟨7891,by decide⟩) 132 (⟨470147183,707788800,by decide,by decide⟩ : ℚ) (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7891_0_0v (fun _ => activeSpan132) n7891_0_0t6
private theorem n7891_0_0j7 : SpanFeatureComponent (atomOwner ⟨7891,by decide⟩) 132 (⟨470147183,707788800,by decide,by decide⟩ : ℚ) (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7891_0_0v (by simp) n7891_0_0t7
private theorem n7891_0_0j8 : SpanFeatureComponent (atomOwner ⟨7891,by decide⟩) 132 (⟨470147183,707788800,by decide,by decide⟩ : ℚ) (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7891_0_0v (by simp) n7891_0_0t8
private theorem n7891_0_0j9 : SpanFeatureComponent (atomOwner ⟨7891,by decide⟩) 132 (⟨470147183,707788800,by decide,by decide⟩ : ℚ) (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7891_0_0v (by simp) n7891_0_0t9
private theorem n7891_0_0j4 : SpanFeatureComponent (atomOwner ⟨7891,by decide⟩) 132 (⟨470147183,707788800,by decide,by decide⟩ : ℚ) (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7891_valid endpointValue7892_valid endpointPass7891_4
private theorem n7891_0_0j10 : SpanFeatureComponent (atomOwner ⟨7891,by decide⟩) 132 (⟨470147183,707788800,by decide,by decide⟩ : ℚ) (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7891_valid endpointValue7892_valid endpointPass7891_10
theorem atomReplay7891 : Numerics.SpanFeatureBounds (atomOwner ⟨7891,by decide⟩) (atomSpan ⟨7891,by decide⟩) (atomLeft ⟨7891,by decide⟩) (atomRight ⟨7891,by decide⟩) := by
  have hs : atomSpan ⟨7891,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7891,by decide⟩ = (⟨470147183,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7891,by decide⟩ = (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7891_0_0j0
  · exact n7891_0_0j1
  · exact n7891_0_0j2
  · exact n7891_0_0j3
  · exact n7891_0_0j4
  · exact n7891_0_0j5
  · exact n7891_0_0j6
  · exact n7891_0_0j7
  · exact n7891_0_0j8
  · exact n7891_0_0j9
  · exact n7891_0_0j10
private theorem n7892_0_0j0 : SpanFeatureComponent (atomOwner ⟨7892,by decide⟩) 132 (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) (⟨139305887,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7892_0_0v (by simp) n7892_0_0t0
private theorem n7892_0_0j1 : SpanFeatureComponent (atomOwner ⟨7892,by decide⟩) 132 (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) (⟨139305887,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7892_0_0v (by simp) n7892_0_0t1
private theorem n7892_0_0j2 : SpanFeatureComponent (atomOwner ⟨7892,by decide⟩) 132 (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) (⟨139305887,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7892_0_0v (by simp) n7892_0_0t2
private theorem n7892_0_0j3 : SpanFeatureComponent (atomOwner ⟨7892,by decide⟩) 132 (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) (⟨139305887,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7892_0_0v (by simp) n7892_0_0t3
private theorem n7892_0_0j5 : SpanFeatureComponent (atomOwner ⟨7892,by decide⟩) 132 (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) (⟨139305887,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7892_0_0v (by simp) n7892_0_0t5
private theorem n7892_0_0j6 : SpanFeatureComponent (atomOwner ⟨7892,by decide⟩) 132 (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) (⟨139305887,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7892_0_0v (fun _ => activeSpan132) n7892_0_0t6
private theorem n7892_0_0j7 : SpanFeatureComponent (atomOwner ⟨7892,by decide⟩) 132 (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) (⟨139305887,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7892_0_0v (by simp) n7892_0_0t7
private theorem n7892_0_0j8 : SpanFeatureComponent (atomOwner ⟨7892,by decide⟩) 132 (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) (⟨139305887,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7892_0_0v (by simp) n7892_0_0t8
private theorem n7892_0_0j9 : SpanFeatureComponent (atomOwner ⟨7892,by decide⟩) 132 (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) (⟨139305887,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7892_0_0v (by simp) n7892_0_0t9
private theorem n7892_0_0j4 : SpanFeatureComponent (atomOwner ⟨7892,by decide⟩) 132 (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) (⟨139305887,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7892_valid endpointValue7893_valid endpointPass7892_4
private theorem n7892_0_0j10 : SpanFeatureComponent (atomOwner ⟨7892,by decide⟩) 132 (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) (⟨139305887,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7892_valid endpointValue7893_valid endpointPass7892_10
theorem atomReplay7892 : Numerics.SpanFeatureBounds (atomOwner ⟨7892,by decide⟩) (atomSpan ⟨7892,by decide⟩) (atomLeft ⟨7892,by decide⟩) (atomRight ⟨7892,by decide⟩) := by
  have hs : atomSpan ⟨7892,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7892,by decide⟩ = (⟨30089746243,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7892,by decide⟩ = (⟨139305887,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7892_0_0j0
  · exact n7892_0_0j1
  · exact n7892_0_0j2
  · exact n7892_0_0j3
  · exact n7892_0_0j4
  · exact n7892_0_0j5
  · exact n7892_0_0j6
  · exact n7892_0_0j7
  · exact n7892_0_0j8
  · exact n7892_0_0j9
  · exact n7892_0_0j10
private theorem n7893_0_0j0 : SpanFeatureComponent (atomOwner ⟨7893,by decide⟩) 132 (⟨139305887,209715200,by decide,by decide⟩ : ℚ) (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7893_0_0v (by simp) n7893_0_0t0
private theorem n7893_0_0j1 : SpanFeatureComponent (atomOwner ⟨7893,by decide⟩) 132 (⟨139305887,209715200,by decide,by decide⟩ : ℚ) (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7893_0_0v (by simp) n7893_0_0t1
private theorem n7893_0_0j2 : SpanFeatureComponent (atomOwner ⟨7893,by decide⟩) 132 (⟨139305887,209715200,by decide,by decide⟩ : ℚ) (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7893_0_0v (by simp) n7893_0_0t2
private theorem n7893_0_0j3 : SpanFeatureComponent (atomOwner ⟨7893,by decide⟩) 132 (⟨139305887,209715200,by decide,by decide⟩ : ℚ) (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7893_0_0v (by simp) n7893_0_0t3
private theorem n7893_0_0j5 : SpanFeatureComponent (atomOwner ⟨7893,by decide⟩) 132 (⟨139305887,209715200,by decide,by decide⟩ : ℚ) (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7893_0_0v (by simp) n7893_0_0t5
private theorem n7893_0_0j6 : SpanFeatureComponent (atomOwner ⟨7893,by decide⟩) 132 (⟨139305887,209715200,by decide,by decide⟩ : ℚ) (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7893_0_0v (fun _ => activeSpan132) n7893_0_0t6
private theorem n7893_0_0j7 : SpanFeatureComponent (atomOwner ⟨7893,by decide⟩) 132 (⟨139305887,209715200,by decide,by decide⟩ : ℚ) (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7893_0_0v (by simp) n7893_0_0t7
private theorem n7893_0_0j8 : SpanFeatureComponent (atomOwner ⟨7893,by decide⟩) 132 (⟨139305887,209715200,by decide,by decide⟩ : ℚ) (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7893_0_0v (by simp) n7893_0_0t8
private theorem n7893_0_0j9 : SpanFeatureComponent (atomOwner ⟨7893,by decide⟩) 132 (⟨139305887,209715200,by decide,by decide⟩ : ℚ) (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7893_0_0v (by simp) n7893_0_0t9
private theorem n7893_0_0j4 : SpanFeatureComponent (atomOwner ⟨7893,by decide⟩) 132 (⟨139305887,209715200,by decide,by decide⟩ : ℚ) (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7893_valid endpointValue7894_valid endpointPass7893_4
private theorem n7893_0_0j10 : SpanFeatureComponent (atomOwner ⟨7893,by decide⟩) 132 (⟨139305887,209715200,by decide,by decide⟩ : ℚ) (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7893_valid endpointValue7894_valid endpointPass7893_10
theorem atomReplay7893 : Numerics.SpanFeatureBounds (atomOwner ⟨7893,by decide⟩) (atomSpan ⟨7893,by decide⟩) (atomLeft ⟨7893,by decide⟩) (atomRight ⟨7893,by decide⟩) := by
  have hs : atomSpan ⟨7893,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7893,by decide⟩ = (⟨139305887,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7893,by decide⟩ = (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7893_0_0j0
  · exact n7893_0_0j1
  · exact n7893_0_0j2
  · exact n7893_0_0j3
  · exact n7893_0_0j4
  · exact n7893_0_0j5
  · exact n7893_0_0j6
  · exact n7893_0_0j7
  · exact n7893_0_0j8
  · exact n7893_0_0j9
  · exact n7893_0_0j10
private theorem n7894_0_0j0 : SpanFeatureComponent (atomOwner ⟨7894,by decide⟩) 132 (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) (⟨11754187,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7894_0_0v (by simp) n7894_0_0t0
private theorem n7894_0_0j1 : SpanFeatureComponent (atomOwner ⟨7894,by decide⟩) 132 (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) (⟨11754187,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7894_0_0v (by simp) n7894_0_0t1
private theorem n7894_0_0j2 : SpanFeatureComponent (atomOwner ⟨7894,by decide⟩) 132 (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) (⟨11754187,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7894_0_0v (by simp) n7894_0_0t2
private theorem n7894_0_0j3 : SpanFeatureComponent (atomOwner ⟨7894,by decide⟩) 132 (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) (⟨11754187,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7894_0_0v (by simp) n7894_0_0t3
private theorem n7894_0_0j5 : SpanFeatureComponent (atomOwner ⟨7894,by decide⟩) 132 (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) (⟨11754187,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7894_0_0v (by simp) n7894_0_0t5
private theorem n7894_0_0j6 : SpanFeatureComponent (atomOwner ⟨7894,by decide⟩) 132 (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) (⟨11754187,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7894_0_0v (fun _ => activeSpan132) n7894_0_0t6
private theorem n7894_0_0j7 : SpanFeatureComponent (atomOwner ⟨7894,by decide⟩) 132 (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) (⟨11754187,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7894_0_0v (by simp) n7894_0_0t7
private theorem n7894_0_0j8 : SpanFeatureComponent (atomOwner ⟨7894,by decide⟩) 132 (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) (⟨11754187,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7894_0_0v (by simp) n7894_0_0t8
private theorem n7894_0_0j9 : SpanFeatureComponent (atomOwner ⟨7894,by decide⟩) 132 (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) (⟨11754187,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7894_0_0v (by simp) n7894_0_0t9
private theorem n7894_0_0j4 : SpanFeatureComponent (atomOwner ⟨7894,by decide⟩) 132 (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) (⟨11754187,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7894_valid endpointValue7895_valid endpointPass7894_4
private theorem n7894_0_0j10 : SpanFeatureComponent (atomOwner ⟨7894,by decide⟩) 132 (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) (⟨11754187,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7894_valid endpointValue7895_valid endpointPass7894_10
theorem atomReplay7894 : Numerics.SpanFeatureBounds (atomOwner ⟨7894,by decide⟩) (atomSpan ⟨7894,by decide⟩) (atomLeft ⟨7894,by decide⟩) (atomRight ⟨7894,by decide⟩) := by
  have hs : atomSpan ⟨7894,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7894,by decide⟩ = (⟨30090395753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7894,by decide⟩ = (⟨11754187,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7894_0_0j0
  · exact n7894_0_0j1
  · exact n7894_0_0j2
  · exact n7894_0_0j3
  · exact n7894_0_0j4
  · exact n7894_0_0j5
  · exact n7894_0_0j6
  · exact n7894_0_0j7
  · exact n7894_0_0j8
  · exact n7894_0_0j9
  · exact n7894_0_0j10
private theorem n7895_0_0j0 : SpanFeatureComponent (atomOwner ⟨7895,by decide⟩) 132 (⟨11754187,17694720,by decide,by decide⟩ : ℚ) (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7895_0_0v (by simp) n7895_0_0t0
private theorem n7895_0_0j1 : SpanFeatureComponent (atomOwner ⟨7895,by decide⟩) 132 (⟨11754187,17694720,by decide,by decide⟩ : ℚ) (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7895_0_0v (by simp) n7895_0_0t1
private theorem n7895_0_0j2 : SpanFeatureComponent (atomOwner ⟨7895,by decide⟩) 132 (⟨11754187,17694720,by decide,by decide⟩ : ℚ) (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7895_0_0v (by simp) n7895_0_0t2
private theorem n7895_0_0j3 : SpanFeatureComponent (atomOwner ⟨7895,by decide⟩) 132 (⟨11754187,17694720,by decide,by decide⟩ : ℚ) (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7895_0_0v (by simp) n7895_0_0t3
private theorem n7895_0_0j5 : SpanFeatureComponent (atomOwner ⟨7895,by decide⟩) 132 (⟨11754187,17694720,by decide,by decide⟩ : ℚ) (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7895_0_0v (by simp) n7895_0_0t5
private theorem n7895_0_0j6 : SpanFeatureComponent (atomOwner ⟨7895,by decide⟩) 132 (⟨11754187,17694720,by decide,by decide⟩ : ℚ) (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7895_0_0v (fun _ => activeSpan132) n7895_0_0t6
private theorem n7895_0_0j7 : SpanFeatureComponent (atomOwner ⟨7895,by decide⟩) 132 (⟨11754187,17694720,by decide,by decide⟩ : ℚ) (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7895_0_0v (by simp) n7895_0_0t7
private theorem n7895_0_0j8 : SpanFeatureComponent (atomOwner ⟨7895,by decide⟩) 132 (⟨11754187,17694720,by decide,by decide⟩ : ℚ) (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7895_0_0v (by simp) n7895_0_0t8
private theorem n7895_0_0j9 : SpanFeatureComponent (atomOwner ⟨7895,by decide⟩) 132 (⟨11754187,17694720,by decide,by decide⟩ : ℚ) (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7895_0_0v (by simp) n7895_0_0t9
private theorem n7895_0_0j4 : SpanFeatureComponent (atomOwner ⟨7895,by decide⟩) 132 (⟨11754187,17694720,by decide,by decide⟩ : ℚ) (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7895_valid endpointValue7896_valid endpointPass7895_4
private theorem n7895_0_0j10 : SpanFeatureComponent (atomOwner ⟨7895,by decide⟩) 132 (⟨11754187,17694720,by decide,by decide⟩ : ℚ) (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7895_valid endpointValue7896_valid endpointPass7895_10
theorem atomReplay7895 : Numerics.SpanFeatureBounds (atomOwner ⟨7895,by decide⟩) (atomSpan ⟨7895,by decide⟩) (atomLeft ⟨7895,by decide⟩) (atomRight ⟨7895,by decide⟩) := by
  have hs : atomSpan ⟨7895,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7895,by decide⟩ = (⟨11754187,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7895,by decide⟩ = (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7895_0_0j0
  · exact n7895_0_0j1
  · exact n7895_0_0j2
  · exact n7895_0_0j3
  · exact n7895_0_0j4
  · exact n7895_0_0j5
  · exact n7895_0_0j6
  · exact n7895_0_0j7
  · exact n7895_0_0j8
  · exact n7895_0_0j9
  · exact n7895_0_0j10
private theorem n7896_0_0j0 : SpanFeatureComponent (atomOwner ⟨7896,by decide⟩) 132 (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7896_0_0v (by simp) n7896_0_0t0
private theorem n7896_0_0j1 : SpanFeatureComponent (atomOwner ⟨7896,by decide⟩) 132 (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7896_0_0v (by simp) n7896_0_0t1
private theorem n7896_0_0j2 : SpanFeatureComponent (atomOwner ⟨7896,by decide⟩) 132 (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7896_0_0v (by simp) n7896_0_0t2
private theorem n7896_0_0j3 : SpanFeatureComponent (atomOwner ⟨7896,by decide⟩) 132 (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7896_0_0v (by simp) n7896_0_0t3
private theorem n7896_0_0j5 : SpanFeatureComponent (atomOwner ⟨7896,by decide⟩) 132 (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7896_0_0v (by simp) n7896_0_0t5
private theorem n7896_0_0j6 : SpanFeatureComponent (atomOwner ⟨7896,by decide⟩) 132 (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7896_0_0v (fun _ => activeSpan132) n7896_0_0t6
private theorem n7896_0_0j7 : SpanFeatureComponent (atomOwner ⟨7896,by decide⟩) 132 (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7896_0_0v (by simp) n7896_0_0t7
private theorem n7896_0_0j8 : SpanFeatureComponent (atomOwner ⟨7896,by decide⟩) 132 (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7896_0_0v (by simp) n7896_0_0t8
private theorem n7896_0_0j9 : SpanFeatureComponent (atomOwner ⟨7896,by decide⟩) 132 (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7896_0_0v (by simp) n7896_0_0t9
private theorem n7896_0_0j4 : SpanFeatureComponent (atomOwner ⟨7896,by decide⟩) 132 (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7896_valid endpointValue7897_valid endpointPass7896_4
private theorem n7896_0_0j10 : SpanFeatureComponent (atomOwner ⟨7896,by decide⟩) 132 (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7896_valid endpointValue7897_valid endpointPass7896_10
theorem atomReplay7896 : Numerics.SpanFeatureBounds (atomOwner ⟨7896,by decide⟩) (atomSpan ⟨7896,by decide⟩) (atomLeft ⟨7896,by decide⟩) (atomRight ⟨7896,by decide⟩) := by
  have hs : atomSpan ⟨7896,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7896,by decide⟩ = (⟨1114482981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7896,by decide⟩ = (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7896_0_0j0
  · exact n7896_0_0j1
  · exact n7896_0_0j2
  · exact n7896_0_0j3
  · exact n7896_0_0j4
  · exact n7896_0_0j5
  · exact n7896_0_0j6
  · exact n7896_0_0j7
  · exact n7896_0_0j8
  · exact n7896_0_0j9
  · exact n7896_0_0j10
private theorem n7897_0_0j0 : SpanFeatureComponent (atomOwner ⟨7897,by decide⟩) 132 (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7897_0_0v (by simp) n7897_0_0t0
private theorem n7897_0_0j1 : SpanFeatureComponent (atomOwner ⟨7897,by decide⟩) 132 (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7897_0_0v (by simp) n7897_0_0t1
private theorem n7897_0_0j2 : SpanFeatureComponent (atomOwner ⟨7897,by decide⟩) 132 (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7897_0_0v (by simp) n7897_0_0t2
private theorem n7897_0_0j3 : SpanFeatureComponent (atomOwner ⟨7897,by decide⟩) 132 (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7897_0_0v (by simp) n7897_0_0t3
private theorem n7897_0_0j5 : SpanFeatureComponent (atomOwner ⟨7897,by decide⟩) 132 (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7897_0_0v (by simp) n7897_0_0t5
private theorem n7897_0_0j6 : SpanFeatureComponent (atomOwner ⟨7897,by decide⟩) 132 (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7897_0_0v (fun _ => activeSpan132) n7897_0_0t6
private theorem n7897_0_0j7 : SpanFeatureComponent (atomOwner ⟨7897,by decide⟩) 132 (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7897_0_0v (by simp) n7897_0_0t7
private theorem n7897_0_0j8 : SpanFeatureComponent (atomOwner ⟨7897,by decide⟩) 132 (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7897_0_0v (by simp) n7897_0_0t8
private theorem n7897_0_0j9 : SpanFeatureComponent (atomOwner ⟨7897,by decide⟩) 132 (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7897_0_0v (by simp) n7897_0_0t9
private theorem n7897_0_0j4 : SpanFeatureComponent (atomOwner ⟨7897,by decide⟩) 132 (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7897_valid endpointValue7898_valid endpointPass7897_4
private theorem n7897_0_0j10 : SpanFeatureComponent (atomOwner ⟨7897,by decide⟩) 132 (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7897_valid endpointValue7898_valid endpointPass7897_10
theorem atomReplay7897 : Numerics.SpanFeatureBounds (atomOwner ⟨7897,by decide⟩) (atomSpan ⟨7897,by decide⟩) (atomLeft ⟨7897,by decide⟩) (atomRight ⟨7897,by decide⟩) := by
  have hs : atomSpan ⟨7897,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7897,by decide⟩ = (⟨3761420131,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7897,by decide⟩ = (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7897_0_0j0
  · exact n7897_0_0j1
  · exact n7897_0_0j2
  · exact n7897_0_0j3
  · exact n7897_0_0j4
  · exact n7897_0_0j5
  · exact n7897_0_0j6
  · exact n7897_0_0j7
  · exact n7897_0_0j8
  · exact n7897_0_0j9
  · exact n7897_0_0j10
private theorem n7898_0_0j0 : SpanFeatureComponent (atomOwner ⟨7898,by decide⟩) 132 (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) (⟨17414351,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7898_0_0v (by simp) n7898_0_0t0
private theorem n7898_0_0j1 : SpanFeatureComponent (atomOwner ⟨7898,by decide⟩) 132 (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) (⟨17414351,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7898_0_0v (by simp) n7898_0_0t1
private theorem n7898_0_0j2 : SpanFeatureComponent (atomOwner ⟨7898,by decide⟩) 132 (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) (⟨17414351,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7898_0_0v (by simp) n7898_0_0t2
private theorem n7898_0_0j3 : SpanFeatureComponent (atomOwner ⟨7898,by decide⟩) 132 (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) (⟨17414351,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7898_0_0v (by simp) n7898_0_0t3
private theorem n7898_0_0j5 : SpanFeatureComponent (atomOwner ⟨7898,by decide⟩) 132 (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) (⟨17414351,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7898_0_0v (by simp) n7898_0_0t5
private theorem n7898_0_0j6 : SpanFeatureComponent (atomOwner ⟨7898,by decide⟩) 132 (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) (⟨17414351,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7898_0_0v (fun _ => activeSpan132) n7898_0_0t6
private theorem n7898_0_0j7 : SpanFeatureComponent (atomOwner ⟨7898,by decide⟩) 132 (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) (⟨17414351,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7898_0_0v (by simp) n7898_0_0t7
private theorem n7898_0_0j8 : SpanFeatureComponent (atomOwner ⟨7898,by decide⟩) 132 (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) (⟨17414351,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7898_0_0v (by simp) n7898_0_0t8
private theorem n7898_0_0j9 : SpanFeatureComponent (atomOwner ⟨7898,by decide⟩) 132 (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) (⟨17414351,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7898_0_0v (by simp) n7898_0_0t9
private theorem n7898_0_0j4 : SpanFeatureComponent (atomOwner ⟨7898,by decide⟩) 132 (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) (⟨17414351,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7898_valid endpointValue7899_valid endpointPass7898_4
private theorem n7898_0_0j10 : SpanFeatureComponent (atomOwner ⟨7898,by decide⟩) 132 (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) (⟨17414351,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7898_valid endpointValue7899_valid endpointPass7898_10
theorem atomReplay7898 : Numerics.SpanFeatureBounds (atomOwner ⟨7898,by decide⟩) (atomSpan ⟨7898,by decide⟩) (atomLeft ⟨7898,by decide⟩) (atomRight ⟨7898,by decide⟩) := by
  have hs : atomSpan ⟨7898,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7898,by decide⟩ = (⟨30091680397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7898,by decide⟩ = (⟨17414351,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7898_0_0j0
  · exact n7898_0_0j1
  · exact n7898_0_0j2
  · exact n7898_0_0j3
  · exact n7898_0_0j4
  · exact n7898_0_0j5
  · exact n7898_0_0j6
  · exact n7898_0_0j7
  · exact n7898_0_0j8
  · exact n7898_0_0j9
  · exact n7898_0_0j10
private theorem n7899_0_0j0 : SpanFeatureComponent (atomOwner ⟨7899,by decide⟩) 132 (⟨17414351,26214400,by decide,by decide⟩ : ℚ) (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7899_0_0v (by simp) n7899_0_0t0
private theorem n7899_0_0j1 : SpanFeatureComponent (atomOwner ⟨7899,by decide⟩) 132 (⟨17414351,26214400,by decide,by decide⟩ : ℚ) (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7899_0_0v (by simp) n7899_0_0t1
private theorem n7899_0_0j2 : SpanFeatureComponent (atomOwner ⟨7899,by decide⟩) 132 (⟨17414351,26214400,by decide,by decide⟩ : ℚ) (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7899_0_0v (by simp) n7899_0_0t2
private theorem n7899_0_0j3 : SpanFeatureComponent (atomOwner ⟨7899,by decide⟩) 132 (⟨17414351,26214400,by decide,by decide⟩ : ℚ) (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7899_0_0v (by simp) n7899_0_0t3
private theorem n7899_0_0j5 : SpanFeatureComponent (atomOwner ⟨7899,by decide⟩) 132 (⟨17414351,26214400,by decide,by decide⟩ : ℚ) (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7899_0_0v (by simp) n7899_0_0t5
private theorem n7899_0_0j6 : SpanFeatureComponent (atomOwner ⟨7899,by decide⟩) 132 (⟨17414351,26214400,by decide,by decide⟩ : ℚ) (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7899_0_0v (fun _ => activeSpan132) n7899_0_0t6
private theorem n7899_0_0j7 : SpanFeatureComponent (atomOwner ⟨7899,by decide⟩) 132 (⟨17414351,26214400,by decide,by decide⟩ : ℚ) (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7899_0_0v (by simp) n7899_0_0t7
private theorem n7899_0_0j8 : SpanFeatureComponent (atomOwner ⟨7899,by decide⟩) 132 (⟨17414351,26214400,by decide,by decide⟩ : ℚ) (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7899_0_0v (by simp) n7899_0_0t8
private theorem n7899_0_0j9 : SpanFeatureComponent (atomOwner ⟨7899,by decide⟩) 132 (⟨17414351,26214400,by decide,by decide⟩ : ℚ) (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7899_0_0v (by simp) n7899_0_0t9
private theorem n7899_0_0j4 : SpanFeatureComponent (atomOwner ⟨7899,by decide⟩) 132 (⟨17414351,26214400,by decide,by decide⟩ : ℚ) (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7899_valid endpointValue7900_valid endpointPass7899_4
private theorem n7899_0_0j10 : SpanFeatureComponent (atomOwner ⟨7899,by decide⟩) 132 (⟨17414351,26214400,by decide,by decide⟩ : ℚ) (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7899_valid endpointValue7900_valid endpointPass7899_10
theorem atomReplay7899 : Numerics.SpanFeatureBounds (atomOwner ⟨7899,by decide⟩) (atomSpan ⟨7899,by decide⟩) (atomLeft ⟨7899,by decide⟩) (atomRight ⟨7899,by decide⟩) := by
  have hs : atomSpan ⟨7899,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7899,by decide⟩ = (⟨17414351,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7899,by decide⟩ = (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7899_0_0j0
  · exact n7899_0_0j1
  · exact n7899_0_0j2
  · exact n7899_0_0j3
  · exact n7899_0_0j4
  · exact n7899_0_0j5
  · exact n7899_0_0j6
  · exact n7899_0_0j7
  · exact n7899_0_0j8
  · exact n7899_0_0j9
  · exact n7899_0_0j10
private theorem n7900_0_0j0 : SpanFeatureComponent (atomOwner ⟨7900,by decide⟩) 132 (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7900_0_0v (by simp) n7900_0_0t0
private theorem n7900_0_0j1 : SpanFeatureComponent (atomOwner ⟨7900,by decide⟩) 132 (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7900_0_0v (by simp) n7900_0_0t1
private theorem n7900_0_0j2 : SpanFeatureComponent (atomOwner ⟨7900,by decide⟩) 132 (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7900_0_0v (by simp) n7900_0_0t2
private theorem n7900_0_0j3 : SpanFeatureComponent (atomOwner ⟨7900,by decide⟩) 132 (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7900_0_0v (by simp) n7900_0_0t3
private theorem n7900_0_0j5 : SpanFeatureComponent (atomOwner ⟨7900,by decide⟩) 132 (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7900_0_0v (by simp) n7900_0_0t5
private theorem n7900_0_0j6 : SpanFeatureComponent (atomOwner ⟨7900,by decide⟩) 132 (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7900_0_0v (fun _ => activeSpan132) n7900_0_0t6
private theorem n7900_0_0j7 : SpanFeatureComponent (atomOwner ⟨7900,by decide⟩) 132 (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7900_0_0v (by simp) n7900_0_0t7
private theorem n7900_0_0j8 : SpanFeatureComponent (atomOwner ⟨7900,by decide⟩) 132 (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7900_0_0v (by simp) n7900_0_0t8
private theorem n7900_0_0j9 : SpanFeatureComponent (atomOwner ⟨7900,by decide⟩) 132 (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7900_0_0v (by simp) n7900_0_0t9
private theorem n7900_0_0j4 : SpanFeatureComponent (atomOwner ⟨7900,by decide⟩) 132 (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7900_valid endpointValue7901_valid endpointPass7900_4
private theorem n7900_0_0j10 : SpanFeatureComponent (atomOwner ⟨7900,by decide⟩) 132 (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7900_valid endpointValue7901_valid endpointPass7900_10
theorem atomReplay7900 : Numerics.SpanFeatureBounds (atomOwner ⟨7900,by decide⟩) (atomSpan ⟨7900,by decide⟩) (atomLeft ⟨7900,by decide⟩) (atomRight ⟨7900,by decide⟩) := by
  have hs : atomSpan ⟨7900,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7900,by decide⟩ = (⟨6018463087,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7900,by decide⟩ = (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7900_0_0j0
  · exact n7900_0_0j1
  · exact n7900_0_0j2
  · exact n7900_0_0j3
  · exact n7900_0_0j4
  · exact n7900_0_0j5
  · exact n7900_0_0j6
  · exact n7900_0_0j7
  · exact n7900_0_0j8
  · exact n7900_0_0j9
  · exact n7900_0_0j10
private theorem n7901_0_0j0 : SpanFeatureComponent (atomOwner ⟨7901,by decide⟩) 132 (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7901_0_0v (by simp) n7901_0_0t0
private theorem n7901_0_0j1 : SpanFeatureComponent (atomOwner ⟨7901,by decide⟩) 132 (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7901_0_0v (by simp) n7901_0_0t1
private theorem n7901_0_0j2 : SpanFeatureComponent (atomOwner ⟨7901,by decide⟩) 132 (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7901_0_0v (by simp) n7901_0_0t2
private theorem n7901_0_0j3 : SpanFeatureComponent (atomOwner ⟨7901,by decide⟩) 132 (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7901_0_0v (by simp) n7901_0_0t3
private theorem n7901_0_0j5 : SpanFeatureComponent (atomOwner ⟨7901,by decide⟩) 132 (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7901_0_0v (by simp) n7901_0_0t5
private theorem n7901_0_0j6 : SpanFeatureComponent (atomOwner ⟨7901,by decide⟩) 132 (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7901_0_0v (fun _ => activeSpan132) n7901_0_0t6
private theorem n7901_0_0j7 : SpanFeatureComponent (atomOwner ⟨7901,by decide⟩) 132 (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7901_0_0v (by simp) n7901_0_0t7
private theorem n7901_0_0j8 : SpanFeatureComponent (atomOwner ⟨7901,by decide⟩) 132 (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7901_0_0v (by simp) n7901_0_0t8
private theorem n7901_0_0j9 : SpanFeatureComponent (atomOwner ⟨7901,by decide⟩) 132 (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7901_0_0v (by simp) n7901_0_0t9
private theorem n7901_0_0j4 : SpanFeatureComponent (atomOwner ⟨7901,by decide⟩) 132 (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7901_valid endpointValue7902_valid endpointPass7901_4
private theorem n7901_0_0j10 : SpanFeatureComponent (atomOwner ⟨7901,by decide⟩) 132 (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7901_valid endpointValue7902_valid endpointPass7901_10
theorem atomReplay7901 : Numerics.SpanFeatureBounds (atomOwner ⟨7901,by decide⟩) (atomSpan ⟨7901,by decide⟩) (atomLeft ⟨7901,by decide⟩) (atomRight ⟨7901,by decide⟩) := by
  have hs : atomSpan ⟨7901,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7901,by decide⟩ = (⟨3761578889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7901,by decide⟩ = (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7901_0_0j0
  · exact n7901_0_0j1
  · exact n7901_0_0j2
  · exact n7901_0_0j3
  · exact n7901_0_0j4
  · exact n7901_0_0j5
  · exact n7901_0_0j6
  · exact n7901_0_0j7
  · exact n7901_0_0j8
  · exact n7901_0_0j9
  · exact n7901_0_0j10
private theorem n7902_0_0j0 : SpanFeatureComponent (atomOwner ⟨7902,by decide⟩) 132 (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) (⟨7346987,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7902_0_0v (by simp) n7902_0_0t0
private theorem n7902_0_0j1 : SpanFeatureComponent (atomOwner ⟨7902,by decide⟩) 132 (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) (⟨7346987,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7902_0_0v (by simp) n7902_0_0t1
private theorem n7902_0_0j2 : SpanFeatureComponent (atomOwner ⟨7902,by decide⟩) 132 (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) (⟨7346987,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7902_0_0v (by simp) n7902_0_0t2
private theorem n7902_0_0j3 : SpanFeatureComponent (atomOwner ⟨7902,by decide⟩) 132 (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) (⟨7346987,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7902_0_0v (by simp) n7902_0_0t3
private theorem n7902_0_0j5 : SpanFeatureComponent (atomOwner ⟨7902,by decide⟩) 132 (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) (⟨7346987,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7902_0_0v (by simp) n7902_0_0t5
private theorem n7902_0_0j6 : SpanFeatureComponent (atomOwner ⟨7902,by decide⟩) 132 (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) (⟨7346987,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7902_0_0v (fun _ => activeSpan132) n7902_0_0t6
private theorem n7902_0_0j7 : SpanFeatureComponent (atomOwner ⟨7902,by decide⟩) 132 (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) (⟨7346987,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7902_0_0v (by simp) n7902_0_0t7
private theorem n7902_0_0j8 : SpanFeatureComponent (atomOwner ⟨7902,by decide⟩) 132 (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) (⟨7346987,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7902_0_0v (by simp) n7902_0_0t8
private theorem n7902_0_0j9 : SpanFeatureComponent (atomOwner ⟨7902,by decide⟩) 132 (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) (⟨7346987,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7902_0_0v (by simp) n7902_0_0t9
private theorem n7902_0_0j4 : SpanFeatureComponent (atomOwner ⟨7902,by decide⟩) 132 (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) (⟨7346987,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7902_valid endpointValue7903_valid endpointPass7902_4
private theorem n7902_0_0j10 : SpanFeatureComponent (atomOwner ⟨7902,by decide⟩) 132 (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) (⟨7346987,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7902_valid endpointValue7903_valid endpointPass7902_10
theorem atomReplay7902 : Numerics.SpanFeatureBounds (atomOwner ⟨7902,by decide⟩) (atomSpan ⟨7902,by decide⟩) (atomLeft ⟨7902,by decide⟩) (atomRight ⟨7902,by decide⟩) := by
  have hs : atomSpan ⟨7902,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7902,by decide⟩ = (⟨1114553539,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7902,by decide⟩ = (⟨7346987,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7902_0_0j0
  · exact n7902_0_0j1
  · exact n7902_0_0j2
  · exact n7902_0_0j3
  · exact n7902_0_0j4
  · exact n7902_0_0j5
  · exact n7902_0_0j6
  · exact n7902_0_0j7
  · exact n7902_0_0j8
  · exact n7902_0_0j9
  · exact n7902_0_0j10
private theorem n7903_0_0j0 : SpanFeatureComponent (atomOwner ⟨7903,by decide⟩) 132 (⟨7346987,11059200,by decide,by decide⟩ : ℚ) (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7903_0_0v (by simp) n7903_0_0t0
private theorem n7903_0_0j1 : SpanFeatureComponent (atomOwner ⟨7903,by decide⟩) 132 (⟨7346987,11059200,by decide,by decide⟩ : ℚ) (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7903_0_0v (by simp) n7903_0_0t1
private theorem n7903_0_0j2 : SpanFeatureComponent (atomOwner ⟨7903,by decide⟩) 132 (⟨7346987,11059200,by decide,by decide⟩ : ℚ) (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7903_0_0v (by simp) n7903_0_0t2
private theorem n7903_0_0j3 : SpanFeatureComponent (atomOwner ⟨7903,by decide⟩) 132 (⟨7346987,11059200,by decide,by decide⟩ : ℚ) (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7903_0_0v (by simp) n7903_0_0t3
private theorem n7903_0_0j5 : SpanFeatureComponent (atomOwner ⟨7903,by decide⟩) 132 (⟨7346987,11059200,by decide,by decide⟩ : ℚ) (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7903_0_0v (by simp) n7903_0_0t5
private theorem n7903_0_0j6 : SpanFeatureComponent (atomOwner ⟨7903,by decide⟩) 132 (⟨7346987,11059200,by decide,by decide⟩ : ℚ) (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7903_0_0v (fun _ => activeSpan132) n7903_0_0t6
private theorem n7903_0_0j7 : SpanFeatureComponent (atomOwner ⟨7903,by decide⟩) 132 (⟨7346987,11059200,by decide,by decide⟩ : ℚ) (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7903_0_0v (by simp) n7903_0_0t7
private theorem n7903_0_0j8 : SpanFeatureComponent (atomOwner ⟨7903,by decide⟩) 132 (⟨7346987,11059200,by decide,by decide⟩ : ℚ) (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7903_0_0v (by simp) n7903_0_0t8
private theorem n7903_0_0j9 : SpanFeatureComponent (atomOwner ⟨7903,by decide⟩) 132 (⟨7346987,11059200,by decide,by decide⟩ : ℚ) (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7903_0_0v (by simp) n7903_0_0t9
private theorem n7903_0_0j4 : SpanFeatureComponent (atomOwner ⟨7903,by decide⟩) 132 (⟨7346987,11059200,by decide,by decide⟩ : ℚ) (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7903_valid endpointValue7904_valid endpointPass7903_4
private theorem n7903_0_0j10 : SpanFeatureComponent (atomOwner ⟨7903,by decide⟩) 132 (⟨7346987,11059200,by decide,by decide⟩ : ℚ) (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7903_valid endpointValue7904_valid endpointPass7903_10
theorem atomReplay7903 : Numerics.SpanFeatureBounds (atomOwner ⟨7903,by decide⟩) (atomSpan ⟨7903,by decide⟩) (atomLeft ⟨7903,by decide⟩) (atomRight ⟨7903,by decide⟩) := by
  have hs : atomSpan ⟨7903,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7903,by decide⟩ = (⟨7346987,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7903,by decide⟩ = (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7903_0_0j0
  · exact n7903_0_0j1
  · exact n7903_0_0j2
  · exact n7903_0_0j3
  · exact n7903_0_0j4
  · exact n7903_0_0j5
  · exact n7903_0_0j6
  · exact n7903_0_0j7
  · exact n7903_0_0j8
  · exact n7903_0_0j9
  · exact n7903_0_0j10

theorem replayPart246 : CoversIndices AtomReplayed 7872 7904 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7872 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7872
  · intro h
    exact atomReplay7873
  · intro h
    exact atomReplay7874
  · intro h
    exact atomReplay7875
  · intro h
    exact atomReplay7876
  · intro h
    exact atomReplay7877
  · intro h
    exact atomReplay7878
  · intro h
    exact atomReplay7879
  · intro h
    exact atomReplay7880
  · intro h
    exact atomReplay7881
  · intro h
    exact atomReplay7882
  · intro h
    exact atomReplay7883
  · intro h
    exact atomReplay7884
  · intro h
    exact atomReplay7885
  · intro h
    exact atomReplay7886
  · intro h
    exact atomReplay7887
  · intro h
    exact atomReplay7888
  · intro h
    exact atomReplay7889
  · intro h
    exact atomReplay7890
  · intro h
    exact atomReplay7891
  · intro h
    exact atomReplay7892
  · intro h
    exact atomReplay7893
  · intro h
    exact atomReplay7894
  · intro h
    exact atomReplay7895
  · intro h
    exact atomReplay7896
  · intro h
    exact atomReplay7897
  · intro h
    exact atomReplay7898
  · intro h
    exact atomReplay7899
  · intro h
    exact atomReplay7900
  · intro h
    exact atomReplay7901
  · intro h
    exact atomReplay7902
  · intro h
    exact atomReplay7903
end Frankl.CertificateFeature
