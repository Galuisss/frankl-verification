import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part193
import Frankl.CertificateFeatureReplay.Part191
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6176_0_0j0 : SpanFeatureComponent (atomOwner ⟨6176,by decide⟩) 130 (⟨17046407,26214400,by decide,by decide⟩ : ℚ) (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6176_0_0v (by simp) n6176_0_0t0
private theorem n6176_0_0j1 : SpanFeatureComponent (atomOwner ⟨6176,by decide⟩) 130 (⟨17046407,26214400,by decide,by decide⟩ : ℚ) (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6176_0_0v (by simp) n6176_0_0t1
private theorem n6176_0_0j2 : SpanFeatureComponent (atomOwner ⟨6176,by decide⟩) 130 (⟨17046407,26214400,by decide,by decide⟩ : ℚ) (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6176_0_0v (by simp) n6176_0_0t2
private theorem n6176_0_0j3 : SpanFeatureComponent (atomOwner ⟨6176,by decide⟩) 130 (⟨17046407,26214400,by decide,by decide⟩ : ℚ) (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6176_0_0v (by simp) n6176_0_0t3
private theorem n6176_0_0j5 : SpanFeatureComponent (atomOwner ⟨6176,by decide⟩) 130 (⟨17046407,26214400,by decide,by decide⟩ : ℚ) (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6176_0_0v (by simp) n6176_0_0t5
private theorem n6176_0_0j6 : SpanFeatureComponent (atomOwner ⟨6176,by decide⟩) 130 (⟨17046407,26214400,by decide,by decide⟩ : ℚ) (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6176_0_0v (fun _ => activeSpan130) n6176_0_0t6
private theorem n6176_0_0j7 : SpanFeatureComponent (atomOwner ⟨6176,by decide⟩) 130 (⟨17046407,26214400,by decide,by decide⟩ : ℚ) (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6176_0_0v (by simp) n6176_0_0t7
private theorem n6176_0_0j8 : SpanFeatureComponent (atomOwner ⟨6176,by decide⟩) 130 (⟨17046407,26214400,by decide,by decide⟩ : ℚ) (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6176_0_0v (by simp) n6176_0_0t8
private theorem n6176_0_0j9 : SpanFeatureComponent (atomOwner ⟨6176,by decide⟩) 130 (⟨17046407,26214400,by decide,by decide⟩ : ℚ) (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6176_0_0v (by simp) n6176_0_0t9
private theorem n6176_0_0j4 : SpanFeatureComponent (atomOwner ⟨6176,by decide⟩) 130 (⟨17046407,26214400,by decide,by decide⟩ : ℚ) (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6176_valid endpointValue6177_valid endpointPass6176_4
private theorem n6176_0_0j10 : SpanFeatureComponent (atomOwner ⟨6176,by decide⟩) 130 (⟨17046407,26214400,by decide,by decide⟩ : ℚ) (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6176_valid endpointValue6177_valid endpointPass6176_10
theorem atomReplay6176 : Numerics.SpanFeatureBounds (atomOwner ⟨6176,by decide⟩) (atomSpan ⟨6176,by decide⟩) (atomLeft ⟨6176,by decide⟩) (atomRight ⟨6176,by decide⟩) := by
  have hs : atomSpan ⟨6176,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6176,by decide⟩ = (⟨17046407,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6176,by decide⟩ = (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6176_0_0j0
  · exact n6176_0_0j1
  · exact n6176_0_0j2
  · exact n6176_0_0j3
  · exact n6176_0_0j4
  · exact n6176_0_0j5
  · exact n6176_0_0j6
  · exact n6176_0_0j7
  · exact n6176_0_0j8
  · exact n6176_0_0j9
  · exact n6176_0_0j10
private theorem n6177_0_0j0 : SpanFeatureComponent (atomOwner ⟨6177,by decide⟩) 130 (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6177_0_0v (by simp) n6177_0_0t0
private theorem n6177_0_0j1 : SpanFeatureComponent (atomOwner ⟨6177,by decide⟩) 130 (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6177_0_0v (by simp) n6177_0_0t1
private theorem n6177_0_0j2 : SpanFeatureComponent (atomOwner ⟨6177,by decide⟩) 130 (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6177_0_0v (by simp) n6177_0_0t2
private theorem n6177_0_0j3 : SpanFeatureComponent (atomOwner ⟨6177,by decide⟩) 130 (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6177_0_0v (by simp) n6177_0_0t3
private theorem n6177_0_0j5 : SpanFeatureComponent (atomOwner ⟨6177,by decide⟩) 130 (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6177_0_0v (by simp) n6177_0_0t5
private theorem n6177_0_0j6 : SpanFeatureComponent (atomOwner ⟨6177,by decide⟩) 130 (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6177_0_0v (fun _ => activeSpan130) n6177_0_0t6
private theorem n6177_0_0j7 : SpanFeatureComponent (atomOwner ⟨6177,by decide⟩) 130 (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6177_0_0v (by simp) n6177_0_0t7
private theorem n6177_0_0j8 : SpanFeatureComponent (atomOwner ⟨6177,by decide⟩) 130 (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6177_0_0v (by simp) n6177_0_0t8
private theorem n6177_0_0j9 : SpanFeatureComponent (atomOwner ⟨6177,by decide⟩) 130 (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6177_0_0v (by simp) n6177_0_0t9
private theorem n6177_0_0j4 : SpanFeatureComponent (atomOwner ⟨6177,by decide⟩) 130 (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6177_valid endpointValue6178_valid endpointPass6177_4
private theorem n6177_0_0j10 : SpanFeatureComponent (atomOwner ⟨6177,by decide⟩) 130 (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6177_valid endpointValue6178_valid endpointPass6177_10
theorem atomReplay6177 : Numerics.SpanFeatureBounds (atomOwner ⟨6177,by decide⟩) (atomSpan ⟨6177,by decide⟩) (atomLeft ⟨6177,by decide⟩) (atomRight ⟨6177,by decide⟩) := by
  have hs : atomSpan ⟨6177,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6177,by decide⟩ = (⟨29456405963,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6177,by decide⟩ = (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6177_0_0j0
  · exact n6177_0_0j1
  · exact n6177_0_0j2
  · exact n6177_0_0j3
  · exact n6177_0_0j4
  · exact n6177_0_0j5
  · exact n6177_0_0j6
  · exact n6177_0_0j7
  · exact n6177_0_0j8
  · exact n6177_0_0j9
  · exact n6177_0_0j10
private theorem n6178_0_0j0 : SpanFeatureComponent (atomOwner ⟨6178,by decide⟩) 130 (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6178_0_0v (by simp) n6178_0_0t0
private theorem n6178_0_0j1 : SpanFeatureComponent (atomOwner ⟨6178,by decide⟩) 130 (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6178_0_0v (by simp) n6178_0_0t1
private theorem n6178_0_0j2 : SpanFeatureComponent (atomOwner ⟨6178,by decide⟩) 130 (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6178_0_0v (by simp) n6178_0_0t2
private theorem n6178_0_0j3 : SpanFeatureComponent (atomOwner ⟨6178,by decide⟩) 130 (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6178_0_0v (by simp) n6178_0_0t3
private theorem n6178_0_0j5 : SpanFeatureComponent (atomOwner ⟨6178,by decide⟩) 130 (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6178_0_0v (by simp) n6178_0_0t5
private theorem n6178_0_0j6 : SpanFeatureComponent (atomOwner ⟨6178,by decide⟩) 130 (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6178_0_0v (fun _ => activeSpan130) n6178_0_0t6
private theorem n6178_0_0j7 : SpanFeatureComponent (atomOwner ⟨6178,by decide⟩) 130 (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6178_0_0v (by simp) n6178_0_0t7
private theorem n6178_0_0j8 : SpanFeatureComponent (atomOwner ⟨6178,by decide⟩) 130 (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6178_0_0v (by simp) n6178_0_0t8
private theorem n6178_0_0j9 : SpanFeatureComponent (atomOwner ⟨6178,by decide⟩) 130 (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6178_0_0v (by simp) n6178_0_0t9
private theorem n6178_0_0j4 : SpanFeatureComponent (atomOwner ⟨6178,by decide⟩) 130 (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6178_valid endpointValue6179_valid endpointPass6178_4
private theorem n6178_0_0j10 : SpanFeatureComponent (atomOwner ⟨6178,by decide⟩) 130 (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6178_valid endpointValue6179_valid endpointPass6178_10
theorem atomReplay6178 : Numerics.SpanFeatureBounds (atomOwner ⟨6178,by decide⟩) (atomSpan ⟨6178,by decide⟩) (atomLeft ⟨6178,by decide⟩) (atomRight ⟨6178,by decide⟩) := by
  have hs : atomSpan ⟨6178,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6178,by decide⟩ = (⟨736415557,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6178,by decide⟩ = (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6178_0_0j0
  · exact n6178_0_0j1
  · exact n6178_0_0j2
  · exact n6178_0_0j3
  · exact n6178_0_0j4
  · exact n6178_0_0j5
  · exact n6178_0_0j6
  · exact n6178_0_0j7
  · exact n6178_0_0j8
  · exact n6178_0_0j9
  · exact n6178_0_0j10
private theorem n6179_0_0j0 : SpanFeatureComponent (atomOwner ⟨6179,by decide⟩) 130 (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) (⟨1438333,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6179_0_0v (by simp) n6179_0_0t0
private theorem n6179_0_0j1 : SpanFeatureComponent (atomOwner ⟨6179,by decide⟩) 130 (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) (⟨1438333,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6179_0_0v (by simp) n6179_0_0t1
private theorem n6179_0_0j2 : SpanFeatureComponent (atomOwner ⟨6179,by decide⟩) 130 (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) (⟨1438333,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6179_0_0v (by simp) n6179_0_0t2
private theorem n6179_0_0j3 : SpanFeatureComponent (atomOwner ⟨6179,by decide⟩) 130 (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) (⟨1438333,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6179_0_0v (by simp) n6179_0_0t3
private theorem n6179_0_0j5 : SpanFeatureComponent (atomOwner ⟨6179,by decide⟩) 130 (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) (⟨1438333,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6179_0_0v (by simp) n6179_0_0t5
private theorem n6179_0_0j6 : SpanFeatureComponent (atomOwner ⟨6179,by decide⟩) 130 (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) (⟨1438333,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6179_0_0v (fun _ => activeSpan130) n6179_0_0t6
private theorem n6179_0_0j7 : SpanFeatureComponent (atomOwner ⟨6179,by decide⟩) 130 (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) (⟨1438333,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6179_0_0v (by simp) n6179_0_0t7
private theorem n6179_0_0j8 : SpanFeatureComponent (atomOwner ⟨6179,by decide⟩) 130 (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) (⟨1438333,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6179_0_0v (by simp) n6179_0_0t8
private theorem n6179_0_0j9 : SpanFeatureComponent (atomOwner ⟨6179,by decide⟩) 130 (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) (⟨1438333,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6179_0_0v (by simp) n6179_0_0t9
private theorem n6179_0_0j4 : SpanFeatureComponent (atomOwner ⟨6179,by decide⟩) 130 (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) (⟨1438333,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6179_valid endpointValue6180_valid endpointPass6179_4
private theorem n6179_0_0j10 : SpanFeatureComponent (atomOwner ⟨6179,by decide⟩) 130 (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) (⟨1438333,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6179_valid endpointValue6180_valid endpointPass6179_10
theorem atomReplay6179 : Numerics.SpanFeatureBounds (atomOwner ⟨6179,by decide⟩) (atomSpan ⟨6179,by decide⟩) (atomLeft ⟨6179,by decide⟩) (atomRight ⟨6179,by decide⟩) := by
  have hs : atomSpan ⟨6179,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6179,by decide⟩ = (⟨1090994083,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6179,by decide⟩ = (⟨1438333,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6179_0_0j0
  · exact n6179_0_0j1
  · exact n6179_0_0j2
  · exact n6179_0_0j3
  · exact n6179_0_0j4
  · exact n6179_0_0j5
  · exact n6179_0_0j6
  · exact n6179_0_0j7
  · exact n6179_0_0j8
  · exact n6179_0_0j9
  · exact n6179_0_0j10
private theorem n6180_0_0j0 : SpanFeatureComponent (atomOwner ⟨6180,by decide⟩) 130 (⟨1438333,2211840,by decide,by decide⟩ : ℚ) (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6180_0_0v (by simp) n6180_0_0t0
private theorem n6180_0_0j1 : SpanFeatureComponent (atomOwner ⟨6180,by decide⟩) 130 (⟨1438333,2211840,by decide,by decide⟩ : ℚ) (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6180_0_0v (by simp) n6180_0_0t1
private theorem n6180_0_0j2 : SpanFeatureComponent (atomOwner ⟨6180,by decide⟩) 130 (⟨1438333,2211840,by decide,by decide⟩ : ℚ) (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6180_0_0v (by simp) n6180_0_0t2
private theorem n6180_0_0j3 : SpanFeatureComponent (atomOwner ⟨6180,by decide⟩) 130 (⟨1438333,2211840,by decide,by decide⟩ : ℚ) (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6180_0_0v (by simp) n6180_0_0t3
private theorem n6180_0_0j5 : SpanFeatureComponent (atomOwner ⟨6180,by decide⟩) 130 (⟨1438333,2211840,by decide,by decide⟩ : ℚ) (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6180_0_0v (by simp) n6180_0_0t5
private theorem n6180_0_0j6 : SpanFeatureComponent (atomOwner ⟨6180,by decide⟩) 130 (⟨1438333,2211840,by decide,by decide⟩ : ℚ) (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6180_0_0v (fun _ => activeSpan130) n6180_0_0t6
private theorem n6180_0_0j7 : SpanFeatureComponent (atomOwner ⟨6180,by decide⟩) 130 (⟨1438333,2211840,by decide,by decide⟩ : ℚ) (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6180_0_0v (by simp) n6180_0_0t7
private theorem n6180_0_0j8 : SpanFeatureComponent (atomOwner ⟨6180,by decide⟩) 130 (⟨1438333,2211840,by decide,by decide⟩ : ℚ) (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6180_0_0v (by simp) n6180_0_0t8
private theorem n6180_0_0j9 : SpanFeatureComponent (atomOwner ⟨6180,by decide⟩) 130 (⟨1438333,2211840,by decide,by decide⟩ : ℚ) (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6180_0_0v (by simp) n6180_0_0t9
private theorem n6180_0_0j4 : SpanFeatureComponent (atomOwner ⟨6180,by decide⟩) 130 (⟨1438333,2211840,by decide,by decide⟩ : ℚ) (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6180_valid endpointValue6181_valid endpointPass6180_4
private theorem n6180_0_0j10 : SpanFeatureComponent (atomOwner ⟨6180,by decide⟩) 130 (⟨1438333,2211840,by decide,by decide⟩ : ℚ) (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6180_valid endpointValue6181_valid endpointPass6180_10
theorem atomReplay6180 : Numerics.SpanFeatureBounds (atomOwner ⟨6180,by decide⟩) (atomSpan ⟨6180,by decide⟩) (atomLeft ⟨6180,by decide⟩) (atomRight ⟨6180,by decide⟩) := by
  have hs : atomSpan ⟨6180,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6180,by decide⟩ = (⟨1438333,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6180,by decide⟩ = (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6180_0_0j0
  · exact n6180_0_0j1
  · exact n6180_0_0j2
  · exact n6180_0_0j3
  · exact n6180_0_0j4
  · exact n6180_0_0j5
  · exact n6180_0_0j6
  · exact n6180_0_0j7
  · exact n6180_0_0j8
  · exact n6180_0_0j9
  · exact n6180_0_0j10
private theorem n6181_0_0j0 : SpanFeatureComponent (atomOwner ⟨6181,by decide⟩) 130 (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) (⟨136377333,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6181_0_0v (by simp) n6181_0_0t0
private theorem n6181_0_0j1 : SpanFeatureComponent (atomOwner ⟨6181,by decide⟩) 130 (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) (⟨136377333,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6181_0_0v (by simp) n6181_0_0t1
private theorem n6181_0_0j2 : SpanFeatureComponent (atomOwner ⟨6181,by decide⟩) 130 (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) (⟨136377333,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6181_0_0v (by simp) n6181_0_0t2
private theorem n6181_0_0j3 : SpanFeatureComponent (atomOwner ⟨6181,by decide⟩) 130 (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) (⟨136377333,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6181_0_0v (by simp) n6181_0_0t3
private theorem n6181_0_0j5 : SpanFeatureComponent (atomOwner ⟨6181,by decide⟩) 130 (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) (⟨136377333,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6181_0_0v (by simp) n6181_0_0t5
private theorem n6181_0_0j6 : SpanFeatureComponent (atomOwner ⟨6181,by decide⟩) 130 (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) (⟨136377333,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6181_0_0v (fun _ => activeSpan130) n6181_0_0t6
private theorem n6181_0_0j7 : SpanFeatureComponent (atomOwner ⟨6181,by decide⟩) 130 (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) (⟨136377333,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6181_0_0v (by simp) n6181_0_0t7
private theorem n6181_0_0j8 : SpanFeatureComponent (atomOwner ⟨6181,by decide⟩) 130 (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) (⟨136377333,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6181_0_0v (by simp) n6181_0_0t8
private theorem n6181_0_0j9 : SpanFeatureComponent (atomOwner ⟨6181,by decide⟩) 130 (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) (⟨136377333,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6181_0_0v (by simp) n6181_0_0t9
private theorem n6181_0_0j4 : SpanFeatureComponent (atomOwner ⟨6181,by decide⟩) 130 (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) (⟨136377333,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6181_valid endpointValue6182_valid endpointPass6181_4
private theorem n6181_0_0j10 : SpanFeatureComponent (atomOwner ⟨6181,by decide⟩) 130 (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) (⟨136377333,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6181_valid endpointValue6182_valid endpointPass6181_10
theorem atomReplay6181 : Numerics.SpanFeatureBounds (atomOwner ⟨6181,by decide⟩) (atomSpan ⟨6181,by decide⟩) (atomLeft ⟨6181,by decide⟩) (atomRight ⟨6181,by decide⟩) := by
  have hs : atomSpan ⟨6181,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6181,by decide⟩ = (⟨29457281071,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6181,by decide⟩ = (⟨136377333,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6181_0_0j0
  · exact n6181_0_0j1
  · exact n6181_0_0j2
  · exact n6181_0_0j3
  · exact n6181_0_0j4
  · exact n6181_0_0j5
  · exact n6181_0_0j6
  · exact n6181_0_0j7
  · exact n6181_0_0j8
  · exact n6181_0_0j9
  · exact n6181_0_0j10
private theorem n6182_0_0j0 : SpanFeatureComponent (atomOwner ⟨6182,by decide⟩) 130 (⟨136377333,209715200,by decide,by decide⟩ : ℚ) (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6182_0_0v (by simp) n6182_0_0t0
private theorem n6182_0_0j1 : SpanFeatureComponent (atomOwner ⟨6182,by decide⟩) 130 (⟨136377333,209715200,by decide,by decide⟩ : ℚ) (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6182_0_0v (by simp) n6182_0_0t1
private theorem n6182_0_0j2 : SpanFeatureComponent (atomOwner ⟨6182,by decide⟩) 130 (⟨136377333,209715200,by decide,by decide⟩ : ℚ) (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6182_0_0v (by simp) n6182_0_0t2
private theorem n6182_0_0j3 : SpanFeatureComponent (atomOwner ⟨6182,by decide⟩) 130 (⟨136377333,209715200,by decide,by decide⟩ : ℚ) (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6182_0_0v (by simp) n6182_0_0t3
private theorem n6182_0_0j5 : SpanFeatureComponent (atomOwner ⟨6182,by decide⟩) 130 (⟨136377333,209715200,by decide,by decide⟩ : ℚ) (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6182_0_0v (by simp) n6182_0_0t5
private theorem n6182_0_0j6 : SpanFeatureComponent (atomOwner ⟨6182,by decide⟩) 130 (⟨136377333,209715200,by decide,by decide⟩ : ℚ) (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6182_0_0v (fun _ => activeSpan130) n6182_0_0t6
private theorem n6182_0_0j7 : SpanFeatureComponent (atomOwner ⟨6182,by decide⟩) 130 (⟨136377333,209715200,by decide,by decide⟩ : ℚ) (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6182_0_0v (by simp) n6182_0_0t7
private theorem n6182_0_0j8 : SpanFeatureComponent (atomOwner ⟨6182,by decide⟩) 130 (⟨136377333,209715200,by decide,by decide⟩ : ℚ) (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6182_0_0v (by simp) n6182_0_0t8
private theorem n6182_0_0j9 : SpanFeatureComponent (atomOwner ⟨6182,by decide⟩) 130 (⟨136377333,209715200,by decide,by decide⟩ : ℚ) (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6182_0_0v (by simp) n6182_0_0t9
private theorem n6182_0_0j4 : SpanFeatureComponent (atomOwner ⟨6182,by decide⟩) 130 (⟨136377333,209715200,by decide,by decide⟩ : ℚ) (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6182_valid endpointValue6183_valid endpointPass6182_4
private theorem n6182_0_0j10 : SpanFeatureComponent (atomOwner ⟨6182,by decide⟩) 130 (⟨136377333,209715200,by decide,by decide⟩ : ℚ) (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6182_valid endpointValue6183_valid endpointPass6182_10
theorem atomReplay6182 : Numerics.SpanFeatureBounds (atomOwner ⟨6182,by decide⟩) (atomSpan ⟨6182,by decide⟩) (atomLeft ⟨6182,by decide⟩) (atomRight ⟨6182,by decide⟩) := by
  have hs : atomSpan ⟨6182,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6182,by decide⟩ = (⟨136377333,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6182,by decide⟩ = (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6182_0_0j0
  · exact n6182_0_0j1
  · exact n6182_0_0j2
  · exact n6182_0_0j3
  · exact n6182_0_0j4
  · exact n6182_0_0j5
  · exact n6182_0_0j6
  · exact n6182_0_0j7
  · exact n6182_0_0j8
  · exact n6182_0_0j9
  · exact n6182_0_0j10
private theorem n6183_0_0j0 : SpanFeatureComponent (atomOwner ⟨6183,by decide⟩) 130 (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) (⟨460280539,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6183_0_0v (by simp) n6183_0_0t0
private theorem n6183_0_0j1 : SpanFeatureComponent (atomOwner ⟨6183,by decide⟩) 130 (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) (⟨460280539,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6183_0_0v (by simp) n6183_0_0t1
private theorem n6183_0_0j2 : SpanFeatureComponent (atomOwner ⟨6183,by decide⟩) 130 (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) (⟨460280539,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6183_0_0v (by simp) n6183_0_0t2
private theorem n6183_0_0j3 : SpanFeatureComponent (atomOwner ⟨6183,by decide⟩) 130 (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) (⟨460280539,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6183_0_0v (by simp) n6183_0_0t3
private theorem n6183_0_0j5 : SpanFeatureComponent (atomOwner ⟨6183,by decide⟩) 130 (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) (⟨460280539,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6183_0_0v (by simp) n6183_0_0t5
private theorem n6183_0_0j6 : SpanFeatureComponent (atomOwner ⟨6183,by decide⟩) 130 (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) (⟨460280539,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6183_0_0v (fun _ => activeSpan130) n6183_0_0t6
private theorem n6183_0_0j7 : SpanFeatureComponent (atomOwner ⟨6183,by decide⟩) 130 (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) (⟨460280539,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6183_0_0v (by simp) n6183_0_0t7
private theorem n6183_0_0j8 : SpanFeatureComponent (atomOwner ⟨6183,by decide⟩) 130 (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) (⟨460280539,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6183_0_0v (by simp) n6183_0_0t8
private theorem n6183_0_0j9 : SpanFeatureComponent (atomOwner ⟨6183,by decide⟩) 130 (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) (⟨460280539,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6183_0_0v (by simp) n6183_0_0t9
private theorem n6183_0_0j4 : SpanFeatureComponent (atomOwner ⟨6183,by decide⟩) 130 (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) (⟨460280539,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6183_valid endpointValue6184_valid endpointPass6183_4
private theorem n6183_0_0j10 : SpanFeatureComponent (atomOwner ⟨6183,by decide⟩) 130 (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) (⟨460280539,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6183_valid endpointValue6184_valid endpointPass6183_10
theorem atomReplay6183 : Numerics.SpanFeatureBounds (atomOwner ⟨6183,by decide⟩) (atomSpan ⟨6183,by decide⟩) (atomLeft ⟨6183,by decide⟩) (atomRight ⟨6183,by decide⟩) := by
  have hs : atomSpan ⟨6183,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6183,by decide⟩ = (⟨5891545681,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6183,by decide⟩ = (⟨460280539,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6183_0_0j0
  · exact n6183_0_0j1
  · exact n6183_0_0j2
  · exact n6183_0_0j3
  · exact n6183_0_0j4
  · exact n6183_0_0j5
  · exact n6183_0_0j6
  · exact n6183_0_0j7
  · exact n6183_0_0j8
  · exact n6183_0_0j9
  · exact n6183_0_0j10
private theorem n6184_0_0j0 : SpanFeatureComponent (atomOwner ⟨6184,by decide⟩) 130 (⟨460280539,707788800,by decide,by decide⟩ : ℚ) (⟨218208757,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6184_0_0v (by simp) n6184_0_0t0
private theorem n6184_0_0j1 : SpanFeatureComponent (atomOwner ⟨6184,by decide⟩) 130 (⟨460280539,707788800,by decide,by decide⟩ : ℚ) (⟨218208757,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6184_0_0v (by simp) n6184_0_0t1
private theorem n6184_0_0j2 : SpanFeatureComponent (atomOwner ⟨6184,by decide⟩) 130 (⟨460280539,707788800,by decide,by decide⟩ : ℚ) (⟨218208757,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6184_0_0v (by simp) n6184_0_0t2
private theorem n6184_0_0j3 : SpanFeatureComponent (atomOwner ⟨6184,by decide⟩) 130 (⟨460280539,707788800,by decide,by decide⟩ : ℚ) (⟨218208757,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6184_0_0v (by simp) n6184_0_0t3
private theorem n6184_0_0j5 : SpanFeatureComponent (atomOwner ⟨6184,by decide⟩) 130 (⟨460280539,707788800,by decide,by decide⟩ : ℚ) (⟨218208757,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6184_0_0v (by simp) n6184_0_0t5
private theorem n6184_0_0j6 : SpanFeatureComponent (atomOwner ⟨6184,by decide⟩) 130 (⟨460280539,707788800,by decide,by decide⟩ : ℚ) (⟨218208757,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6184_0_0v (fun _ => activeSpan130) n6184_0_0t6
private theorem n6184_0_0j7 : SpanFeatureComponent (atomOwner ⟨6184,by decide⟩) 130 (⟨460280539,707788800,by decide,by decide⟩ : ℚ) (⟨218208757,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6184_0_0v (by simp) n6184_0_0t7
private theorem n6184_0_0j8 : SpanFeatureComponent (atomOwner ⟨6184,by decide⟩) 130 (⟨460280539,707788800,by decide,by decide⟩ : ℚ) (⟨218208757,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6184_0_0v (by simp) n6184_0_0t8
private theorem n6184_0_0j9 : SpanFeatureComponent (atomOwner ⟨6184,by decide⟩) 130 (⟨460280539,707788800,by decide,by decide⟩ : ℚ) (⟨218208757,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6184_0_0v (by simp) n6184_0_0t9
private theorem n6184_0_0j4 : SpanFeatureComponent (atomOwner ⟨6184,by decide⟩) 130 (⟨460280539,707788800,by decide,by decide⟩ : ℚ) (⟨218208757,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6184_valid endpointValue6185_valid endpointPass6184_4
private theorem n6184_0_0j10 : SpanFeatureComponent (atomOwner ⟨6184,by decide⟩) 130 (⟨460280539,707788800,by decide,by decide⟩ : ℚ) (⟨218208757,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6184_valid endpointValue6185_valid endpointPass6184_10
theorem atomReplay6184 : Numerics.SpanFeatureBounds (atomOwner ⟨6184,by decide⟩) (atomSpan ⟨6184,by decide⟩) (atomLeft ⟨6184,by decide⟩) (atomRight ⟨6184,by decide⟩) := by
  have hs : atomSpan ⟨6184,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6184,by decide⟩ = (⟨460280539,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6184,by decide⟩ = (⟨218208757,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6184_0_0j0
  · exact n6184_0_0j1
  · exact n6184_0_0j2
  · exact n6184_0_0j3
  · exact n6184_0_0j4
  · exact n6184_0_0j5
  · exact n6184_0_0j6
  · exact n6184_0_0j7
  · exact n6184_0_0j8
  · exact n6184_0_0j9
  · exact n6184_0_0j10
private theorem n6185_0_0j0 : SpanFeatureComponent (atomOwner ⟨6185,by decide⟩) 130 (⟨218208757,335544320,by decide,by decide⟩ : ℚ) (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6185_0_0v (by simp) n6185_0_0t0
private theorem n6185_0_0j1 : SpanFeatureComponent (atomOwner ⟨6185,by decide⟩) 130 (⟨218208757,335544320,by decide,by decide⟩ : ℚ) (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6185_0_0v (by simp) n6185_0_0t1
private theorem n6185_0_0j2 : SpanFeatureComponent (atomOwner ⟨6185,by decide⟩) 130 (⟨218208757,335544320,by decide,by decide⟩ : ℚ) (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6185_0_0v (by simp) n6185_0_0t2
private theorem n6185_0_0j3 : SpanFeatureComponent (atomOwner ⟨6185,by decide⟩) 130 (⟨218208757,335544320,by decide,by decide⟩ : ℚ) (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6185_0_0v (by simp) n6185_0_0t3
private theorem n6185_0_0j5 : SpanFeatureComponent (atomOwner ⟨6185,by decide⟩) 130 (⟨218208757,335544320,by decide,by decide⟩ : ℚ) (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6185_0_0v (by simp) n6185_0_0t5
private theorem n6185_0_0j6 : SpanFeatureComponent (atomOwner ⟨6185,by decide⟩) 130 (⟨218208757,335544320,by decide,by decide⟩ : ℚ) (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6185_0_0v (fun _ => activeSpan130) n6185_0_0t6
private theorem n6185_0_0j7 : SpanFeatureComponent (atomOwner ⟨6185,by decide⟩) 130 (⟨218208757,335544320,by decide,by decide⟩ : ℚ) (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6185_0_0v (by simp) n6185_0_0t7
private theorem n6185_0_0j8 : SpanFeatureComponent (atomOwner ⟨6185,by decide⟩) 130 (⟨218208757,335544320,by decide,by decide⟩ : ℚ) (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6185_0_0v (by simp) n6185_0_0t8
private theorem n6185_0_0j9 : SpanFeatureComponent (atomOwner ⟨6185,by decide⟩) 130 (⟨218208757,335544320,by decide,by decide⟩ : ℚ) (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6185_0_0v (by simp) n6185_0_0t9
private theorem n6185_0_0j4 : SpanFeatureComponent (atomOwner ⟨6185,by decide⟩) 130 (⟨218208757,335544320,by decide,by decide⟩ : ℚ) (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6185_valid endpointValue6186_valid endpointPass6185_4
private theorem n6185_0_0j10 : SpanFeatureComponent (atomOwner ⟨6185,by decide⟩) 130 (⟨218208757,335544320,by decide,by decide⟩ : ℚ) (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6185_valid endpointValue6186_valid endpointPass6185_10
theorem atomReplay6185 : Numerics.SpanFeatureBounds (atomOwner ⟨6185,by decide⟩) (atomSpan ⟨6185,by decide⟩) (atomLeft ⟨6185,by decide⟩) (atomRight ⟨6185,by decide⟩) := by
  have hs : atomSpan ⟨6185,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6185,by decide⟩ = (⟨218208757,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6185,by decide⟩ = (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6185_0_0j0
  · exact n6185_0_0j1
  · exact n6185_0_0j2
  · exact n6185_0_0j3
  · exact n6185_0_0j4
  · exact n6185_0_0j5
  · exact n6185_0_0j6
  · exact n6185_0_0j7
  · exact n6185_0_0j8
  · exact n6185_0_0j9
  · exact n6185_0_0j10
private theorem n6186_0_0j0 : SpanFeatureComponent (atomOwner ⟨6186,by decide⟩) 130 (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6186_0_0v (by simp) n6186_0_0t0
private theorem n6186_0_0j1 : SpanFeatureComponent (atomOwner ⟨6186,by decide⟩) 130 (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6186_0_0v (by simp) n6186_0_0t1
private theorem n6186_0_0j2 : SpanFeatureComponent (atomOwner ⟨6186,by decide⟩) 130 (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6186_0_0v (by simp) n6186_0_0t2
private theorem n6186_0_0j3 : SpanFeatureComponent (atomOwner ⟨6186,by decide⟩) 130 (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6186_0_0v (by simp) n6186_0_0t3
private theorem n6186_0_0j5 : SpanFeatureComponent (atomOwner ⟨6186,by decide⟩) 130 (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6186_0_0v (by simp) n6186_0_0t5
private theorem n6186_0_0j6 : SpanFeatureComponent (atomOwner ⟨6186,by decide⟩) 130 (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6186_0_0v (fun _ => activeSpan130) n6186_0_0t6
private theorem n6186_0_0j7 : SpanFeatureComponent (atomOwner ⟨6186,by decide⟩) 130 (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6186_0_0v (by simp) n6186_0_0t7
private theorem n6186_0_0j8 : SpanFeatureComponent (atomOwner ⟨6186,by decide⟩) 130 (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6186_0_0v (by simp) n6186_0_0t8
private theorem n6186_0_0j9 : SpanFeatureComponent (atomOwner ⟨6186,by decide⟩) 130 (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6186_0_0v (by simp) n6186_0_0t9
private theorem n6186_0_0j4 : SpanFeatureComponent (atomOwner ⟨6186,by decide⟩) 130 (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6186_valid endpointValue6187_valid endpointPass6186_4
private theorem n6186_0_0j10 : SpanFeatureComponent (atomOwner ⟨6186,by decide⟩) 130 (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6186_valid endpointValue6187_valid endpointPass6186_10
theorem atomReplay6186 : Numerics.SpanFeatureBounds (atomOwner ⟨6186,by decide⟩) (atomSpan ⟨6186,by decide⟩) (atomLeft ⟨6186,by decide⟩) (atomRight ⟨6186,by decide⟩) := by
  have hs : atomSpan ⟨6186,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6186,by decide⟩ = (⟨3682301437,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6186,by decide⟩ = (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6186_0_0j0
  · exact n6186_0_0j1
  · exact n6186_0_0j2
  · exact n6186_0_0j3
  · exact n6186_0_0j4
  · exact n6186_0_0j5
  · exact n6186_0_0j6
  · exact n6186_0_0j7
  · exact n6186_0_0j8
  · exact n6186_0_0j9
  · exact n6186_0_0j10
private theorem n6187_0_0j0 : SpanFeatureComponent (atomOwner ⟨6187,by decide⟩) 130 (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) (⟨426199,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6187_0_0v (by simp) n6187_0_0t0
private theorem n6187_0_0j1 : SpanFeatureComponent (atomOwner ⟨6187,by decide⟩) 130 (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) (⟨426199,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6187_0_0v (by simp) n6187_0_0t1
private theorem n6187_0_0j2 : SpanFeatureComponent (atomOwner ⟨6187,by decide⟩) 130 (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) (⟨426199,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6187_0_0v (by simp) n6187_0_0t2
private theorem n6187_0_0j3 : SpanFeatureComponent (atomOwner ⟨6187,by decide⟩) 130 (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) (⟨426199,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6187_0_0v (by simp) n6187_0_0t3
private theorem n6187_0_0j5 : SpanFeatureComponent (atomOwner ⟨6187,by decide⟩) 130 (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) (⟨426199,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6187_0_0v (by simp) n6187_0_0t5
private theorem n6187_0_0j6 : SpanFeatureComponent (atomOwner ⟨6187,by decide⟩) 130 (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) (⟨426199,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6187_0_0v (fun _ => activeSpan130) n6187_0_0t6
private theorem n6187_0_0j7 : SpanFeatureComponent (atomOwner ⟨6187,by decide⟩) 130 (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) (⟨426199,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6187_0_0v (by simp) n6187_0_0t7
private theorem n6187_0_0j8 : SpanFeatureComponent (atomOwner ⟨6187,by decide⟩) 130 (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) (⟨426199,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6187_0_0v (by simp) n6187_0_0t8
private theorem n6187_0_0j9 : SpanFeatureComponent (atomOwner ⟨6187,by decide⟩) 130 (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) (⟨426199,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6187_0_0v (by simp) n6187_0_0t9
private theorem n6187_0_0j4 : SpanFeatureComponent (atomOwner ⟨6187,by decide⟩) 130 (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) (⟨426199,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6187_valid endpointValue6188_valid endpointPass6187_4
private theorem n6187_0_0j10 : SpanFeatureComponent (atomOwner ⟨6187,by decide⟩) 130 (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) (⟨426199,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6187_valid endpointValue6188_valid endpointPass6187_10
theorem atomReplay6187 : Numerics.SpanFeatureBounds (atomOwner ⟨6187,by decide⟩) (atomSpan ⟨6187,by decide⟩) (atomLeft ⟨6187,by decide⟩) (atomRight ⟨6187,by decide⟩) := by
  have hs : atomSpan ⟨6187,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6187,by decide⟩ = (⟨29458642393,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6187,by decide⟩ = (⟨426199,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6187_0_0j0
  · exact n6187_0_0j1
  · exact n6187_0_0j2
  · exact n6187_0_0j3
  · exact n6187_0_0j4
  · exact n6187_0_0j5
  · exact n6187_0_0j6
  · exact n6187_0_0j7
  · exact n6187_0_0j8
  · exact n6187_0_0j9
  · exact n6187_0_0j10
private theorem n6188_0_0j0 : SpanFeatureComponent (atomOwner ⟨6188,by decide⟩) 130 (⟨426199,655360,by decide,by decide⟩ : ℚ) (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6188_0_0v (by simp) n6188_0_0t0
private theorem n6188_0_0j1 : SpanFeatureComponent (atomOwner ⟨6188,by decide⟩) 130 (⟨426199,655360,by decide,by decide⟩ : ℚ) (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6188_0_0v (by simp) n6188_0_0t1
private theorem n6188_0_0j2 : SpanFeatureComponent (atomOwner ⟨6188,by decide⟩) 130 (⟨426199,655360,by decide,by decide⟩ : ℚ) (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6188_0_0v (by simp) n6188_0_0t2
private theorem n6188_0_0j3 : SpanFeatureComponent (atomOwner ⟨6188,by decide⟩) 130 (⟨426199,655360,by decide,by decide⟩ : ℚ) (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6188_0_0v (by simp) n6188_0_0t3
private theorem n6188_0_0j5 : SpanFeatureComponent (atomOwner ⟨6188,by decide⟩) 130 (⟨426199,655360,by decide,by decide⟩ : ℚ) (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6188_0_0v (by simp) n6188_0_0t5
private theorem n6188_0_0j6 : SpanFeatureComponent (atomOwner ⟨6188,by decide⟩) 130 (⟨426199,655360,by decide,by decide⟩ : ℚ) (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6188_0_0v (fun _ => activeSpan130) n6188_0_0t6
private theorem n6188_0_0j7 : SpanFeatureComponent (atomOwner ⟨6188,by decide⟩) 130 (⟨426199,655360,by decide,by decide⟩ : ℚ) (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6188_0_0v (by simp) n6188_0_0t7
private theorem n6188_0_0j8 : SpanFeatureComponent (atomOwner ⟨6188,by decide⟩) 130 (⟨426199,655360,by decide,by decide⟩ : ℚ) (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6188_0_0v (by simp) n6188_0_0t8
private theorem n6188_0_0j9 : SpanFeatureComponent (atomOwner ⟨6188,by decide⟩) 130 (⟨426199,655360,by decide,by decide⟩ : ℚ) (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6188_0_0v (by simp) n6188_0_0t9
private theorem n6188_0_0j4 : SpanFeatureComponent (atomOwner ⟨6188,by decide⟩) 130 (⟨426199,655360,by decide,by decide⟩ : ℚ) (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6188_valid endpointValue6189_valid endpointPass6188_4
private theorem n6188_0_0j10 : SpanFeatureComponent (atomOwner ⟨6188,by decide⟩) 130 (⟨426199,655360,by decide,by decide⟩ : ℚ) (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6188_valid endpointValue6189_valid endpointPass6188_10
theorem atomReplay6188 : Numerics.SpanFeatureBounds (atomOwner ⟨6188,by decide⟩) (atomSpan ⟨6188,by decide⟩) (atomLeft ⟨6188,by decide⟩) (atomRight ⟨6188,by decide⟩) := by
  have hs : atomSpan ⟨6188,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6188,by decide⟩ = (⟨426199,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6188,by decide⟩ = (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6188_0_0j0
  · exact n6188_0_0j1
  · exact n6188_0_0j2
  · exact n6188_0_0j3
  · exact n6188_0_0j4
  · exact n6188_0_0j5
  · exact n6188_0_0j6
  · exact n6188_0_0j7
  · exact n6188_0_0j8
  · exact n6188_0_0j9
  · exact n6188_0_0j10
private theorem n6189_0_0j0 : SpanFeatureComponent (atomOwner ⟨6189,by decide⟩) 130 (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) (⟨147296723,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6189_0_0v (by simp) n6189_0_0t0
private theorem n6189_0_0j1 : SpanFeatureComponent (atomOwner ⟨6189,by decide⟩) 130 (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) (⟨147296723,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6189_0_0v (by simp) n6189_0_0t1
private theorem n6189_0_0j2 : SpanFeatureComponent (atomOwner ⟨6189,by decide⟩) 130 (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) (⟨147296723,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6189_0_0v (by simp) n6189_0_0t2
private theorem n6189_0_0j3 : SpanFeatureComponent (atomOwner ⟨6189,by decide⟩) 130 (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) (⟨147296723,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6189_0_0v (by simp) n6189_0_0t3
private theorem n6189_0_0j5 : SpanFeatureComponent (atomOwner ⟨6189,by decide⟩) 130 (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) (⟨147296723,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6189_0_0v (by simp) n6189_0_0t5
private theorem n6189_0_0j6 : SpanFeatureComponent (atomOwner ⟨6189,by decide⟩) 130 (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) (⟨147296723,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6189_0_0v (fun _ => activeSpan130) n6189_0_0t6
private theorem n6189_0_0j7 : SpanFeatureComponent (atomOwner ⟨6189,by decide⟩) 130 (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) (⟨147296723,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6189_0_0v (by simp) n6189_0_0t7
private theorem n6189_0_0j8 : SpanFeatureComponent (atomOwner ⟨6189,by decide⟩) 130 (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) (⟨147296723,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6189_0_0v (by simp) n6189_0_0t8
private theorem n6189_0_0j9 : SpanFeatureComponent (atomOwner ⟨6189,by decide⟩) 130 (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) (⟨147296723,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6189_0_0v (by simp) n6189_0_0t9
private theorem n6189_0_0j4 : SpanFeatureComponent (atomOwner ⟨6189,by decide⟩) 130 (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) (⟨147296723,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6189_valid endpointValue6190_valid endpointPass6189_4
private theorem n6189_0_0j10 : SpanFeatureComponent (atomOwner ⟨6189,by decide⟩) 130 (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) (⟨147296723,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6189_valid endpointValue6190_valid endpointPass6189_10
theorem atomReplay6189 : Numerics.SpanFeatureBounds (atomOwner ⟨6189,by decide⟩) (atomSpan ⟨6189,by decide⟩) (atomLeft ⟨6189,by decide⟩) (atomRight ⟨6189,by decide⟩) := by
  have hs : atomSpan ⟨6189,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6189,by decide⟩ = (⟨29459108951,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6189,by decide⟩ = (⟨147296723,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6189_0_0j0
  · exact n6189_0_0j1
  · exact n6189_0_0j2
  · exact n6189_0_0j3
  · exact n6189_0_0j4
  · exact n6189_0_0j5
  · exact n6189_0_0j6
  · exact n6189_0_0j7
  · exact n6189_0_0j8
  · exact n6189_0_0j9
  · exact n6189_0_0j10
private theorem n6190_0_0j0 : SpanFeatureComponent (atomOwner ⟨6190,by decide⟩) 130 (⟨147296723,226492416,by decide,by decide⟩ : ℚ) (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6190_0_0v (by simp) n6190_0_0t0
private theorem n6190_0_0j1 : SpanFeatureComponent (atomOwner ⟨6190,by decide⟩) 130 (⟨147296723,226492416,by decide,by decide⟩ : ℚ) (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6190_0_0v (by simp) n6190_0_0t1
private theorem n6190_0_0j2 : SpanFeatureComponent (atomOwner ⟨6190,by decide⟩) 130 (⟨147296723,226492416,by decide,by decide⟩ : ℚ) (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6190_0_0v (by simp) n6190_0_0t2
private theorem n6190_0_0j3 : SpanFeatureComponent (atomOwner ⟨6190,by decide⟩) 130 (⟨147296723,226492416,by decide,by decide⟩ : ℚ) (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6190_0_0v (by simp) n6190_0_0t3
private theorem n6190_0_0j5 : SpanFeatureComponent (atomOwner ⟨6190,by decide⟩) 130 (⟨147296723,226492416,by decide,by decide⟩ : ℚ) (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6190_0_0v (by simp) n6190_0_0t5
private theorem n6190_0_0j6 : SpanFeatureComponent (atomOwner ⟨6190,by decide⟩) 130 (⟨147296723,226492416,by decide,by decide⟩ : ℚ) (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6190_0_0v (fun _ => activeSpan130) n6190_0_0t6
private theorem n6190_0_0j7 : SpanFeatureComponent (atomOwner ⟨6190,by decide⟩) 130 (⟨147296723,226492416,by decide,by decide⟩ : ℚ) (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6190_0_0v (by simp) n6190_0_0t7
private theorem n6190_0_0j8 : SpanFeatureComponent (atomOwner ⟨6190,by decide⟩) 130 (⟨147296723,226492416,by decide,by decide⟩ : ℚ) (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6190_0_0v (by simp) n6190_0_0t8
private theorem n6190_0_0j9 : SpanFeatureComponent (atomOwner ⟨6190,by decide⟩) 130 (⟨147296723,226492416,by decide,by decide⟩ : ℚ) (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6190_0_0v (by simp) n6190_0_0t9
private theorem n6190_0_0j4 : SpanFeatureComponent (atomOwner ⟨6190,by decide⟩) 130 (⟨147296723,226492416,by decide,by decide⟩ : ℚ) (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6190_valid endpointValue6191_valid endpointPass6190_4
private theorem n6190_0_0j10 : SpanFeatureComponent (atomOwner ⟨6190,by decide⟩) 130 (⟨147296723,226492416,by decide,by decide⟩ : ℚ) (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6190_valid endpointValue6191_valid endpointPass6190_10
theorem atomReplay6190 : Numerics.SpanFeatureBounds (atomOwner ⟨6190,by decide⟩) (atomSpan ⟨6190,by decide⟩) (atomLeft ⟨6190,by decide⟩) (atomRight ⟨6190,by decide⟩) := by
  have hs : atomSpan ⟨6190,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6190,by decide⟩ = (⟨147296723,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6190,by decide⟩ = (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6190_0_0j0
  · exact n6190_0_0j1
  · exact n6190_0_0j2
  · exact n6190_0_0j3
  · exact n6190_0_0j4
  · exact n6190_0_0j5
  · exact n6190_0_0j6
  · exact n6190_0_0j7
  · exact n6190_0_0j8
  · exact n6190_0_0j9
  · exact n6190_0_0j10
private theorem n6191_0_0j0 : SpanFeatureComponent (atomOwner ⟨6191,by decide⟩) 130 (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) (⟨460309697,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6191_0_0v (by simp) n6191_0_0t0
private theorem n6191_0_0j1 : SpanFeatureComponent (atomOwner ⟨6191,by decide⟩) 130 (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) (⟨460309697,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6191_0_0v (by simp) n6191_0_0t1
private theorem n6191_0_0j2 : SpanFeatureComponent (atomOwner ⟨6191,by decide⟩) 130 (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) (⟨460309697,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6191_0_0v (by simp) n6191_0_0t2
private theorem n6191_0_0j3 : SpanFeatureComponent (atomOwner ⟨6191,by decide⟩) 130 (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) (⟨460309697,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6191_0_0v (by simp) n6191_0_0t3
private theorem n6191_0_0j5 : SpanFeatureComponent (atomOwner ⟨6191,by decide⟩) 130 (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) (⟨460309697,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6191_0_0v (by simp) n6191_0_0t5
private theorem n6191_0_0j6 : SpanFeatureComponent (atomOwner ⟨6191,by decide⟩) 130 (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) (⟨460309697,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6191_0_0v (fun _ => activeSpan130) n6191_0_0t6
private theorem n6191_0_0j7 : SpanFeatureComponent (atomOwner ⟨6191,by decide⟩) 130 (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) (⟨460309697,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6191_0_0v (by simp) n6191_0_0t7
private theorem n6191_0_0j8 : SpanFeatureComponent (atomOwner ⟨6191,by decide⟩) 130 (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) (⟨460309697,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6191_0_0v (by simp) n6191_0_0t8
private theorem n6191_0_0j9 : SpanFeatureComponent (atomOwner ⟨6191,by decide⟩) 130 (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) (⟨460309697,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6191_0_0v (by simp) n6191_0_0t9
private theorem n6191_0_0j4 : SpanFeatureComponent (atomOwner ⟨6191,by decide⟩) 130 (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) (⟨460309697,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6191_valid endpointValue6192_valid endpointPass6191_4
private theorem n6191_0_0j10 : SpanFeatureComponent (atomOwner ⟨6191,by decide⟩) 130 (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) (⟨460309697,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6191_valid endpointValue6192_valid endpointPass6191_10
theorem atomReplay6191 : Numerics.SpanFeatureBounds (atomOwner ⟨6191,by decide⟩) (atomSpan ⟨6191,by decide⟩) (atomLeft ⟨6191,by decide⟩) (atomRight ⟨6191,by decide⟩) := by
  have hs : atomSpan ⟨6191,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6191,by decide⟩ = (⟨1091095623,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6191,by decide⟩ = (⟨460309697,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6191_0_0j0
  · exact n6191_0_0j1
  · exact n6191_0_0j2
  · exact n6191_0_0j3
  · exact n6191_0_0j4
  · exact n6191_0_0j5
  · exact n6191_0_0j6
  · exact n6191_0_0j7
  · exact n6191_0_0j8
  · exact n6191_0_0j9
  · exact n6191_0_0j10
private theorem n6192_0_0j0 : SpanFeatureComponent (atomOwner ⟨6192,by decide⟩) 130 (⟨460309697,707788800,by decide,by decide⟩ : ℚ) (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6192_0_0v (by simp) n6192_0_0t0
private theorem n6192_0_0j1 : SpanFeatureComponent (atomOwner ⟨6192,by decide⟩) 130 (⟨460309697,707788800,by decide,by decide⟩ : ℚ) (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6192_0_0v (by simp) n6192_0_0t1
private theorem n6192_0_0j2 : SpanFeatureComponent (atomOwner ⟨6192,by decide⟩) 130 (⟨460309697,707788800,by decide,by decide⟩ : ℚ) (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6192_0_0v (by simp) n6192_0_0t2
private theorem n6192_0_0j3 : SpanFeatureComponent (atomOwner ⟨6192,by decide⟩) 130 (⟨460309697,707788800,by decide,by decide⟩ : ℚ) (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6192_0_0v (by simp) n6192_0_0t3
private theorem n6192_0_0j5 : SpanFeatureComponent (atomOwner ⟨6192,by decide⟩) 130 (⟨460309697,707788800,by decide,by decide⟩ : ℚ) (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6192_0_0v (by simp) n6192_0_0t5
private theorem n6192_0_0j6 : SpanFeatureComponent (atomOwner ⟨6192,by decide⟩) 130 (⟨460309697,707788800,by decide,by decide⟩ : ℚ) (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6192_0_0v (fun _ => activeSpan130) n6192_0_0t6
private theorem n6192_0_0j7 : SpanFeatureComponent (atomOwner ⟨6192,by decide⟩) 130 (⟨460309697,707788800,by decide,by decide⟩ : ℚ) (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6192_0_0v (by simp) n6192_0_0t7
private theorem n6192_0_0j8 : SpanFeatureComponent (atomOwner ⟨6192,by decide⟩) 130 (⟨460309697,707788800,by decide,by decide⟩ : ℚ) (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6192_0_0v (by simp) n6192_0_0t8
private theorem n6192_0_0j9 : SpanFeatureComponent (atomOwner ⟨6192,by decide⟩) 130 (⟨460309697,707788800,by decide,by decide⟩ : ℚ) (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6192_0_0v (by simp) n6192_0_0t9
private theorem n6192_0_0j4 : SpanFeatureComponent (atomOwner ⟨6192,by decide⟩) 130 (⟨460309697,707788800,by decide,by decide⟩ : ℚ) (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6192_valid endpointValue6193_valid endpointPass6192_4
private theorem n6192_0_0j10 : SpanFeatureComponent (atomOwner ⟨6192,by decide⟩) 130 (⟨460309697,707788800,by decide,by decide⟩ : ℚ) (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6192_valid endpointValue6193_valid endpointPass6192_10
theorem atomReplay6192 : Numerics.SpanFeatureBounds (atomOwner ⟨6192,by decide⟩) (atomSpan ⟨6192,by decide⟩) (atomLeft ⟨6192,by decide⟩) (atomRight ⟨6192,by decide⟩) := by
  have hs : atomSpan ⟨6192,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6192,by decide⟩ = (⟨460309697,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6192,by decide⟩ = (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6192_0_0j0
  · exact n6192_0_0j1
  · exact n6192_0_0j2
  · exact n6192_0_0j3
  · exact n6192_0_0j4
  · exact n6192_0_0j5
  · exact n6192_0_0j6
  · exact n6192_0_0j7
  · exact n6192_0_0j8
  · exact n6192_0_0j9
  · exact n6192_0_0j10
private theorem n6193_0_0j0 : SpanFeatureComponent (atomOwner ⟨6193,by decide⟩) 130 (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) (⟨136390291,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6193_0_0v (by simp) n6193_0_0t0
private theorem n6193_0_0j1 : SpanFeatureComponent (atomOwner ⟨6193,by decide⟩) 130 (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) (⟨136390291,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6193_0_0v (by simp) n6193_0_0t1
private theorem n6193_0_0j2 : SpanFeatureComponent (atomOwner ⟨6193,by decide⟩) 130 (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) (⟨136390291,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6193_0_0v (by simp) n6193_0_0t2
private theorem n6193_0_0j3 : SpanFeatureComponent (atomOwner ⟨6193,by decide⟩) 130 (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) (⟨136390291,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6193_0_0v (by simp) n6193_0_0t3
private theorem n6193_0_0j5 : SpanFeatureComponent (atomOwner ⟨6193,by decide⟩) 130 (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) (⟨136390291,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6193_0_0v (by simp) n6193_0_0t5
private theorem n6193_0_0j6 : SpanFeatureComponent (atomOwner ⟨6193,by decide⟩) 130 (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) (⟨136390291,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6193_0_0v (fun _ => activeSpan130) n6193_0_0t6
private theorem n6193_0_0j7 : SpanFeatureComponent (atomOwner ⟨6193,by decide⟩) 130 (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) (⟨136390291,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6193_0_0v (by simp) n6193_0_0t7
private theorem n6193_0_0j8 : SpanFeatureComponent (atomOwner ⟨6193,by decide⟩) 130 (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) (⟨136390291,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6193_0_0v (by simp) n6193_0_0t8
private theorem n6193_0_0j9 : SpanFeatureComponent (atomOwner ⟨6193,by decide⟩) 130 (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) (⟨136390291,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6193_0_0v (by simp) n6193_0_0t9
private theorem n6193_0_0j4 : SpanFeatureComponent (atomOwner ⟨6193,by decide⟩) 130 (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) (⟨136390291,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6193_valid endpointValue6194_valid endpointPass6193_4
private theorem n6193_0_0j10 : SpanFeatureComponent (atomOwner ⟨6193,by decide⟩) 130 (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) (⟨136390291,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6193_valid endpointValue6194_valid endpointPass6193_10
theorem atomReplay6193 : Numerics.SpanFeatureBounds (atomOwner ⟨6193,by decide⟩) (atomSpan ⟨6193,by decide⟩) (atomLeft ⟨6193,by decide⟩) (atomRight ⟨6193,by decide⟩) := by
  have hs : atomSpan ⟨6193,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6193,by decide⟩ = (⟨5892012191,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6193,by decide⟩ = (⟨136390291,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6193_0_0j0
  · exact n6193_0_0j1
  · exact n6193_0_0j2
  · exact n6193_0_0j3
  · exact n6193_0_0j4
  · exact n6193_0_0j5
  · exact n6193_0_0j6
  · exact n6193_0_0j7
  · exact n6193_0_0j8
  · exact n6193_0_0j9
  · exact n6193_0_0j10
private theorem n6194_0_0j0 : SpanFeatureComponent (atomOwner ⟨6194,by decide⟩) 130 (⟨136390291,209715200,by decide,by decide⟩ : ℚ) (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6194_0_0v (by simp) n6194_0_0t0
private theorem n6194_0_0j1 : SpanFeatureComponent (atomOwner ⟨6194,by decide⟩) 130 (⟨136390291,209715200,by decide,by decide⟩ : ℚ) (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6194_0_0v (by simp) n6194_0_0t1
private theorem n6194_0_0j2 : SpanFeatureComponent (atomOwner ⟨6194,by decide⟩) 130 (⟨136390291,209715200,by decide,by decide⟩ : ℚ) (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6194_0_0v (by simp) n6194_0_0t2
private theorem n6194_0_0j3 : SpanFeatureComponent (atomOwner ⟨6194,by decide⟩) 130 (⟨136390291,209715200,by decide,by decide⟩ : ℚ) (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6194_0_0v (by simp) n6194_0_0t3
private theorem n6194_0_0j5 : SpanFeatureComponent (atomOwner ⟨6194,by decide⟩) 130 (⟨136390291,209715200,by decide,by decide⟩ : ℚ) (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6194_0_0v (by simp) n6194_0_0t5
private theorem n6194_0_0j6 : SpanFeatureComponent (atomOwner ⟨6194,by decide⟩) 130 (⟨136390291,209715200,by decide,by decide⟩ : ℚ) (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6194_0_0v (fun _ => activeSpan130) n6194_0_0t6
private theorem n6194_0_0j7 : SpanFeatureComponent (atomOwner ⟨6194,by decide⟩) 130 (⟨136390291,209715200,by decide,by decide⟩ : ℚ) (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6194_0_0v (by simp) n6194_0_0t7
private theorem n6194_0_0j8 : SpanFeatureComponent (atomOwner ⟨6194,by decide⟩) 130 (⟨136390291,209715200,by decide,by decide⟩ : ℚ) (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6194_0_0v (by simp) n6194_0_0t8
private theorem n6194_0_0j9 : SpanFeatureComponent (atomOwner ⟨6194,by decide⟩) 130 (⟨136390291,209715200,by decide,by decide⟩ : ℚ) (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6194_0_0v (by simp) n6194_0_0t9
private theorem n6194_0_0j4 : SpanFeatureComponent (atomOwner ⟨6194,by decide⟩) 130 (⟨136390291,209715200,by decide,by decide⟩ : ℚ) (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6194_valid endpointValue6195_valid endpointPass6194_4
private theorem n6194_0_0j10 : SpanFeatureComponent (atomOwner ⟨6194,by decide⟩) 130 (⟨136390291,209715200,by decide,by decide⟩ : ℚ) (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6194_valid endpointValue6195_valid endpointPass6194_10
theorem atomReplay6194 : Numerics.SpanFeatureBounds (atomOwner ⟨6194,by decide⟩) (atomSpan ⟨6194,by decide⟩) (atomLeft ⟨6194,by decide⟩) (atomRight ⟨6194,by decide⟩) := by
  have hs : atomSpan ⟨6194,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6194,by decide⟩ = (⟨136390291,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6194,by decide⟩ = (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6194_0_0j0
  · exact n6194_0_0j1
  · exact n6194_0_0j2
  · exact n6194_0_0j3
  · exact n6194_0_0j4
  · exact n6194_0_0j5
  · exact n6194_0_0j6
  · exact n6194_0_0j7
  · exact n6194_0_0j8
  · exact n6194_0_0j9
  · exact n6194_0_0j10
private theorem n6195_0_0j0 : SpanFeatureComponent (atomOwner ⟨6195,by decide⟩) 130 (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) (⟨439,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6195_0_0v (by simp) n6195_0_0t0
private theorem n6195_0_0j1 : SpanFeatureComponent (atomOwner ⟨6195,by decide⟩) 130 (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) (⟨439,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6195_0_0v (by simp) n6195_0_0t1
private theorem n6195_0_0j2 : SpanFeatureComponent (atomOwner ⟨6195,by decide⟩) 130 (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) (⟨439,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6195_0_0v (by simp) n6195_0_0t2
private theorem n6195_0_0j3 : SpanFeatureComponent (atomOwner ⟨6195,by decide⟩) 130 (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) (⟨439,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6195_0_0v (by simp) n6195_0_0t3
private theorem n6195_0_0j5 : SpanFeatureComponent (atomOwner ⟨6195,by decide⟩) 130 (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) (⟨439,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6195_0_0v (by simp) n6195_0_0t5
private theorem n6195_0_0j6 : SpanFeatureComponent (atomOwner ⟨6195,by decide⟩) 130 (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) (⟨439,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6195_0_0v (fun _ => activeSpan130) n6195_0_0t6
private theorem n6195_0_0j7 : SpanFeatureComponent (atomOwner ⟨6195,by decide⟩) 130 (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) (⟨439,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6195_0_0v (by simp) n6195_0_0t7
private theorem n6195_0_0j8 : SpanFeatureComponent (atomOwner ⟨6195,by decide⟩) 130 (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) (⟨439,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6195_0_0v (by simp) n6195_0_0t8
private theorem n6195_0_0j9 : SpanFeatureComponent (atomOwner ⟨6195,by decide⟩) 130 (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) (⟨439,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6195_0_0v (by simp) n6195_0_0t9
private theorem n6195_0_0j4 : SpanFeatureComponent (atomOwner ⟨6195,by decide⟩) 130 (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) (⟨439,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6195_valid endpointValue6196_valid endpointPass6195_4
private theorem n6195_0_0j10 : SpanFeatureComponent (atomOwner ⟨6195,by decide⟩) 130 (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) (⟨439,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6195_valid endpointValue6196_valid endpointPass6195_10
theorem atomReplay6195 : Numerics.SpanFeatureBounds (atomOwner ⟨6195,by decide⟩) (atomSpan ⟨6195,by decide⟩) (atomLeft ⟨6195,by decide⟩) (atomRight ⟨6195,by decide⟩) := by
  have hs : atomSpan ⟨6195,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6195,by decide⟩ = (⟨5892109261,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6195,by decide⟩ = (⟨439,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6195_0_0j0
  · exact n6195_0_0j1
  · exact n6195_0_0j2
  · exact n6195_0_0j3
  · exact n6195_0_0j4
  · exact n6195_0_0j5
  · exact n6195_0_0j6
  · exact n6195_0_0j7
  · exact n6195_0_0j8
  · exact n6195_0_0j9
  · exact n6195_0_0j10
private theorem n6196_0_0j0 : SpanFeatureComponent (atomOwner ⟨6196,by decide⟩) 130 (⟨439,675,by decide,by decide⟩ : ℚ) (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6196_0_0v (by simp) n6196_0_0t0
private theorem n6196_0_0j1 : SpanFeatureComponent (atomOwner ⟨6196,by decide⟩) 130 (⟨439,675,by decide,by decide⟩ : ℚ) (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6196_0_0v (by simp) n6196_0_0t1
private theorem n6196_0_0j2 : SpanFeatureComponent (atomOwner ⟨6196,by decide⟩) 130 (⟨439,675,by decide,by decide⟩ : ℚ) (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6196_0_0v (by simp) n6196_0_0t2
private theorem n6196_0_0j3 : SpanFeatureComponent (atomOwner ⟨6196,by decide⟩) 130 (⟨439,675,by decide,by decide⟩ : ℚ) (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6196_0_0v (by simp) n6196_0_0t3
private theorem n6196_0_0j5 : SpanFeatureComponent (atomOwner ⟨6196,by decide⟩) 130 (⟨439,675,by decide,by decide⟩ : ℚ) (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6196_0_0v (by simp) n6196_0_0t5
private theorem n6196_0_0j6 : SpanFeatureComponent (atomOwner ⟨6196,by decide⟩) 130 (⟨439,675,by decide,by decide⟩ : ℚ) (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6196_0_0v (fun _ => activeSpan130) n6196_0_0t6
private theorem n6196_0_0j7 : SpanFeatureComponent (atomOwner ⟨6196,by decide⟩) 130 (⟨439,675,by decide,by decide⟩ : ℚ) (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6196_0_0v (by simp) n6196_0_0t7
private theorem n6196_0_0j8 : SpanFeatureComponent (atomOwner ⟨6196,by decide⟩) 130 (⟨439,675,by decide,by decide⟩ : ℚ) (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6196_0_0v (by simp) n6196_0_0t8
private theorem n6196_0_0j9 : SpanFeatureComponent (atomOwner ⟨6196,by decide⟩) 130 (⟨439,675,by decide,by decide⟩ : ℚ) (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6196_0_0v (by simp) n6196_0_0t9
private theorem n6196_0_0j4 : SpanFeatureComponent (atomOwner ⟨6196,by decide⟩) 130 (⟨439,675,by decide,by decide⟩ : ℚ) (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6196_valid endpointValue6197_valid endpointPass6196_4
private theorem n6196_0_0j10 : SpanFeatureComponent (atomOwner ⟨6196,by decide⟩) 130 (⟨439,675,by decide,by decide⟩ : ℚ) (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6196_valid endpointValue6197_valid endpointPass6196_10
theorem atomReplay6196 : Numerics.SpanFeatureBounds (atomOwner ⟨6196,by decide⟩) (atomSpan ⟨6196,by decide⟩) (atomLeft ⟨6196,by decide⟩) (atomRight ⟨6196,by decide⟩) := by
  have hs : atomSpan ⟨6196,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6196,by decide⟩ = (⟨439,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6196,by decide⟩ = (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6196_0_0j0
  · exact n6196_0_0j1
  · exact n6196_0_0j2
  · exact n6196_0_0j3
  · exact n6196_0_0j4
  · exact n6196_0_0j5
  · exact n6196_0_0j6
  · exact n6196_0_0j7
  · exact n6196_0_0j8
  · exact n6196_0_0j9
  · exact n6196_0_0j10
private theorem n6197_0_0j0 : SpanFeatureComponent (atomOwner ⟨6197,by decide⟩) 130 (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6197_0_0v (by simp) n6197_0_0t0
private theorem n6197_0_0j1 : SpanFeatureComponent (atomOwner ⟨6197,by decide⟩) 130 (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6197_0_0v (by simp) n6197_0_0t1
private theorem n6197_0_0j2 : SpanFeatureComponent (atomOwner ⟨6197,by decide⟩) 130 (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6197_0_0v (by simp) n6197_0_0t2
private theorem n6197_0_0j3 : SpanFeatureComponent (atomOwner ⟨6197,by decide⟩) 130 (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6197_0_0v (by simp) n6197_0_0t3
private theorem n6197_0_0j5 : SpanFeatureComponent (atomOwner ⟨6197,by decide⟩) 130 (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6197_0_0v (by simp) n6197_0_0t5
private theorem n6197_0_0j6 : SpanFeatureComponent (atomOwner ⟨6197,by decide⟩) 130 (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6197_0_0v (fun _ => activeSpan130) n6197_0_0t6
private theorem n6197_0_0j7 : SpanFeatureComponent (atomOwner ⟨6197,by decide⟩) 130 (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6197_0_0v (by simp) n6197_0_0t7
private theorem n6197_0_0j8 : SpanFeatureComponent (atomOwner ⟨6197,by decide⟩) 130 (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6197_0_0v (by simp) n6197_0_0t8
private theorem n6197_0_0j9 : SpanFeatureComponent (atomOwner ⟨6197,by decide⟩) 130 (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6197_0_0v (by simp) n6197_0_0t9
private theorem n6197_0_0j4 : SpanFeatureComponent (atomOwner ⟨6197,by decide⟩) 130 (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6197_valid endpointValue6198_valid endpointPass6197_4
private theorem n6197_0_0j10 : SpanFeatureComponent (atomOwner ⟨6197,by decide⟩) 130 (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6197_valid endpointValue6198_valid endpointPass6197_10
theorem atomReplay6197 : Numerics.SpanFeatureBounds (atomOwner ⟨6197,by decide⟩) (atomSpan ⟨6197,by decide⟩) (atomLeft ⟨6197,by decide⟩) (atomRight ⟨6197,by decide⟩) := by
  have hs : atomSpan ⟨6197,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6197,by decide⟩ = (⟨1091149549,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6197,by decide⟩ = (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6197_0_0j0
  · exact n6197_0_0j1
  · exact n6197_0_0j2
  · exact n6197_0_0j3
  · exact n6197_0_0j4
  · exact n6197_0_0j5
  · exact n6197_0_0j6
  · exact n6197_0_0j7
  · exact n6197_0_0j8
  · exact n6197_0_0j9
  · exact n6197_0_0j10
private theorem n6198_0_0j0 : SpanFeatureComponent (atomOwner ⟨6198,by decide⟩) 130 (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6198_0_0v (by simp) n6198_0_0t0
private theorem n6198_0_0j1 : SpanFeatureComponent (atomOwner ⟨6198,by decide⟩) 130 (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6198_0_0v (by simp) n6198_0_0t1
private theorem n6198_0_0j2 : SpanFeatureComponent (atomOwner ⟨6198,by decide⟩) 130 (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6198_0_0v (by simp) n6198_0_0t2
private theorem n6198_0_0j3 : SpanFeatureComponent (atomOwner ⟨6198,by decide⟩) 130 (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6198_0_0v (by simp) n6198_0_0t3
private theorem n6198_0_0j5 : SpanFeatureComponent (atomOwner ⟨6198,by decide⟩) 130 (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6198_0_0v (by simp) n6198_0_0t5
private theorem n6198_0_0j6 : SpanFeatureComponent (atomOwner ⟨6198,by decide⟩) 130 (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6198_0_0v (fun _ => activeSpan130) n6198_0_0t6
private theorem n6198_0_0j7 : SpanFeatureComponent (atomOwner ⟨6198,by decide⟩) 130 (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6198_0_0v (by simp) n6198_0_0t7
private theorem n6198_0_0j8 : SpanFeatureComponent (atomOwner ⟨6198,by decide⟩) 130 (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6198_0_0v (by simp) n6198_0_0t8
private theorem n6198_0_0j9 : SpanFeatureComponent (atomOwner ⟨6198,by decide⟩) 130 (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6198_0_0v (by simp) n6198_0_0t9
private theorem n6198_0_0j4 : SpanFeatureComponent (atomOwner ⟨6198,by decide⟩) 130 (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6198_valid endpointValue6199_valid endpointPass6198_4
private theorem n6198_0_0j10 : SpanFeatureComponent (atomOwner ⟨6198,by decide⟩) 130 (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6198_valid endpointValue6199_valid endpointPass6198_10
theorem atomReplay6198 : Numerics.SpanFeatureBounds (atomOwner ⟨6198,by decide⟩) (atomSpan ⟨6198,by decide⟩) (atomLeft ⟨6198,by decide⟩) (atomRight ⟨6198,by decide⟩) := by
  have hs : atomSpan ⟨6198,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6198,by decide⟩ = (⟨736532147,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6198,by decide⟩ = (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6198_0_0j0
  · exact n6198_0_0j1
  · exact n6198_0_0j2
  · exact n6198_0_0j3
  · exact n6198_0_0j4
  · exact n6198_0_0j5
  · exact n6198_0_0j6
  · exact n6198_0_0j7
  · exact n6198_0_0j8
  · exact n6198_0_0j9
  · exact n6198_0_0j10
private theorem n6199_0_0j0 : SpanFeatureComponent (atomOwner ⟨6199,by decide⟩) 130 (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) (⟨3409929,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6199_0_0v (by simp) n6199_0_0t0
private theorem n6199_0_0j1 : SpanFeatureComponent (atomOwner ⟨6199,by decide⟩) 130 (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) (⟨3409929,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6199_0_0v (by simp) n6199_0_0t1
private theorem n6199_0_0j2 : SpanFeatureComponent (atomOwner ⟨6199,by decide⟩) 130 (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) (⟨3409929,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6199_0_0v (by simp) n6199_0_0t2
private theorem n6199_0_0j3 : SpanFeatureComponent (atomOwner ⟨6199,by decide⟩) 130 (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) (⟨3409929,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6199_0_0v (by simp) n6199_0_0t3
private theorem n6199_0_0j5 : SpanFeatureComponent (atomOwner ⟨6199,by decide⟩) 130 (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) (⟨3409929,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6199_0_0v (by simp) n6199_0_0t5
private theorem n6199_0_0j6 : SpanFeatureComponent (atomOwner ⟨6199,by decide⟩) 130 (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) (⟨3409929,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6199_0_0v (fun _ => activeSpan130) n6199_0_0t6
private theorem n6199_0_0j7 : SpanFeatureComponent (atomOwner ⟨6199,by decide⟩) 130 (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) (⟨3409929,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6199_0_0v (by simp) n6199_0_0t7
private theorem n6199_0_0j8 : SpanFeatureComponent (atomOwner ⟨6199,by decide⟩) 130 (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) (⟨3409929,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6199_0_0v (by simp) n6199_0_0t8
private theorem n6199_0_0j9 : SpanFeatureComponent (atomOwner ⟨6199,by decide⟩) 130 (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) (⟨3409929,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6199_0_0v (by simp) n6199_0_0t9
private theorem n6199_0_0j4 : SpanFeatureComponent (atomOwner ⟨6199,by decide⟩) 130 (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) (⟨3409929,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6199_valid endpointValue6200_valid endpointPass6199_4
private theorem n6199_0_0j10 : SpanFeatureComponent (atomOwner ⟨6199,by decide⟩) 130 (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) (⟨3409929,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6199_valid endpointValue6200_valid endpointPass6199_10
theorem atomReplay6199 : Numerics.SpanFeatureBounds (atomOwner ⟨6199,by decide⟩) (atomSpan ⟨6199,by decide⟩) (atomLeft ⟨6199,by decide⟩) (atomRight ⟨6199,by decide⟩) := by
  have hs : atomSpan ⟨6199,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6199,by decide⟩ = (⟨29461535461,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6199,by decide⟩ = (⟨3409929,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6199_0_0j0
  · exact n6199_0_0j1
  · exact n6199_0_0j2
  · exact n6199_0_0j3
  · exact n6199_0_0j4
  · exact n6199_0_0j5
  · exact n6199_0_0j6
  · exact n6199_0_0j7
  · exact n6199_0_0j8
  · exact n6199_0_0j9
  · exact n6199_0_0j10
private theorem n6200_0_0j0 : SpanFeatureComponent (atomOwner ⟨6200,by decide⟩) 130 (⟨3409929,5242880,by decide,by decide⟩ : ℚ) (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6200_0_0v (by simp) n6200_0_0t0
private theorem n6200_0_0j1 : SpanFeatureComponent (atomOwner ⟨6200,by decide⟩) 130 (⟨3409929,5242880,by decide,by decide⟩ : ℚ) (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6200_0_0v (by simp) n6200_0_0t1
private theorem n6200_0_0j2 : SpanFeatureComponent (atomOwner ⟨6200,by decide⟩) 130 (⟨3409929,5242880,by decide,by decide⟩ : ℚ) (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6200_0_0v (by simp) n6200_0_0t2
private theorem n6200_0_0j3 : SpanFeatureComponent (atomOwner ⟨6200,by decide⟩) 130 (⟨3409929,5242880,by decide,by decide⟩ : ℚ) (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6200_0_0v (by simp) n6200_0_0t3
private theorem n6200_0_0j5 : SpanFeatureComponent (atomOwner ⟨6200,by decide⟩) 130 (⟨3409929,5242880,by decide,by decide⟩ : ℚ) (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6200_0_0v (by simp) n6200_0_0t5
private theorem n6200_0_0j6 : SpanFeatureComponent (atomOwner ⟨6200,by decide⟩) 130 (⟨3409929,5242880,by decide,by decide⟩ : ℚ) (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6200_0_0v (fun _ => activeSpan130) n6200_0_0t6
private theorem n6200_0_0j7 : SpanFeatureComponent (atomOwner ⟨6200,by decide⟩) 130 (⟨3409929,5242880,by decide,by decide⟩ : ℚ) (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6200_0_0v (by simp) n6200_0_0t7
private theorem n6200_0_0j8 : SpanFeatureComponent (atomOwner ⟨6200,by decide⟩) 130 (⟨3409929,5242880,by decide,by decide⟩ : ℚ) (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6200_0_0v (by simp) n6200_0_0t8
private theorem n6200_0_0j9 : SpanFeatureComponent (atomOwner ⟨6200,by decide⟩) 130 (⟨3409929,5242880,by decide,by decide⟩ : ℚ) (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6200_0_0v (by simp) n6200_0_0t9
private theorem n6200_0_0j4 : SpanFeatureComponent (atomOwner ⟨6200,by decide⟩) 130 (⟨3409929,5242880,by decide,by decide⟩ : ℚ) (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6200_valid endpointValue6201_valid endpointPass6200_4
private theorem n6200_0_0j10 : SpanFeatureComponent (atomOwner ⟨6200,by decide⟩) 130 (⟨3409929,5242880,by decide,by decide⟩ : ℚ) (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6200_valid endpointValue6201_valid endpointPass6200_10
theorem atomReplay6200 : Numerics.SpanFeatureBounds (atomOwner ⟨6200,by decide⟩) (atomSpan ⟨6200,by decide⟩) (atomLeft ⟨6200,by decide⟩) (atomRight ⟨6200,by decide⟩) := by
  have hs : atomSpan ⟨6200,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6200,by decide⟩ = (⟨3409929,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6200,by decide⟩ = (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6200_0_0j0
  · exact n6200_0_0j1
  · exact n6200_0_0j2
  · exact n6200_0_0j3
  · exact n6200_0_0j4
  · exact n6200_0_0j5
  · exact n6200_0_0j6
  · exact n6200_0_0j7
  · exact n6200_0_0j8
  · exact n6200_0_0j9
  · exact n6200_0_0j10
private theorem n6201_0_0j0 : SpanFeatureComponent (atomOwner ⟨6201,by decide⟩) 130 (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6201_0_0v (by simp) n6201_0_0t0
private theorem n6201_0_0j1 : SpanFeatureComponent (atomOwner ⟨6201,by decide⟩) 130 (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6201_0_0v (by simp) n6201_0_0t1
private theorem n6201_0_0j2 : SpanFeatureComponent (atomOwner ⟨6201,by decide⟩) 130 (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6201_0_0v (by simp) n6201_0_0t2
private theorem n6201_0_0j3 : SpanFeatureComponent (atomOwner ⟨6201,by decide⟩) 130 (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6201_0_0v (by simp) n6201_0_0t3
private theorem n6201_0_0j5 : SpanFeatureComponent (atomOwner ⟨6201,by decide⟩) 130 (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6201_0_0v (by simp) n6201_0_0t5
private theorem n6201_0_0j6 : SpanFeatureComponent (atomOwner ⟨6201,by decide⟩) 130 (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6201_0_0v (fun _ => activeSpan130) n6201_0_0t6
private theorem n6201_0_0j7 : SpanFeatureComponent (atomOwner ⟨6201,by decide⟩) 130 (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6201_0_0v (by simp) n6201_0_0t7
private theorem n6201_0_0j8 : SpanFeatureComponent (atomOwner ⟨6201,by decide⟩) 130 (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6201_0_0v (by simp) n6201_0_0t8
private theorem n6201_0_0j9 : SpanFeatureComponent (atomOwner ⟨6201,by decide⟩) 130 (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6201_0_0v (by simp) n6201_0_0t9
private theorem n6201_0_0j4 : SpanFeatureComponent (atomOwner ⟨6201,by decide⟩) 130 (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6201_valid endpointValue6202_valid endpointPass6201_4
private theorem n6201_0_0j10 : SpanFeatureComponent (atomOwner ⟨6201,by decide⟩) 130 (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6201_valid endpointValue6202_valid endpointPass6201_10
theorem atomReplay6201 : Numerics.SpanFeatureBounds (atomOwner ⟨6201,by decide⟩) (atomSpan ⟨6201,by decide⟩) (atomLeft ⟨6201,by decide⟩) (atomRight ⟨6201,by decide⟩) := by
  have hs : atomSpan ⟨6201,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6201,by decide⟩ = (⟨29462039171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6201,by decide⟩ = (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6201_0_0j0
  · exact n6201_0_0j1
  · exact n6201_0_0j2
  · exact n6201_0_0j3
  · exact n6201_0_0j4
  · exact n6201_0_0j5
  · exact n6201_0_0j6
  · exact n6201_0_0j7
  · exact n6201_0_0j8
  · exact n6201_0_0j9
  · exact n6201_0_0j10
private theorem n6202_0_0j0 : SpanFeatureComponent (atomOwner ⟨6202,by decide⟩) 130 (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) (⟨218241103,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6202_0_0v (by simp) n6202_0_0t0
private theorem n6202_0_0j1 : SpanFeatureComponent (atomOwner ⟨6202,by decide⟩) 130 (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) (⟨218241103,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6202_0_0v (by simp) n6202_0_0t1
private theorem n6202_0_0j2 : SpanFeatureComponent (atomOwner ⟨6202,by decide⟩) 130 (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) (⟨218241103,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6202_0_0v (by simp) n6202_0_0t2
private theorem n6202_0_0j3 : SpanFeatureComponent (atomOwner ⟨6202,by decide⟩) 130 (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) (⟨218241103,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6202_0_0v (by simp) n6202_0_0t3
private theorem n6202_0_0j5 : SpanFeatureComponent (atomOwner ⟨6202,by decide⟩) 130 (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) (⟨218241103,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6202_0_0v (by simp) n6202_0_0t5
private theorem n6202_0_0j6 : SpanFeatureComponent (atomOwner ⟨6202,by decide⟩) 130 (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) (⟨218241103,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6202_0_0v (fun _ => activeSpan130) n6202_0_0t6
private theorem n6202_0_0j7 : SpanFeatureComponent (atomOwner ⟨6202,by decide⟩) 130 (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) (⟨218241103,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6202_0_0v (by simp) n6202_0_0t7
private theorem n6202_0_0j8 : SpanFeatureComponent (atomOwner ⟨6202,by decide⟩) 130 (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) (⟨218241103,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6202_0_0v (by simp) n6202_0_0t8
private theorem n6202_0_0j9 : SpanFeatureComponent (atomOwner ⟨6202,by decide⟩) 130 (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) (⟨218241103,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6202_0_0v (by simp) n6202_0_0t9
private theorem n6202_0_0j4 : SpanFeatureComponent (atomOwner ⟨6202,by decide⟩) 130 (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) (⟨218241103,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6202_valid endpointValue6203_valid endpointPass6202_4
private theorem n6202_0_0j10 : SpanFeatureComponent (atomOwner ⟨6202,by decide⟩) 130 (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) (⟨218241103,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6202_valid endpointValue6203_valid endpointPass6202_10
theorem atomReplay6202 : Numerics.SpanFeatureBounds (atomOwner ⟨6202,by decide⟩) (atomSpan ⟨6202,by decide⟩) (atomLeft ⟨6202,by decide⟩) (atomRight ⟨6202,by decide⟩) := by
  have hs : atomSpan ⟨6202,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6202,by decide⟩ = (⟨3682786661,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6202,by decide⟩ = (⟨218241103,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6202_0_0j0
  · exact n6202_0_0j1
  · exact n6202_0_0j2
  · exact n6202_0_0j3
  · exact n6202_0_0j4
  · exact n6202_0_0j5
  · exact n6202_0_0j6
  · exact n6202_0_0j7
  · exact n6202_0_0j8
  · exact n6202_0_0j9
  · exact n6202_0_0j10
private theorem n6203_0_0j0 : SpanFeatureComponent (atomOwner ⟨6203,by decide⟩) 130 (⟨218241103,335544320,by decide,by decide⟩ : ℚ) (⟨57544543,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6203_0_0v (by simp) n6203_0_0t0
private theorem n6203_0_0j1 : SpanFeatureComponent (atomOwner ⟨6203,by decide⟩) 130 (⟨218241103,335544320,by decide,by decide⟩ : ℚ) (⟨57544543,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6203_0_0v (by simp) n6203_0_0t1
private theorem n6203_0_0j2 : SpanFeatureComponent (atomOwner ⟨6203,by decide⟩) 130 (⟨218241103,335544320,by decide,by decide⟩ : ℚ) (⟨57544543,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6203_0_0v (by simp) n6203_0_0t2
private theorem n6203_0_0j3 : SpanFeatureComponent (atomOwner ⟨6203,by decide⟩) 130 (⟨218241103,335544320,by decide,by decide⟩ : ℚ) (⟨57544543,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6203_0_0v (by simp) n6203_0_0t3
private theorem n6203_0_0j5 : SpanFeatureComponent (atomOwner ⟨6203,by decide⟩) 130 (⟨218241103,335544320,by decide,by decide⟩ : ℚ) (⟨57544543,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6203_0_0v (by simp) n6203_0_0t5
private theorem n6203_0_0j6 : SpanFeatureComponent (atomOwner ⟨6203,by decide⟩) 130 (⟨218241103,335544320,by decide,by decide⟩ : ℚ) (⟨57544543,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6203_0_0v (fun _ => activeSpan130) n6203_0_0t6
private theorem n6203_0_0j7 : SpanFeatureComponent (atomOwner ⟨6203,by decide⟩) 130 (⟨218241103,335544320,by decide,by decide⟩ : ℚ) (⟨57544543,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6203_0_0v (by simp) n6203_0_0t7
private theorem n6203_0_0j8 : SpanFeatureComponent (atomOwner ⟨6203,by decide⟩) 130 (⟨218241103,335544320,by decide,by decide⟩ : ℚ) (⟨57544543,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6203_0_0v (by simp) n6203_0_0t8
private theorem n6203_0_0j9 : SpanFeatureComponent (atomOwner ⟨6203,by decide⟩) 130 (⟨218241103,335544320,by decide,by decide⟩ : ℚ) (⟨57544543,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6203_0_0v (by simp) n6203_0_0t9
private theorem n6203_0_0j4 : SpanFeatureComponent (atomOwner ⟨6203,by decide⟩) 130 (⟨218241103,335544320,by decide,by decide⟩ : ℚ) (⟨57544543,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6203_valid endpointValue6204_valid endpointPass6203_4
private theorem n6203_0_0j10 : SpanFeatureComponent (atomOwner ⟨6203,by decide⟩) 130 (⟨218241103,335544320,by decide,by decide⟩ : ℚ) (⟨57544543,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6203_valid endpointValue6204_valid endpointPass6203_10
theorem atomReplay6203 : Numerics.SpanFeatureBounds (atomOwner ⟨6203,by decide⟩) (atomSpan ⟨6203,by decide⟩) (atomLeft ⟨6203,by decide⟩) (atomRight ⟨6203,by decide⟩) := by
  have hs : atomSpan ⟨6203,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6203,by decide⟩ = (⟨218241103,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6203,by decide⟩ = (⟨57544543,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6203_0_0j0
  · exact n6203_0_0j1
  · exact n6203_0_0j2
  · exact n6203_0_0j3
  · exact n6203_0_0j4
  · exact n6203_0_0j5
  · exact n6203_0_0j6
  · exact n6203_0_0j7
  · exact n6203_0_0j8
  · exact n6203_0_0j9
  · exact n6203_0_0j10
private theorem n6204_0_0j0 : SpanFeatureComponent (atomOwner ⟨6204,by decide⟩) 130 (⟨57544543,88473600,by decide,by decide⟩ : ℚ) (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6204_0_0v (by simp) n6204_0_0t0
private theorem n6204_0_0j1 : SpanFeatureComponent (atomOwner ⟨6204,by decide⟩) 130 (⟨57544543,88473600,by decide,by decide⟩ : ℚ) (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6204_0_0v (by simp) n6204_0_0t1
private theorem n6204_0_0j2 : SpanFeatureComponent (atomOwner ⟨6204,by decide⟩) 130 (⟨57544543,88473600,by decide,by decide⟩ : ℚ) (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6204_0_0v (by simp) n6204_0_0t2
private theorem n6204_0_0j3 : SpanFeatureComponent (atomOwner ⟨6204,by decide⟩) 130 (⟨57544543,88473600,by decide,by decide⟩ : ℚ) (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6204_0_0v (by simp) n6204_0_0t3
private theorem n6204_0_0j5 : SpanFeatureComponent (atomOwner ⟨6204,by decide⟩) 130 (⟨57544543,88473600,by decide,by decide⟩ : ℚ) (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6204_0_0v (by simp) n6204_0_0t5
private theorem n6204_0_0j6 : SpanFeatureComponent (atomOwner ⟨6204,by decide⟩) 130 (⟨57544543,88473600,by decide,by decide⟩ : ℚ) (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6204_0_0v (fun _ => activeSpan130) n6204_0_0t6
private theorem n6204_0_0j7 : SpanFeatureComponent (atomOwner ⟨6204,by decide⟩) 130 (⟨57544543,88473600,by decide,by decide⟩ : ℚ) (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6204_0_0v (by simp) n6204_0_0t7
private theorem n6204_0_0j8 : SpanFeatureComponent (atomOwner ⟨6204,by decide⟩) 130 (⟨57544543,88473600,by decide,by decide⟩ : ℚ) (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6204_0_0v (by simp) n6204_0_0t8
private theorem n6204_0_0j9 : SpanFeatureComponent (atomOwner ⟨6204,by decide⟩) 130 (⟨57544543,88473600,by decide,by decide⟩ : ℚ) (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6204_0_0v (by simp) n6204_0_0t9
private theorem n6204_0_0j4 : SpanFeatureComponent (atomOwner ⟨6204,by decide⟩) 130 (⟨57544543,88473600,by decide,by decide⟩ : ℚ) (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6204_valid endpointValue6205_valid endpointPass6204_4
private theorem n6204_0_0j10 : SpanFeatureComponent (atomOwner ⟨6204,by decide⟩) 130 (⟨57544543,88473600,by decide,by decide⟩ : ℚ) (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6204_valid endpointValue6205_valid endpointPass6204_10
theorem atomReplay6204 : Numerics.SpanFeatureBounds (atomOwner ⟨6204,by decide⟩) (atomSpan ⟨6204,by decide⟩) (atomLeft ⟨6204,by decide⟩) (atomRight ⟨6204,by decide⟩) := by
  have hs : atomSpan ⟨6204,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6204,by decide⟩ = (⟨57544543,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6204,by decide⟩ = (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6204_0_0j0
  · exact n6204_0_0j1
  · exact n6204_0_0j2
  · exact n6204_0_0j3
  · exact n6204_0_0j4
  · exact n6204_0_0j5
  · exact n6204_0_0j6
  · exact n6204_0_0j7
  · exact n6204_0_0j8
  · exact n6204_0_0j9
  · exact n6204_0_0j10
private theorem n6205_0_0j0 : SpanFeatureComponent (atomOwner ⟨6205,by decide⟩) 130 (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) (⟨136404281,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6205_0_0v (by simp) n6205_0_0t0
private theorem n6205_0_0j1 : SpanFeatureComponent (atomOwner ⟨6205,by decide⟩) 130 (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) (⟨136404281,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6205_0_0v (by simp) n6205_0_0t1
private theorem n6205_0_0j2 : SpanFeatureComponent (atomOwner ⟨6205,by decide⟩) 130 (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) (⟨136404281,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6205_0_0v (by simp) n6205_0_0t2
private theorem n6205_0_0j3 : SpanFeatureComponent (atomOwner ⟨6205,by decide⟩) 130 (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) (⟨136404281,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6205_0_0v (by simp) n6205_0_0t3
private theorem n6205_0_0j5 : SpanFeatureComponent (atomOwner ⟨6205,by decide⟩) 130 (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) (⟨136404281,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6205_0_0v (by simp) n6205_0_0t5
private theorem n6205_0_0j6 : SpanFeatureComponent (atomOwner ⟨6205,by decide⟩) 130 (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) (⟨136404281,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6205_0_0v (fun _ => activeSpan130) n6205_0_0t6
private theorem n6205_0_0j7 : SpanFeatureComponent (atomOwner ⟨6205,by decide⟩) 130 (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) (⟨136404281,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6205_0_0v (by simp) n6205_0_0t7
private theorem n6205_0_0j8 : SpanFeatureComponent (atomOwner ⟨6205,by decide⟩) 130 (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) (⟨136404281,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6205_0_0v (by simp) n6205_0_0t8
private theorem n6205_0_0j9 : SpanFeatureComponent (atomOwner ⟨6205,by decide⟩) 130 (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) (⟨136404281,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6205_0_0v (by simp) n6205_0_0t9
private theorem n6205_0_0j4 : SpanFeatureComponent (atomOwner ⟨6205,by decide⟩) 130 (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) (⟨136404281,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6205_valid endpointValue6206_valid endpointPass6205_4
private theorem n6205_0_0j10 : SpanFeatureComponent (atomOwner ⟨6205,by decide⟩) 130 (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) (⟨136404281,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6205_valid endpointValue6206_valid endpointPass6205_10
theorem atomReplay6205 : Numerics.SpanFeatureBounds (atomOwner ⟨6205,by decide⟩) (atomSpan ⟨6205,by decide⟩) (atomLeft ⟨6205,by decide⟩) (atomRight ⟨6205,by decide⟩) := by
  have hs : atomSpan ⟨6205,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6205,by decide⟩ = (⟨5892612923,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6205,by decide⟩ = (⟨136404281,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6205_0_0j0
  · exact n6205_0_0j1
  · exact n6205_0_0j2
  · exact n6205_0_0j3
  · exact n6205_0_0j4
  · exact n6205_0_0j5
  · exact n6205_0_0j6
  · exact n6205_0_0j7
  · exact n6205_0_0j8
  · exact n6205_0_0j9
  · exact n6205_0_0j10
private theorem n6206_0_0j0 : SpanFeatureComponent (atomOwner ⟨6206,by decide⟩) 130 (⟨136404281,209715200,by decide,by decide⟩ : ℚ) (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6206_0_0v (by simp) n6206_0_0t0
private theorem n6206_0_0j1 : SpanFeatureComponent (atomOwner ⟨6206,by decide⟩) 130 (⟨136404281,209715200,by decide,by decide⟩ : ℚ) (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6206_0_0v (by simp) n6206_0_0t1
private theorem n6206_0_0j2 : SpanFeatureComponent (atomOwner ⟨6206,by decide⟩) 130 (⟨136404281,209715200,by decide,by decide⟩ : ℚ) (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6206_0_0v (by simp) n6206_0_0t2
private theorem n6206_0_0j3 : SpanFeatureComponent (atomOwner ⟨6206,by decide⟩) 130 (⟨136404281,209715200,by decide,by decide⟩ : ℚ) (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6206_0_0v (by simp) n6206_0_0t3
private theorem n6206_0_0j5 : SpanFeatureComponent (atomOwner ⟨6206,by decide⟩) 130 (⟨136404281,209715200,by decide,by decide⟩ : ℚ) (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6206_0_0v (by simp) n6206_0_0t5
private theorem n6206_0_0j6 : SpanFeatureComponent (atomOwner ⟨6206,by decide⟩) 130 (⟨136404281,209715200,by decide,by decide⟩ : ℚ) (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6206_0_0v (fun _ => activeSpan130) n6206_0_0t6
private theorem n6206_0_0j7 : SpanFeatureComponent (atomOwner ⟨6206,by decide⟩) 130 (⟨136404281,209715200,by decide,by decide⟩ : ℚ) (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6206_0_0v (by simp) n6206_0_0t7
private theorem n6206_0_0j8 : SpanFeatureComponent (atomOwner ⟨6206,by decide⟩) 130 (⟨136404281,209715200,by decide,by decide⟩ : ℚ) (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6206_0_0v (by simp) n6206_0_0t8
private theorem n6206_0_0j9 : SpanFeatureComponent (atomOwner ⟨6206,by decide⟩) 130 (⟨136404281,209715200,by decide,by decide⟩ : ℚ) (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6206_0_0v (by simp) n6206_0_0t9
private theorem n6206_0_0j4 : SpanFeatureComponent (atomOwner ⟨6206,by decide⟩) 130 (⟨136404281,209715200,by decide,by decide⟩ : ℚ) (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6206_valid endpointValue6207_valid endpointPass6206_4
private theorem n6206_0_0j10 : SpanFeatureComponent (atomOwner ⟨6206,by decide⟩) 130 (⟨136404281,209715200,by decide,by decide⟩ : ℚ) (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6206_valid endpointValue6207_valid endpointPass6206_10
theorem atomReplay6206 : Numerics.SpanFeatureBounds (atomOwner ⟨6206,by decide⟩) (atomSpan ⟨6206,by decide⟩) (atomLeft ⟨6206,by decide⟩) (atomRight ⟨6206,by decide⟩) := by
  have hs : atomSpan ⟨6206,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6206,by decide⟩ = (⟨136404281,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6206,by decide⟩ = (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6206_0_0j0
  · exact n6206_0_0j1
  · exact n6206_0_0j2
  · exact n6206_0_0j3
  · exact n6206_0_0j4
  · exact n6206_0_0j5
  · exact n6206_0_0j6
  · exact n6206_0_0j7
  · exact n6206_0_0j8
  · exact n6206_0_0j9
  · exact n6206_0_0j10
private theorem n6207_0_0j0 : SpanFeatureComponent (atomOwner ⟨6207,by decide⟩) 130 (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) (⟨92074529,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6207_0_0v (by simp) n6207_0_0t0
private theorem n6207_0_0j1 : SpanFeatureComponent (atomOwner ⟨6207,by decide⟩) 130 (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) (⟨92074529,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6207_0_0v (by simp) n6207_0_0t1
private theorem n6207_0_0j2 : SpanFeatureComponent (atomOwner ⟨6207,by decide⟩) 130 (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) (⟨92074529,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6207_0_0v (by simp) n6207_0_0t2
private theorem n6207_0_0j3 : SpanFeatureComponent (atomOwner ⟨6207,by decide⟩) 130 (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) (⟨92074529,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6207_0_0v (by simp) n6207_0_0t3
private theorem n6207_0_0j5 : SpanFeatureComponent (atomOwner ⟨6207,by decide⟩) 130 (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) (⟨92074529,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6207_0_0v (by simp) n6207_0_0t5
private theorem n6207_0_0j6 : SpanFeatureComponent (atomOwner ⟨6207,by decide⟩) 130 (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) (⟨92074529,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6207_0_0v (fun _ => activeSpan130) n6207_0_0t6
private theorem n6207_0_0j7 : SpanFeatureComponent (atomOwner ⟨6207,by decide⟩) 130 (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) (⟨92074529,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6207_0_0v (by simp) n6207_0_0t7
private theorem n6207_0_0j8 : SpanFeatureComponent (atomOwner ⟨6207,by decide⟩) 130 (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) (⟨92074529,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6207_0_0v (by simp) n6207_0_0t8
private theorem n6207_0_0j9 : SpanFeatureComponent (atomOwner ⟨6207,by decide⟩) 130 (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) (⟨92074529,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6207_0_0v (by simp) n6207_0_0t9
private theorem n6207_0_0j4 : SpanFeatureComponent (atomOwner ⟨6207,by decide⟩) 130 (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) (⟨92074529,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6207_valid endpointValue6208_valid endpointPass6207_4
private theorem n6207_0_0j10 : SpanFeatureComponent (atomOwner ⟨6207,by decide⟩) 130 (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) (⟨92074529,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6207_valid endpointValue6208_valid endpointPass6207_10
theorem atomReplay6207 : Numerics.SpanFeatureBounds (atomOwner ⟨6207,by decide⟩) (atomSpan ⟨6207,by decide⟩) (atomLeft ⟨6207,by decide⟩) (atomRight ⟨6207,by decide⟩) := by
  have hs : atomSpan ⟨6207,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6207,by decide⟩ = (⟨29463586253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6207,by decide⟩ = (⟨92074529,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6207_0_0j0
  · exact n6207_0_0j1
  · exact n6207_0_0j2
  · exact n6207_0_0j3
  · exact n6207_0_0j4
  · exact n6207_0_0j5
  · exact n6207_0_0j6
  · exact n6207_0_0j7
  · exact n6207_0_0j8
  · exact n6207_0_0j9
  · exact n6207_0_0j10

theorem replayPart193 : CoversIndices AtomReplayed 6176 6208 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6176 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6176
  · intro h
    exact atomReplay6177
  · intro h
    exact atomReplay6178
  · intro h
    exact atomReplay6179
  · intro h
    exact atomReplay6180
  · intro h
    exact atomReplay6181
  · intro h
    exact atomReplay6182
  · intro h
    exact atomReplay6183
  · intro h
    exact atomReplay6184
  · intro h
    exact atomReplay6185
  · intro h
    exact atomReplay6186
  · intro h
    exact atomReplay6187
  · intro h
    exact atomReplay6188
  · intro h
    exact atomReplay6189
  · intro h
    exact atomReplay6190
  · intro h
    exact atomReplay6191
  · intro h
    exact atomReplay6192
  · intro h
    exact atomReplay6193
  · intro h
    exact atomReplay6194
  · intro h
    exact atomReplay6195
  · intro h
    exact atomReplay6196
  · intro h
    exact atomReplay6197
  · intro h
    exact atomReplay6198
  · intro h
    exact atomReplay6199
  · intro h
    exact atomReplay6200
  · intro h
    exact atomReplay6201
  · intro h
    exact atomReplay6202
  · intro h
    exact atomReplay6203
  · intro h
    exact atomReplay6204
  · intro h
    exact atomReplay6205
  · intro h
    exact atomReplay6206
  · intro h
    exact atomReplay6207
end Frankl.CertificateFeature
