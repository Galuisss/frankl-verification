import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part194
import Frankl.CertificateFeatureReplay.Part192
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6208_0_0j0 : SpanFeatureComponent (atomOwner ⟨6208,by decide⟩) 130 (⟨92074529,141557760,by decide,by decide⟩ : ℚ) (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6208_0_0v (by simp) n6208_0_0t0
private theorem n6208_0_0j1 : SpanFeatureComponent (atomOwner ⟨6208,by decide⟩) 130 (⟨92074529,141557760,by decide,by decide⟩ : ℚ) (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6208_0_0v (by simp) n6208_0_0t1
private theorem n6208_0_0j2 : SpanFeatureComponent (atomOwner ⟨6208,by decide⟩) 130 (⟨92074529,141557760,by decide,by decide⟩ : ℚ) (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6208_0_0v (by simp) n6208_0_0t2
private theorem n6208_0_0j3 : SpanFeatureComponent (atomOwner ⟨6208,by decide⟩) 130 (⟨92074529,141557760,by decide,by decide⟩ : ℚ) (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6208_0_0v (by simp) n6208_0_0t3
private theorem n6208_0_0j5 : SpanFeatureComponent (atomOwner ⟨6208,by decide⟩) 130 (⟨92074529,141557760,by decide,by decide⟩ : ℚ) (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6208_0_0v (by simp) n6208_0_0t5
private theorem n6208_0_0j6 : SpanFeatureComponent (atomOwner ⟨6208,by decide⟩) 130 (⟨92074529,141557760,by decide,by decide⟩ : ℚ) (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6208_0_0v (fun _ => activeSpan130) n6208_0_0t6
private theorem n6208_0_0j7 : SpanFeatureComponent (atomOwner ⟨6208,by decide⟩) 130 (⟨92074529,141557760,by decide,by decide⟩ : ℚ) (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6208_0_0v (by simp) n6208_0_0t7
private theorem n6208_0_0j8 : SpanFeatureComponent (atomOwner ⟨6208,by decide⟩) 130 (⟨92074529,141557760,by decide,by decide⟩ : ℚ) (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6208_0_0v (by simp) n6208_0_0t8
private theorem n6208_0_0j9 : SpanFeatureComponent (atomOwner ⟨6208,by decide⟩) 130 (⟨92074529,141557760,by decide,by decide⟩ : ℚ) (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6208_0_0v (by simp) n6208_0_0t9
private theorem n6208_0_0j4 : SpanFeatureComponent (atomOwner ⟨6208,by decide⟩) 130 (⟨92074529,141557760,by decide,by decide⟩ : ℚ) (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6208_valid endpointValue6209_valid endpointPass6208_4
private theorem n6208_0_0j10 : SpanFeatureComponent (atomOwner ⟨6208,by decide⟩) 130 (⟨92074529,141557760,by decide,by decide⟩ : ℚ) (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6208_valid endpointValue6209_valid endpointPass6208_10
theorem atomReplay6208 : Numerics.SpanFeatureBounds (atomOwner ⟨6208,by decide⟩) (atomSpan ⟨6208,by decide⟩) (atomLeft ⟨6208,by decide⟩) (atomRight ⟨6208,by decide⟩) := by
  have hs : atomSpan ⟨6208,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6208,by decide⟩ = (⟨92074529,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6208,by decide⟩ = (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6208_0_0j0
  · exact n6208_0_0j1
  · exact n6208_0_0j2
  · exact n6208_0_0j3
  · exact n6208_0_0j4
  · exact n6208_0_0j5
  · exact n6208_0_0j6
  · exact n6208_0_0j7
  · exact n6208_0_0j8
  · exact n6208_0_0j9
  · exact n6208_0_0j10
private theorem n6209_0_0j0 : SpanFeatureComponent (atomOwner ⟨6209,by decide⟩) 130 (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6209_0_0v (by simp) n6209_0_0t0
private theorem n6209_0_0j1 : SpanFeatureComponent (atomOwner ⟨6209,by decide⟩) 130 (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6209_0_0v (by simp) n6209_0_0t1
private theorem n6209_0_0j2 : SpanFeatureComponent (atomOwner ⟨6209,by decide⟩) 130 (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6209_0_0v (by simp) n6209_0_0t2
private theorem n6209_0_0j3 : SpanFeatureComponent (atomOwner ⟨6209,by decide⟩) 130 (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6209_0_0v (by simp) n6209_0_0t3
private theorem n6209_0_0j5 : SpanFeatureComponent (atomOwner ⟨6209,by decide⟩) 130 (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6209_0_0v (by simp) n6209_0_0t5
private theorem n6209_0_0j6 : SpanFeatureComponent (atomOwner ⟨6209,by decide⟩) 130 (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6209_0_0v (fun _ => activeSpan130) n6209_0_0t6
private theorem n6209_0_0j7 : SpanFeatureComponent (atomOwner ⟨6209,by decide⟩) 130 (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6209_0_0v (by simp) n6209_0_0t7
private theorem n6209_0_0j8 : SpanFeatureComponent (atomOwner ⟨6209,by decide⟩) 130 (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6209_0_0v (by simp) n6209_0_0t8
private theorem n6209_0_0j9 : SpanFeatureComponent (atomOwner ⟨6209,by decide⟩) 130 (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6209_0_0v (by simp) n6209_0_0t9
private theorem n6209_0_0j4 : SpanFeatureComponent (atomOwner ⟨6209,by decide⟩) 130 (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6209_valid endpointValue6210_valid endpointPass6209_4
private theorem n6209_0_0j10 : SpanFeatureComponent (atomOwner ⟨6209,by decide⟩) 130 (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6209_valid endpointValue6210_valid endpointPass6209_10
theorem atomReplay6209 : Numerics.SpanFeatureBounds (atomOwner ⟨6209,by decide⟩) (atomSpan ⟨6209,by decide⟩) (atomLeft ⟨6209,by decide⟩) (atomRight ⟨6209,by decide⟩) := by
  have hs : atomSpan ⟨6209,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6209,by decide⟩ = (⟨1091263473,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6209,by decide⟩ = (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6209_0_0j0
  · exact n6209_0_0j1
  · exact n6209_0_0j2
  · exact n6209_0_0j3
  · exact n6209_0_0j4
  · exact n6209_0_0j5
  · exact n6209_0_0j6
  · exact n6209_0_0j7
  · exact n6209_0_0j8
  · exact n6209_0_0j9
  · exact n6209_0_0j10
private theorem n6210_0_0j0 : SpanFeatureComponent (atomOwner ⟨6210,by decide⟩) 130 (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6210_0_0v (by simp) n6210_0_0t0
private theorem n6210_0_0j1 : SpanFeatureComponent (atomOwner ⟨6210,by decide⟩) 130 (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6210_0_0v (by simp) n6210_0_0t1
private theorem n6210_0_0j2 : SpanFeatureComponent (atomOwner ⟨6210,by decide⟩) 130 (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6210_0_0v (by simp) n6210_0_0t2
private theorem n6210_0_0j3 : SpanFeatureComponent (atomOwner ⟨6210,by decide⟩) 130 (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6210_0_0v (by simp) n6210_0_0t3
private theorem n6210_0_0j5 : SpanFeatureComponent (atomOwner ⟨6210,by decide⟩) 130 (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6210_0_0v (by simp) n6210_0_0t5
private theorem n6210_0_0j6 : SpanFeatureComponent (atomOwner ⟨6210,by decide⟩) 130 (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6210_0_0v (fun _ => activeSpan130) n6210_0_0t6
private theorem n6210_0_0j7 : SpanFeatureComponent (atomOwner ⟨6210,by decide⟩) 130 (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6210_0_0v (by simp) n6210_0_0t7
private theorem n6210_0_0j8 : SpanFeatureComponent (atomOwner ⟨6210,by decide⟩) 130 (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6210_0_0v (by simp) n6210_0_0t8
private theorem n6210_0_0j9 : SpanFeatureComponent (atomOwner ⟨6210,by decide⟩) 130 (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6210_0_0v (by simp) n6210_0_0t9
private theorem n6210_0_0j4 : SpanFeatureComponent (atomOwner ⟨6210,by decide⟩) 130 (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6210_valid endpointValue6211_valid endpointPass6210_4
private theorem n6210_0_0j10 : SpanFeatureComponent (atomOwner ⟨6210,by decide⟩) 130 (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6210_valid endpointValue6211_valid endpointPass6210_10
theorem atomReplay6210 : Numerics.SpanFeatureBounds (atomOwner ⟨6210,by decide⟩) (atomSpan ⟨6210,by decide⟩) (atomLeft ⟨6210,by decide⟩) (atomRight ⟨6210,by decide⟩) := by
  have hs : atomSpan ⟨6210,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6210,by decide⟩ = (⟨736609493,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6210,by decide⟩ = (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6210_0_0j0
  · exact n6210_0_0j1
  · exact n6210_0_0j2
  · exact n6210_0_0j3
  · exact n6210_0_0j4
  · exact n6210_0_0j5
  · exact n6210_0_0j6
  · exact n6210_0_0j7
  · exact n6210_0_0j8
  · exact n6210_0_0j9
  · exact n6210_0_0j10
private theorem n6211_0_0j0 : SpanFeatureComponent (atomOwner ⟨6211,by decide⟩) 130 (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) (⟨266429,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6211_0_0v (by simp) n6211_0_0t0
private theorem n6211_0_0j1 : SpanFeatureComponent (atomOwner ⟨6211,by decide⟩) 130 (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) (⟨266429,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6211_0_0v (by simp) n6211_0_0t1
private theorem n6211_0_0j2 : SpanFeatureComponent (atomOwner ⟨6211,by decide⟩) 130 (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) (⟨266429,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6211_0_0v (by simp) n6211_0_0t2
private theorem n6211_0_0j3 : SpanFeatureComponent (atomOwner ⟨6211,by decide⟩) 130 (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) (⟨266429,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6211_0_0v (by simp) n6211_0_0t3
private theorem n6211_0_0j5 : SpanFeatureComponent (atomOwner ⟨6211,by decide⟩) 130 (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) (⟨266429,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6211_0_0v (by simp) n6211_0_0t5
private theorem n6211_0_0j6 : SpanFeatureComponent (atomOwner ⟨6211,by decide⟩) 130 (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) (⟨266429,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6211_0_0v (fun _ => activeSpan130) n6211_0_0t6
private theorem n6211_0_0j7 : SpanFeatureComponent (atomOwner ⟨6211,by decide⟩) 130 (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) (⟨266429,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6211_0_0v (by simp) n6211_0_0t7
private theorem n6211_0_0j8 : SpanFeatureComponent (atomOwner ⟨6211,by decide⟩) 130 (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) (⟨266429,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6211_0_0v (by simp) n6211_0_0t8
private theorem n6211_0_0j9 : SpanFeatureComponent (atomOwner ⟨6211,by decide⟩) 130 (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) (⟨266429,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6211_0_0v (by simp) n6211_0_0t9
private theorem n6211_0_0j4 : SpanFeatureComponent (atomOwner ⟨6211,by decide⟩) 130 (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) (⟨266429,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6211_valid endpointValue6212_valid endpointPass6211_4
private theorem n6211_0_0j10 : SpanFeatureComponent (atomOwner ⟨6211,by decide⟩) 130 (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) (⟨266429,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6211_valid endpointValue6212_valid endpointPass6211_10
theorem atomReplay6211 : Numerics.SpanFeatureBounds (atomOwner ⟨6211,by decide⟩) (atomSpan ⟨6211,by decide⟩) (atomLeft ⟨6211,by decide⟩) (atomRight ⟨6211,by decide⟩) := by
  have hs : atomSpan ⟨6211,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6211,by decide⟩ = (⟨29464647121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6211,by decide⟩ = (⟨266429,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6211_0_0j0
  · exact n6211_0_0j1
  · exact n6211_0_0j2
  · exact n6211_0_0j3
  · exact n6211_0_0j4
  · exact n6211_0_0j5
  · exact n6211_0_0j6
  · exact n6211_0_0j7
  · exact n6211_0_0j8
  · exact n6211_0_0j9
  · exact n6211_0_0j10
private theorem n6212_0_0j0 : SpanFeatureComponent (atomOwner ⟨6212,by decide⟩) 130 (⟨266429,409600,by decide,by decide⟩ : ℚ) (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6212_0_0v (by simp) n6212_0_0t0
private theorem n6212_0_0j1 : SpanFeatureComponent (atomOwner ⟨6212,by decide⟩) 130 (⟨266429,409600,by decide,by decide⟩ : ℚ) (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6212_0_0v (by simp) n6212_0_0t1
private theorem n6212_0_0j2 : SpanFeatureComponent (atomOwner ⟨6212,by decide⟩) 130 (⟨266429,409600,by decide,by decide⟩ : ℚ) (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6212_0_0v (by simp) n6212_0_0t2
private theorem n6212_0_0j3 : SpanFeatureComponent (atomOwner ⟨6212,by decide⟩) 130 (⟨266429,409600,by decide,by decide⟩ : ℚ) (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6212_0_0v (by simp) n6212_0_0t3
private theorem n6212_0_0j5 : SpanFeatureComponent (atomOwner ⟨6212,by decide⟩) 130 (⟨266429,409600,by decide,by decide⟩ : ℚ) (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6212_0_0v (by simp) n6212_0_0t5
private theorem n6212_0_0j6 : SpanFeatureComponent (atomOwner ⟨6212,by decide⟩) 130 (⟨266429,409600,by decide,by decide⟩ : ℚ) (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6212_0_0v (fun _ => activeSpan130) n6212_0_0t6
private theorem n6212_0_0j7 : SpanFeatureComponent (atomOwner ⟨6212,by decide⟩) 130 (⟨266429,409600,by decide,by decide⟩ : ℚ) (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6212_0_0v (by simp) n6212_0_0t7
private theorem n6212_0_0j8 : SpanFeatureComponent (atomOwner ⟨6212,by decide⟩) 130 (⟨266429,409600,by decide,by decide⟩ : ℚ) (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6212_0_0v (by simp) n6212_0_0t8
private theorem n6212_0_0j9 : SpanFeatureComponent (atomOwner ⟨6212,by decide⟩) 130 (⟨266429,409600,by decide,by decide⟩ : ℚ) (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6212_0_0v (by simp) n6212_0_0t9
private theorem n6212_0_0j4 : SpanFeatureComponent (atomOwner ⟨6212,by decide⟩) 130 (⟨266429,409600,by decide,by decide⟩ : ℚ) (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6212_valid endpointValue6213_valid endpointPass6212_4
private theorem n6212_0_0j10 : SpanFeatureComponent (atomOwner ⟨6212,by decide⟩) 130 (⟨266429,409600,by decide,by decide⟩ : ℚ) (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6212_valid endpointValue6213_valid endpointPass6212_10
theorem atomReplay6212 : Numerics.SpanFeatureBounds (atomOwner ⟨6212,by decide⟩) (atomSpan ⟨6212,by decide⟩) (atomLeft ⟨6212,by decide⟩) (atomRight ⟨6212,by decide⟩) := by
  have hs : atomSpan ⟨6212,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6212,by decide⟩ = (⟨266429,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6212,by decide⟩ = (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6212_0_0j0
  · exact n6212_0_0j1
  · exact n6212_0_0j2
  · exact n6212_0_0j3
  · exact n6212_0_0j4
  · exact n6212_0_0j5
  · exact n6212_0_0j6
  · exact n6212_0_0j7
  · exact n6212_0_0j8
  · exact n6212_0_0j9
  · exact n6212_0_0j10
private theorem n6213_0_0j0 : SpanFeatureComponent (atomOwner ⟨6213,by decide⟩) 130 (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6213_0_0v (by simp) n6213_0_0t0
private theorem n6213_0_0j1 : SpanFeatureComponent (atomOwner ⟨6213,by decide⟩) 130 (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6213_0_0v (by simp) n6213_0_0t1
private theorem n6213_0_0j2 : SpanFeatureComponent (atomOwner ⟨6213,by decide⟩) 130 (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6213_0_0v (by simp) n6213_0_0t2
private theorem n6213_0_0j3 : SpanFeatureComponent (atomOwner ⟨6213,by decide⟩) 130 (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6213_0_0v (by simp) n6213_0_0t3
private theorem n6213_0_0j5 : SpanFeatureComponent (atomOwner ⟨6213,by decide⟩) 130 (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6213_0_0v (by simp) n6213_0_0t5
private theorem n6213_0_0j6 : SpanFeatureComponent (atomOwner ⟨6213,by decide⟩) 130 (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6213_0_0v (fun _ => activeSpan130) n6213_0_0t6
private theorem n6213_0_0j7 : SpanFeatureComponent (atomOwner ⟨6213,by decide⟩) 130 (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6213_0_0v (by simp) n6213_0_0t7
private theorem n6213_0_0j8 : SpanFeatureComponent (atomOwner ⟨6213,by decide⟩) 130 (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6213_0_0v (by simp) n6213_0_0t8
private theorem n6213_0_0j9 : SpanFeatureComponent (atomOwner ⟨6213,by decide⟩) 130 (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6213_0_0v (by simp) n6213_0_0t9
private theorem n6213_0_0j4 : SpanFeatureComponent (atomOwner ⟨6213,by decide⟩) 130 (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6213_valid endpointValue6214_valid endpointPass6213_4
private theorem n6213_0_0j10 : SpanFeatureComponent (atomOwner ⟨6213,by decide⟩) 130 (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6213_valid endpointValue6214_valid endpointPass6213_10
theorem atomReplay6213 : Numerics.SpanFeatureBounds (atomOwner ⟨6213,by decide⟩) (atomSpan ⟨6213,by decide⟩) (atomLeft ⟨6213,by decide⟩) (atomRight ⟨6213,by decide⟩) := by
  have hs : atomSpan ⟨6213,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6213,by decide⟩ = (⟨5893037251,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6213,by decide⟩ = (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6213_0_0j0
  · exact n6213_0_0j1
  · exact n6213_0_0j2
  · exact n6213_0_0j3
  · exact n6213_0_0j4
  · exact n6213_0_0j5
  · exact n6213_0_0j6
  · exact n6213_0_0j7
  · exact n6213_0_0j8
  · exact n6213_0_0j9
  · exact n6213_0_0j10
private theorem n6214_0_0j0 : SpanFeatureComponent (atomOwner ⟨6214,by decide⟩) 130 (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) (⟨43652935,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6214_0_0v (by simp) n6214_0_0t0
private theorem n6214_0_0j1 : SpanFeatureComponent (atomOwner ⟨6214,by decide⟩) 130 (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) (⟨43652935,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6214_0_0v (by simp) n6214_0_0t1
private theorem n6214_0_0j2 : SpanFeatureComponent (atomOwner ⟨6214,by decide⟩) 130 (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) (⟨43652935,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6214_0_0v (by simp) n6214_0_0t2
private theorem n6214_0_0j3 : SpanFeatureComponent (atomOwner ⟨6214,by decide⟩) 130 (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) (⟨43652935,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6214_0_0v (by simp) n6214_0_0t3
private theorem n6214_0_0j5 : SpanFeatureComponent (atomOwner ⟨6214,by decide⟩) 130 (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) (⟨43652935,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6214_0_0v (by simp) n6214_0_0t5
private theorem n6214_0_0j6 : SpanFeatureComponent (atomOwner ⟨6214,by decide⟩) 130 (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) (⟨43652935,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6214_0_0v (fun _ => activeSpan130) n6214_0_0t6
private theorem n6214_0_0j7 : SpanFeatureComponent (atomOwner ⟨6214,by decide⟩) 130 (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) (⟨43652935,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6214_0_0v (by simp) n6214_0_0t7
private theorem n6214_0_0j8 : SpanFeatureComponent (atomOwner ⟨6214,by decide⟩) 130 (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) (⟨43652935,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6214_0_0v (by simp) n6214_0_0t8
private theorem n6214_0_0j9 : SpanFeatureComponent (atomOwner ⟨6214,by decide⟩) 130 (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) (⟨43652935,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6214_0_0v (by simp) n6214_0_0t9
private theorem n6214_0_0j4 : SpanFeatureComponent (atomOwner ⟨6214,by decide⟩) 130 (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) (⟨43652935,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6214_valid endpointValue6215_valid endpointPass6214_4
private theorem n6214_0_0j10 : SpanFeatureComponent (atomOwner ⟨6214,by decide⟩) 130 (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) (⟨43652935,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6214_valid endpointValue6215_valid endpointPass6214_10
theorem atomReplay6214 : Numerics.SpanFeatureBounds (atomOwner ⟨6214,by decide⟩) (atomSpan ⟨6214,by decide⟩) (atomLeft ⟨6214,by decide⟩) (atomRight ⟨6214,by decide⟩) := by
  have hs : atomSpan ⟨6214,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6214,by decide⟩ = (⟨3683182247,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6214,by decide⟩ = (⟨43652935,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6214_0_0j0
  · exact n6214_0_0j1
  · exact n6214_0_0j2
  · exact n6214_0_0j3
  · exact n6214_0_0j4
  · exact n6214_0_0j5
  · exact n6214_0_0j6
  · exact n6214_0_0j7
  · exact n6214_0_0j8
  · exact n6214_0_0j9
  · exact n6214_0_0j10
private theorem n6215_0_0j0 : SpanFeatureComponent (atomOwner ⟨6215,by decide⟩) 130 (⟨43652935,67108864,by decide,by decide⟩ : ℚ) (⟨460406339,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6215_0_0v (by simp) n6215_0_0t0
private theorem n6215_0_0j1 : SpanFeatureComponent (atomOwner ⟨6215,by decide⟩) 130 (⟨43652935,67108864,by decide,by decide⟩ : ℚ) (⟨460406339,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6215_0_0v (by simp) n6215_0_0t1
private theorem n6215_0_0j2 : SpanFeatureComponent (atomOwner ⟨6215,by decide⟩) 130 (⟨43652935,67108864,by decide,by decide⟩ : ℚ) (⟨460406339,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6215_0_0v (by simp) n6215_0_0t2
private theorem n6215_0_0j3 : SpanFeatureComponent (atomOwner ⟨6215,by decide⟩) 130 (⟨43652935,67108864,by decide,by decide⟩ : ℚ) (⟨460406339,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6215_0_0v (by simp) n6215_0_0t3
private theorem n6215_0_0j5 : SpanFeatureComponent (atomOwner ⟨6215,by decide⟩) 130 (⟨43652935,67108864,by decide,by decide⟩ : ℚ) (⟨460406339,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6215_0_0v (by simp) n6215_0_0t5
private theorem n6215_0_0j6 : SpanFeatureComponent (atomOwner ⟨6215,by decide⟩) 130 (⟨43652935,67108864,by decide,by decide⟩ : ℚ) (⟨460406339,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6215_0_0v (fun _ => activeSpan130) n6215_0_0t6
private theorem n6215_0_0j7 : SpanFeatureComponent (atomOwner ⟨6215,by decide⟩) 130 (⟨43652935,67108864,by decide,by decide⟩ : ℚ) (⟨460406339,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6215_0_0v (by simp) n6215_0_0t7
private theorem n6215_0_0j8 : SpanFeatureComponent (atomOwner ⟨6215,by decide⟩) 130 (⟨43652935,67108864,by decide,by decide⟩ : ℚ) (⟨460406339,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6215_0_0v (by simp) n6215_0_0t8
private theorem n6215_0_0j9 : SpanFeatureComponent (atomOwner ⟨6215,by decide⟩) 130 (⟨43652935,67108864,by decide,by decide⟩ : ℚ) (⟨460406339,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6215_0_0v (by simp) n6215_0_0t9
private theorem n6215_0_0j4 : SpanFeatureComponent (atomOwner ⟨6215,by decide⟩) 130 (⟨43652935,67108864,by decide,by decide⟩ : ℚ) (⟨460406339,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6215_valid endpointValue6216_valid endpointPass6215_4
private theorem n6215_0_0j10 : SpanFeatureComponent (atomOwner ⟨6215,by decide⟩) 130 (⟨43652935,67108864,by decide,by decide⟩ : ℚ) (⟨460406339,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6215_valid endpointValue6216_valid endpointPass6215_10
theorem atomReplay6215 : Numerics.SpanFeatureBounds (atomOwner ⟨6215,by decide⟩) (atomSpan ⟨6215,by decide⟩) (atomLeft ⟨6215,by decide⟩) (atomRight ⟨6215,by decide⟩) := by
  have hs : atomSpan ⟨6215,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6215,by decide⟩ = (⟨43652935,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6215,by decide⟩ = (⟨460406339,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6215_0_0j0
  · exact n6215_0_0j1
  · exact n6215_0_0j2
  · exact n6215_0_0j3
  · exact n6215_0_0j4
  · exact n6215_0_0j5
  · exact n6215_0_0j6
  · exact n6215_0_0j7
  · exact n6215_0_0j8
  · exact n6215_0_0j9
  · exact n6215_0_0j10
private theorem n6216_0_0j0 : SpanFeatureComponent (atomOwner ⟨6216,by decide⟩) 130 (⟨460406339,707788800,by decide,by decide⟩ : ℚ) (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6216_0_0v (by simp) n6216_0_0t0
private theorem n6216_0_0j1 : SpanFeatureComponent (atomOwner ⟨6216,by decide⟩) 130 (⟨460406339,707788800,by decide,by decide⟩ : ℚ) (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6216_0_0v (by simp) n6216_0_0t1
private theorem n6216_0_0j2 : SpanFeatureComponent (atomOwner ⟨6216,by decide⟩) 130 (⟨460406339,707788800,by decide,by decide⟩ : ℚ) (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6216_0_0v (by simp) n6216_0_0t2
private theorem n6216_0_0j3 : SpanFeatureComponent (atomOwner ⟨6216,by decide⟩) 130 (⟨460406339,707788800,by decide,by decide⟩ : ℚ) (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6216_0_0v (by simp) n6216_0_0t3
private theorem n6216_0_0j5 : SpanFeatureComponent (atomOwner ⟨6216,by decide⟩) 130 (⟨460406339,707788800,by decide,by decide⟩ : ℚ) (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6216_0_0v (by simp) n6216_0_0t5
private theorem n6216_0_0j6 : SpanFeatureComponent (atomOwner ⟨6216,by decide⟩) 130 (⟨460406339,707788800,by decide,by decide⟩ : ℚ) (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6216_0_0v (fun _ => activeSpan130) n6216_0_0t6
private theorem n6216_0_0j7 : SpanFeatureComponent (atomOwner ⟨6216,by decide⟩) 130 (⟨460406339,707788800,by decide,by decide⟩ : ℚ) (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6216_0_0v (by simp) n6216_0_0t7
private theorem n6216_0_0j8 : SpanFeatureComponent (atomOwner ⟨6216,by decide⟩) 130 (⟨460406339,707788800,by decide,by decide⟩ : ℚ) (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6216_0_0v (by simp) n6216_0_0t8
private theorem n6216_0_0j9 : SpanFeatureComponent (atomOwner ⟨6216,by decide⟩) 130 (⟨460406339,707788800,by decide,by decide⟩ : ℚ) (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6216_0_0v (by simp) n6216_0_0t9
private theorem n6216_0_0j4 : SpanFeatureComponent (atomOwner ⟨6216,by decide⟩) 130 (⟨460406339,707788800,by decide,by decide⟩ : ℚ) (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6216_valid endpointValue6217_valid endpointPass6216_4
private theorem n6216_0_0j10 : SpanFeatureComponent (atomOwner ⟨6216,by decide⟩) 130 (⟨460406339,707788800,by decide,by decide⟩ : ℚ) (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6216_valid endpointValue6217_valid endpointPass6216_10
theorem atomReplay6216 : Numerics.SpanFeatureBounds (atomOwner ⟨6216,by decide⟩) (atomSpan ⟨6216,by decide⟩) (atomLeft ⟨6216,by decide⟩) (atomRight ⟨6216,by decide⟩) := by
  have hs : atomSpan ⟨6216,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6216,by decide⟩ = (⟨460406339,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6216,by decide⟩ = (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6216_0_0j0
  · exact n6216_0_0j1
  · exact n6216_0_0j2
  · exact n6216_0_0j3
  · exact n6216_0_0j4
  · exact n6216_0_0j5
  · exact n6216_0_0j6
  · exact n6216_0_0j7
  · exact n6216_0_0j8
  · exact n6216_0_0j9
  · exact n6216_0_0j10
private theorem n6217_0_0j0 : SpanFeatureComponent (atomOwner ⟨6217,by decide⟩) 130 (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) (⟨27283851,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6217_0_0v (by simp) n6217_0_0t0
private theorem n6217_0_0j1 : SpanFeatureComponent (atomOwner ⟨6217,by decide⟩) 130 (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) (⟨27283851,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6217_0_0v (by simp) n6217_0_0t1
private theorem n6217_0_0j2 : SpanFeatureComponent (atomOwner ⟨6217,by decide⟩) 130 (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) (⟨27283851,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6217_0_0v (by simp) n6217_0_0t2
private theorem n6217_0_0j3 : SpanFeatureComponent (atomOwner ⟨6217,by decide⟩) 130 (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) (⟨27283851,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6217_0_0v (by simp) n6217_0_0t3
private theorem n6217_0_0j5 : SpanFeatureComponent (atomOwner ⟨6217,by decide⟩) 130 (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) (⟨27283851,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6217_0_0v (by simp) n6217_0_0t5
private theorem n6217_0_0j6 : SpanFeatureComponent (atomOwner ⟨6217,by decide⟩) 130 (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) (⟨27283851,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6217_0_0v (fun _ => activeSpan130) n6217_0_0t6
private theorem n6217_0_0j7 : SpanFeatureComponent (atomOwner ⟨6217,by decide⟩) 130 (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) (⟨27283851,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6217_0_0v (by simp) n6217_0_0t7
private theorem n6217_0_0j8 : SpanFeatureComponent (atomOwner ⟨6217,by decide⟩) 130 (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) (⟨27283851,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6217_0_0v (by simp) n6217_0_0t8
private theorem n6217_0_0j9 : SpanFeatureComponent (atomOwner ⟨6217,by decide⟩) 130 (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) (⟨27283851,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6217_0_0v (by simp) n6217_0_0t9
private theorem n6217_0_0j4 : SpanFeatureComponent (atomOwner ⟨6217,by decide⟩) 130 (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) (⟨27283851,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6217_valid endpointValue6218_valid endpointPass6217_4
private theorem n6217_0_0j10 : SpanFeatureComponent (atomOwner ⟨6217,by decide⟩) 130 (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) (⟨27283851,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6217_valid endpointValue6218_valid endpointPass6217_10
theorem atomReplay6217 : Numerics.SpanFeatureBounds (atomOwner ⟨6217,by decide⟩) (atomSpan ⟨6217,by decide⟩) (atomLeft ⟨6217,by decide⟩) (atomRight ⟨6217,by decide⟩) := by
  have hs : atomSpan ⟨6217,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6217,by decide⟩ = (⟨29466281683,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6217,by decide⟩ = (⟨27283851,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6217_0_0j0
  · exact n6217_0_0j1
  · exact n6217_0_0j2
  · exact n6217_0_0j3
  · exact n6217_0_0j4
  · exact n6217_0_0j5
  · exact n6217_0_0j6
  · exact n6217_0_0j7
  · exact n6217_0_0j8
  · exact n6217_0_0j9
  · exact n6217_0_0j10
private theorem n6218_0_0j0 : SpanFeatureComponent (atomOwner ⟨6218,by decide⟩) 130 (⟨27283851,41943040,by decide,by decide⟩ : ℚ) (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6218_0_0v (by simp) n6218_0_0t0
private theorem n6218_0_0j1 : SpanFeatureComponent (atomOwner ⟨6218,by decide⟩) 130 (⟨27283851,41943040,by decide,by decide⟩ : ℚ) (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6218_0_0v (by simp) n6218_0_0t1
private theorem n6218_0_0j2 : SpanFeatureComponent (atomOwner ⟨6218,by decide⟩) 130 (⟨27283851,41943040,by decide,by decide⟩ : ℚ) (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6218_0_0v (by simp) n6218_0_0t2
private theorem n6218_0_0j3 : SpanFeatureComponent (atomOwner ⟨6218,by decide⟩) 130 (⟨27283851,41943040,by decide,by decide⟩ : ℚ) (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6218_0_0v (by simp) n6218_0_0t3
private theorem n6218_0_0j5 : SpanFeatureComponent (atomOwner ⟨6218,by decide⟩) 130 (⟨27283851,41943040,by decide,by decide⟩ : ℚ) (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6218_0_0v (by simp) n6218_0_0t5
private theorem n6218_0_0j6 : SpanFeatureComponent (atomOwner ⟨6218,by decide⟩) 130 (⟨27283851,41943040,by decide,by decide⟩ : ℚ) (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6218_0_0v (fun _ => activeSpan130) n6218_0_0t6
private theorem n6218_0_0j7 : SpanFeatureComponent (atomOwner ⟨6218,by decide⟩) 130 (⟨27283851,41943040,by decide,by decide⟩ : ℚ) (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6218_0_0v (by simp) n6218_0_0t7
private theorem n6218_0_0j8 : SpanFeatureComponent (atomOwner ⟨6218,by decide⟩) 130 (⟨27283851,41943040,by decide,by decide⟩ : ℚ) (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6218_0_0v (by simp) n6218_0_0t8
private theorem n6218_0_0j9 : SpanFeatureComponent (atomOwner ⟨6218,by decide⟩) 130 (⟨27283851,41943040,by decide,by decide⟩ : ℚ) (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6218_0_0v (by simp) n6218_0_0t9
private theorem n6218_0_0j4 : SpanFeatureComponent (atomOwner ⟨6218,by decide⟩) 130 (⟨27283851,41943040,by decide,by decide⟩ : ℚ) (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6218_valid endpointValue6219_valid endpointPass6218_4
private theorem n6218_0_0j10 : SpanFeatureComponent (atomOwner ⟨6218,by decide⟩) 130 (⟨27283851,41943040,by decide,by decide⟩ : ℚ) (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6218_valid endpointValue6219_valid endpointPass6218_10
theorem atomReplay6218 : Numerics.SpanFeatureBounds (atomOwner ⟨6218,by decide⟩) (atomSpan ⟨6218,by decide⟩) (atomLeft ⟨6218,by decide⟩) (atomRight ⟨6218,by decide⟩) := by
  have hs : atomSpan ⟨6218,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6218,by decide⟩ = (⟨27283851,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6218,by decide⟩ = (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6218_0_0j0
  · exact n6218_0_0j1
  · exact n6218_0_0j2
  · exact n6218_0_0j3
  · exact n6218_0_0j4
  · exact n6218_0_0j5
  · exact n6218_0_0j6
  · exact n6218_0_0j7
  · exact n6218_0_0j8
  · exact n6218_0_0j9
  · exact n6218_0_0j10
private theorem n6219_0_0j0 : SpanFeatureComponent (atomOwner ⟨6219,by decide⟩) 130 (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) (⟨11510593,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6219_0_0v (by simp) n6219_0_0t0
private theorem n6219_0_0j1 : SpanFeatureComponent (atomOwner ⟨6219,by decide⟩) 130 (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) (⟨11510593,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6219_0_0v (by simp) n6219_0_0t1
private theorem n6219_0_0j2 : SpanFeatureComponent (atomOwner ⟨6219,by decide⟩) 130 (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) (⟨11510593,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6219_0_0v (by simp) n6219_0_0t2
private theorem n6219_0_0j3 : SpanFeatureComponent (atomOwner ⟨6219,by decide⟩) 130 (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) (⟨11510593,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6219_0_0v (by simp) n6219_0_0t3
private theorem n6219_0_0j5 : SpanFeatureComponent (atomOwner ⟨6219,by decide⟩) 130 (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) (⟨11510593,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6219_0_0v (by simp) n6219_0_0t5
private theorem n6219_0_0j6 : SpanFeatureComponent (atomOwner ⟨6219,by decide⟩) 130 (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) (⟨11510593,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6219_0_0v (fun _ => activeSpan130) n6219_0_0t6
private theorem n6219_0_0j7 : SpanFeatureComponent (atomOwner ⟨6219,by decide⟩) 130 (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) (⟨11510593,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6219_0_0v (by simp) n6219_0_0t7
private theorem n6219_0_0j8 : SpanFeatureComponent (atomOwner ⟨6219,by decide⟩) 130 (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) (⟨11510593,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6219_0_0v (by simp) n6219_0_0t8
private theorem n6219_0_0j9 : SpanFeatureComponent (atomOwner ⟨6219,by decide⟩) 130 (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) (⟨11510593,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6219_0_0v (by simp) n6219_0_0t9
private theorem n6219_0_0j4 : SpanFeatureComponent (atomOwner ⟨6219,by decide⟩) 130 (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) (⟨11510593,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6219_valid endpointValue6220_valid endpointPass6219_4
private theorem n6219_0_0j10 : SpanFeatureComponent (atomOwner ⟨6219,by decide⟩) 130 (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) (⟨11510593,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6219_valid endpointValue6220_valid endpointPass6219_10
theorem atomReplay6219 : Numerics.SpanFeatureBounds (atomOwner ⟨6219,by decide⟩) (atomSpan ⟨6219,by decide⟩) (atomLeft ⟨6219,by decide⟩) (atomRight ⟨6219,by decide⟩) := by
  have hs : atomSpan ⟨6219,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6219,by decide⟩ = (⟨29466837881,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6219,by decide⟩ = (⟨11510593,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6219_0_0j0
  · exact n6219_0_0j1
  · exact n6219_0_0j2
  · exact n6219_0_0j3
  · exact n6219_0_0j4
  · exact n6219_0_0j5
  · exact n6219_0_0j6
  · exact n6219_0_0j7
  · exact n6219_0_0j8
  · exact n6219_0_0j9
  · exact n6219_0_0j10
private theorem n6220_0_0j0 : SpanFeatureComponent (atomOwner ⟨6220,by decide⟩) 130 (⟨11510593,17694720,by decide,by decide⟩ : ℚ) (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6220_0_0v (by simp) n6220_0_0t0
private theorem n6220_0_0j1 : SpanFeatureComponent (atomOwner ⟨6220,by decide⟩) 130 (⟨11510593,17694720,by decide,by decide⟩ : ℚ) (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6220_0_0v (by simp) n6220_0_0t1
private theorem n6220_0_0j2 : SpanFeatureComponent (atomOwner ⟨6220,by decide⟩) 130 (⟨11510593,17694720,by decide,by decide⟩ : ℚ) (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6220_0_0v (by simp) n6220_0_0t2
private theorem n6220_0_0j3 : SpanFeatureComponent (atomOwner ⟨6220,by decide⟩) 130 (⟨11510593,17694720,by decide,by decide⟩ : ℚ) (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6220_0_0v (by simp) n6220_0_0t3
private theorem n6220_0_0j5 : SpanFeatureComponent (atomOwner ⟨6220,by decide⟩) 130 (⟨11510593,17694720,by decide,by decide⟩ : ℚ) (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6220_0_0v (by simp) n6220_0_0t5
private theorem n6220_0_0j6 : SpanFeatureComponent (atomOwner ⟨6220,by decide⟩) 130 (⟨11510593,17694720,by decide,by decide⟩ : ℚ) (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6220_0_0v (fun _ => activeSpan130) n6220_0_0t6
private theorem n6220_0_0j7 : SpanFeatureComponent (atomOwner ⟨6220,by decide⟩) 130 (⟨11510593,17694720,by decide,by decide⟩ : ℚ) (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6220_0_0v (by simp) n6220_0_0t7
private theorem n6220_0_0j8 : SpanFeatureComponent (atomOwner ⟨6220,by decide⟩) 130 (⟨11510593,17694720,by decide,by decide⟩ : ℚ) (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6220_0_0v (by simp) n6220_0_0t8
private theorem n6220_0_0j9 : SpanFeatureComponent (atomOwner ⟨6220,by decide⟩) 130 (⟨11510593,17694720,by decide,by decide⟩ : ℚ) (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6220_0_0v (by simp) n6220_0_0t9
private theorem n6220_0_0j4 : SpanFeatureComponent (atomOwner ⟨6220,by decide⟩) 130 (⟨11510593,17694720,by decide,by decide⟩ : ℚ) (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6220_valid endpointValue6221_valid endpointPass6220_4
private theorem n6220_0_0j10 : SpanFeatureComponent (atomOwner ⟨6220,by decide⟩) 130 (⟨11510593,17694720,by decide,by decide⟩ : ℚ) (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6220_valid endpointValue6221_valid endpointPass6220_10
theorem atomReplay6220 : Numerics.SpanFeatureBounds (atomOwner ⟨6220,by decide⟩) (atomSpan ⟨6220,by decide⟩) (atomLeft ⟨6220,by decide⟩) (atomRight ⟨6220,by decide⟩) := by
  have hs : atomSpan ⟨6220,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6220,by decide⟩ = (⟨11510593,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6220,by decide⟩ = (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6220_0_0j0
  · exact n6220_0_0j1
  · exact n6220_0_0j2
  · exact n6220_0_0j3
  · exact n6220_0_0j4
  · exact n6220_0_0j5
  · exact n6220_0_0j6
  · exact n6220_0_0j7
  · exact n6220_0_0j8
  · exact n6220_0_0j9
  · exact n6220_0_0j10
private theorem n6221_0_0j0 : SpanFeatureComponent (atomOwner ⟨6221,by decide⟩) 130 (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6221_0_0v (by simp) n6221_0_0t0
private theorem n6221_0_0j1 : SpanFeatureComponent (atomOwner ⟨6221,by decide⟩) 130 (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6221_0_0v (by simp) n6221_0_0t1
private theorem n6221_0_0j2 : SpanFeatureComponent (atomOwner ⟨6221,by decide⟩) 130 (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6221_0_0v (by simp) n6221_0_0t2
private theorem n6221_0_0j3 : SpanFeatureComponent (atomOwner ⟨6221,by decide⟩) 130 (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6221_0_0v (by simp) n6221_0_0t3
private theorem n6221_0_0j5 : SpanFeatureComponent (atomOwner ⟨6221,by decide⟩) 130 (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6221_0_0v (by simp) n6221_0_0t5
private theorem n6221_0_0j6 : SpanFeatureComponent (atomOwner ⟨6221,by decide⟩) 130 (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6221_0_0v (fun _ => activeSpan130) n6221_0_0t6
private theorem n6221_0_0j7 : SpanFeatureComponent (atomOwner ⟨6221,by decide⟩) 130 (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6221_0_0v (by simp) n6221_0_0t7
private theorem n6221_0_0j8 : SpanFeatureComponent (atomOwner ⟨6221,by decide⟩) 130 (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6221_0_0v (by simp) n6221_0_0t8
private theorem n6221_0_0j9 : SpanFeatureComponent (atomOwner ⟨6221,by decide⟩) 130 (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6221_0_0v (by simp) n6221_0_0t9
private theorem n6221_0_0j4 : SpanFeatureComponent (atomOwner ⟨6221,by decide⟩) 130 (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6221_valid endpointValue6222_valid endpointPass6221_4
private theorem n6221_0_0j10 : SpanFeatureComponent (atomOwner ⟨6221,by decide⟩) 130 (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6221_valid endpointValue6222_valid endpointPass6221_10
theorem atomReplay6221 : Numerics.SpanFeatureBounds (atomOwner ⟨6221,by decide⟩) (atomSpan ⟨6221,by decide⟩) (atomLeft ⟨6221,by decide⟩) (atomRight ⟨6221,by decide⟩) := by
  have hs : atomSpan ⟨6221,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6221,by decide⟩ = (⟨1091385173,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6221,by decide⟩ = (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6221_0_0j0
  · exact n6221_0_0j1
  · exact n6221_0_0j2
  · exact n6221_0_0j3
  · exact n6221_0_0j4
  · exact n6221_0_0j5
  · exact n6221_0_0j6
  · exact n6221_0_0j7
  · exact n6221_0_0j8
  · exact n6221_0_0j9
  · exact n6221_0_0j10
private theorem n6222_0_0j0 : SpanFeatureComponent (atomOwner ⟨6222,by decide⟩) 130 (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6222_0_0v (by simp) n6222_0_0t0
private theorem n6222_0_0j1 : SpanFeatureComponent (atomOwner ⟨6222,by decide⟩) 130 (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6222_0_0v (by simp) n6222_0_0t1
private theorem n6222_0_0j2 : SpanFeatureComponent (atomOwner ⟨6222,by decide⟩) 130 (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6222_0_0v (by simp) n6222_0_0t2
private theorem n6222_0_0j3 : SpanFeatureComponent (atomOwner ⟨6222,by decide⟩) 130 (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6222_0_0v (by simp) n6222_0_0t3
private theorem n6222_0_0j5 : SpanFeatureComponent (atomOwner ⟨6222,by decide⟩) 130 (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6222_0_0v (by simp) n6222_0_0t5
private theorem n6222_0_0j6 : SpanFeatureComponent (atomOwner ⟨6222,by decide⟩) 130 (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6222_0_0v (fun _ => activeSpan130) n6222_0_0t6
private theorem n6222_0_0j7 : SpanFeatureComponent (atomOwner ⟨6222,by decide⟩) 130 (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6222_0_0v (by simp) n6222_0_0t7
private theorem n6222_0_0j8 : SpanFeatureComponent (atomOwner ⟨6222,by decide⟩) 130 (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6222_0_0v (by simp) n6222_0_0t8
private theorem n6222_0_0j9 : SpanFeatureComponent (atomOwner ⟨6222,by decide⟩) 130 (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6222_0_0v (by simp) n6222_0_0t9
private theorem n6222_0_0j4 : SpanFeatureComponent (atomOwner ⟨6222,by decide⟩) 130 (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6222_valid endpointValue6223_valid endpointPass6222_4
private theorem n6222_0_0j10 : SpanFeatureComponent (atomOwner ⟨6222,by decide⟩) 130 (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6222_valid endpointValue6223_valid endpointPass6222_10
theorem atomReplay6222 : Numerics.SpanFeatureBounds (atomOwner ⟨6222,by decide⟩) (atomSpan ⟨6222,by decide⟩) (atomLeft ⟨6222,by decide⟩) (atomRight ⟨6222,by decide⟩) := by
  have hs : atomSpan ⟨6222,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6222,by decide⟩ = (⟨3683460331,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6222,by decide⟩ = (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6222_0_0j0
  · exact n6222_0_0j1
  · exact n6222_0_0j2
  · exact n6222_0_0j3
  · exact n6222_0_0j4
  · exact n6222_0_0j5
  · exact n6222_0_0j6
  · exact n6222_0_0j7
  · exact n6222_0_0j8
  · exact n6222_0_0j9
  · exact n6222_0_0j10
private theorem n6223_0_0j0 : SpanFeatureComponent (atomOwner ⟨6223,by decide⟩) 130 (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) (⟨17053387,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6223_0_0v (by simp) n6223_0_0t0
private theorem n6223_0_0j1 : SpanFeatureComponent (atomOwner ⟨6223,by decide⟩) 130 (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) (⟨17053387,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6223_0_0v (by simp) n6223_0_0t1
private theorem n6223_0_0j2 : SpanFeatureComponent (atomOwner ⟨6223,by decide⟩) 130 (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) (⟨17053387,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6223_0_0v (by simp) n6223_0_0t2
private theorem n6223_0_0j3 : SpanFeatureComponent (atomOwner ⟨6223,by decide⟩) 130 (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) (⟨17053387,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6223_0_0v (by simp) n6223_0_0t3
private theorem n6223_0_0j5 : SpanFeatureComponent (atomOwner ⟨6223,by decide⟩) 130 (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) (⟨17053387,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6223_0_0v (by simp) n6223_0_0t5
private theorem n6223_0_0j6 : SpanFeatureComponent (atomOwner ⟨6223,by decide⟩) 130 (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) (⟨17053387,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6223_0_0v (fun _ => activeSpan130) n6223_0_0t6
private theorem n6223_0_0j7 : SpanFeatureComponent (atomOwner ⟨6223,by decide⟩) 130 (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) (⟨17053387,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6223_0_0v (by simp) n6223_0_0t7
private theorem n6223_0_0j8 : SpanFeatureComponent (atomOwner ⟨6223,by decide⟩) 130 (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) (⟨17053387,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6223_0_0v (by simp) n6223_0_0t8
private theorem n6223_0_0j9 : SpanFeatureComponent (atomOwner ⟨6223,by decide⟩) 130 (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) (⟨17053387,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6223_0_0v (by simp) n6223_0_0t9
private theorem n6223_0_0j4 : SpanFeatureComponent (atomOwner ⟨6223,by decide⟩) 130 (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) (⟨17053387,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6223_valid endpointValue6224_valid endpointPass6223_4
private theorem n6223_0_0j10 : SpanFeatureComponent (atomOwner ⟨6223,by decide⟩) 130 (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) (⟨17053387,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6223_valid endpointValue6224_valid endpointPass6223_10
theorem atomReplay6223 : Numerics.SpanFeatureBounds (atomOwner ⟨6223,by decide⟩) (atomSpan ⟨6223,by decide⟩) (atomLeft ⟨6223,by decide⟩) (atomRight ⟨6223,by decide⟩) := by
  have hs : atomSpan ⟨6223,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6223,by decide⟩ = (⟨5893593401,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6223,by decide⟩ = (⟨17053387,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6223_0_0j0
  · exact n6223_0_0j1
  · exact n6223_0_0j2
  · exact n6223_0_0j3
  · exact n6223_0_0j4
  · exact n6223_0_0j5
  · exact n6223_0_0j6
  · exact n6223_0_0j7
  · exact n6223_0_0j8
  · exact n6223_0_0j9
  · exact n6223_0_0j10
private theorem n6224_0_0j0 : SpanFeatureComponent (atomOwner ⟨6224,by decide⟩) 130 (⟨17053387,26214400,by decide,by decide⟩ : ℚ) (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6224_0_0v (by simp) n6224_0_0t0
private theorem n6224_0_0j1 : SpanFeatureComponent (atomOwner ⟨6224,by decide⟩) 130 (⟨17053387,26214400,by decide,by decide⟩ : ℚ) (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6224_0_0v (by simp) n6224_0_0t1
private theorem n6224_0_0j2 : SpanFeatureComponent (atomOwner ⟨6224,by decide⟩) 130 (⟨17053387,26214400,by decide,by decide⟩ : ℚ) (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6224_0_0v (by simp) n6224_0_0t2
private theorem n6224_0_0j3 : SpanFeatureComponent (atomOwner ⟨6224,by decide⟩) 130 (⟨17053387,26214400,by decide,by decide⟩ : ℚ) (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6224_0_0v (by simp) n6224_0_0t3
private theorem n6224_0_0j5 : SpanFeatureComponent (atomOwner ⟨6224,by decide⟩) 130 (⟨17053387,26214400,by decide,by decide⟩ : ℚ) (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6224_0_0v (by simp) n6224_0_0t5
private theorem n6224_0_0j6 : SpanFeatureComponent (atomOwner ⟨6224,by decide⟩) 130 (⟨17053387,26214400,by decide,by decide⟩ : ℚ) (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6224_0_0v (fun _ => activeSpan130) n6224_0_0t6
private theorem n6224_0_0j7 : SpanFeatureComponent (atomOwner ⟨6224,by decide⟩) 130 (⟨17053387,26214400,by decide,by decide⟩ : ℚ) (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6224_0_0v (by simp) n6224_0_0t7
private theorem n6224_0_0j8 : SpanFeatureComponent (atomOwner ⟨6224,by decide⟩) 130 (⟨17053387,26214400,by decide,by decide⟩ : ℚ) (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6224_0_0v (by simp) n6224_0_0t8
private theorem n6224_0_0j9 : SpanFeatureComponent (atomOwner ⟨6224,by decide⟩) 130 (⟨17053387,26214400,by decide,by decide⟩ : ℚ) (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6224_0_0v (by simp) n6224_0_0t9
private theorem n6224_0_0j4 : SpanFeatureComponent (atomOwner ⟨6224,by decide⟩) 130 (⟨17053387,26214400,by decide,by decide⟩ : ℚ) (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6224_valid endpointValue6225_valid endpointPass6224_4
private theorem n6224_0_0j10 : SpanFeatureComponent (atomOwner ⟨6224,by decide⟩) 130 (⟨17053387,26214400,by decide,by decide⟩ : ℚ) (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6224_valid endpointValue6225_valid endpointPass6224_10
theorem atomReplay6224 : Numerics.SpanFeatureBounds (atomOwner ⟨6224,by decide⟩) (atomSpan ⟨6224,by decide⟩) (atomLeft ⟨6224,by decide⟩) (atomRight ⟨6224,by decide⟩) := by
  have hs : atomSpan ⟨6224,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6224,by decide⟩ = (⟨17053387,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6224,by decide⟩ = (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6224_0_0j0
  · exact n6224_0_0j1
  · exact n6224_0_0j2
  · exact n6224_0_0j3
  · exact n6224_0_0j4
  · exact n6224_0_0j5
  · exact n6224_0_0j6
  · exact n6224_0_0j7
  · exact n6224_0_0j8
  · exact n6224_0_0j9
  · exact n6224_0_0j10
private theorem n6225_0_0j0 : SpanFeatureComponent (atomOwner ⟨6225,by decide⟩) 130 (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6225_0_0v (by simp) n6225_0_0t0
private theorem n6225_0_0j1 : SpanFeatureComponent (atomOwner ⟨6225,by decide⟩) 130 (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6225_0_0v (by simp) n6225_0_0t1
private theorem n6225_0_0j2 : SpanFeatureComponent (atomOwner ⟨6225,by decide⟩) 130 (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6225_0_0v (by simp) n6225_0_0t2
private theorem n6225_0_0j3 : SpanFeatureComponent (atomOwner ⟨6225,by decide⟩) 130 (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6225_0_0v (by simp) n6225_0_0t3
private theorem n6225_0_0j5 : SpanFeatureComponent (atomOwner ⟨6225,by decide⟩) 130 (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6225_0_0v (by simp) n6225_0_0t5
private theorem n6225_0_0j6 : SpanFeatureComponent (atomOwner ⟨6225,by decide⟩) 130 (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6225_0_0v (fun _ => activeSpan130) n6225_0_0t6
private theorem n6225_0_0j7 : SpanFeatureComponent (atomOwner ⟨6225,by decide⟩) 130 (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6225_0_0v (by simp) n6225_0_0t7
private theorem n6225_0_0j8 : SpanFeatureComponent (atomOwner ⟨6225,by decide⟩) 130 (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6225_0_0v (by simp) n6225_0_0t8
private theorem n6225_0_0j9 : SpanFeatureComponent (atomOwner ⟨6225,by decide⟩) 130 (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6225_0_0v (by simp) n6225_0_0t9
private theorem n6225_0_0j4 : SpanFeatureComponent (atomOwner ⟨6225,by decide⟩) 130 (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6225_valid endpointValue6226_valid endpointPass6225_4
private theorem n6225_0_0j10 : SpanFeatureComponent (atomOwner ⟨6225,by decide⟩) 130 (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6225_valid endpointValue6226_valid endpointPass6225_10
theorem atomReplay6225 : Numerics.SpanFeatureBounds (atomOwner ⟨6225,by decide⟩) (atomSpan ⟨6225,by decide⟩) (atomLeft ⟨6225,by decide⟩) (atomRight ⟨6225,by decide⟩) := by
  have hs : atomSpan ⟨6225,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6225,by decide⟩ = (⟨5893707967,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6225,by decide⟩ = (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6225_0_0j0
  · exact n6225_0_0j1
  · exact n6225_0_0j2
  · exact n6225_0_0j3
  · exact n6225_0_0j4
  · exact n6225_0_0j5
  · exact n6225_0_0j6
  · exact n6225_0_0j7
  · exact n6225_0_0j8
  · exact n6225_0_0j9
  · exact n6225_0_0j10
private theorem n6226_0_0j0 : SpanFeatureComponent (atomOwner ⟨6226,by decide⟩) 130 (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6226_0_0v (by simp) n6226_0_0t0
private theorem n6226_0_0j1 : SpanFeatureComponent (atomOwner ⟨6226,by decide⟩) 130 (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6226_0_0v (by simp) n6226_0_0t1
private theorem n6226_0_0j2 : SpanFeatureComponent (atomOwner ⟨6226,by decide⟩) 130 (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6226_0_0v (by simp) n6226_0_0t2
private theorem n6226_0_0j3 : SpanFeatureComponent (atomOwner ⟨6226,by decide⟩) 130 (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6226_0_0v (by simp) n6226_0_0t3
private theorem n6226_0_0j5 : SpanFeatureComponent (atomOwner ⟨6226,by decide⟩) 130 (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6226_0_0v (by simp) n6226_0_0t5
private theorem n6226_0_0j6 : SpanFeatureComponent (atomOwner ⟨6226,by decide⟩) 130 (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6226_0_0v (fun _ => activeSpan130) n6226_0_0t6
private theorem n6226_0_0j7 : SpanFeatureComponent (atomOwner ⟨6226,by decide⟩) 130 (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6226_0_0v (by simp) n6226_0_0t7
private theorem n6226_0_0j8 : SpanFeatureComponent (atomOwner ⟨6226,by decide⟩) 130 (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6226_0_0v (by simp) n6226_0_0t8
private theorem n6226_0_0j9 : SpanFeatureComponent (atomOwner ⟨6226,by decide⟩) 130 (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6226_0_0v (by simp) n6226_0_0t9
private theorem n6226_0_0j4 : SpanFeatureComponent (atomOwner ⟨6226,by decide⟩) 130 (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6226_valid endpointValue6227_valid endpointPass6226_4
private theorem n6226_0_0j10 : SpanFeatureComponent (atomOwner ⟨6226,by decide⟩) 130 (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6226_valid endpointValue6227_valid endpointPass6226_10
theorem atomReplay6226 : Numerics.SpanFeatureBounds (atomOwner ⟨6226,by decide⟩) (atomSpan ⟨6226,by decide⟩) (atomLeft ⟨6226,by decide⟩) (atomRight ⟨6226,by decide⟩) := by
  have hs : atomSpan ⟨6226,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6226,by decide⟩ = (⟨3683603537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6226,by decide⟩ = (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6226_0_0j0
  · exact n6226_0_0j1
  · exact n6226_0_0j2
  · exact n6226_0_0j3
  · exact n6226_0_0j4
  · exact n6226_0_0j5
  · exact n6226_0_0j6
  · exact n6226_0_0j7
  · exact n6226_0_0j8
  · exact n6226_0_0j9
  · exact n6226_0_0j10
private theorem n6227_0_0j0 : SpanFeatureComponent (atomOwner ⟨6227,by decide⟩) 130 (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6227_0_0v (by simp) n6227_0_0t0
private theorem n6227_0_0j1 : SpanFeatureComponent (atomOwner ⟨6227,by decide⟩) 130 (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6227_0_0v (by simp) n6227_0_0t1
private theorem n6227_0_0j2 : SpanFeatureComponent (atomOwner ⟨6227,by decide⟩) 130 (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6227_0_0v (by simp) n6227_0_0t2
private theorem n6227_0_0j3 : SpanFeatureComponent (atomOwner ⟨6227,by decide⟩) 130 (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6227_0_0v (by simp) n6227_0_0t3
private theorem n6227_0_0j5 : SpanFeatureComponent (atomOwner ⟨6227,by decide⟩) 130 (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6227_0_0v (by simp) n6227_0_0t5
private theorem n6227_0_0j6 : SpanFeatureComponent (atomOwner ⟨6227,by decide⟩) 130 (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6227_0_0v (fun _ => activeSpan130) n6227_0_0t6
private theorem n6227_0_0j7 : SpanFeatureComponent (atomOwner ⟨6227,by decide⟩) 130 (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6227_0_0v (by simp) n6227_0_0t7
private theorem n6227_0_0j8 : SpanFeatureComponent (atomOwner ⟨6227,by decide⟩) 130 (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6227_0_0v (by simp) n6227_0_0t8
private theorem n6227_0_0j9 : SpanFeatureComponent (atomOwner ⟨6227,by decide⟩) 130 (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6227_0_0v (by simp) n6227_0_0t9
private theorem n6227_0_0j4 : SpanFeatureComponent (atomOwner ⟨6227,by decide⟩) 130 (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6227_valid endpointValue6228_valid endpointPass6227_4
private theorem n6227_0_0j10 : SpanFeatureComponent (atomOwner ⟨6227,by decide⟩) 130 (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) (⟨179867,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6227_valid endpointValue6228_valid endpointPass6227_10
theorem atomReplay6227 : Numerics.SpanFeatureBounds (atomOwner ⟨6227,by decide⟩) (atomSpan ⟨6227,by decide⟩) (atomLeft ⟨6227,by decide⟩) (atomRight ⟨6227,by decide⟩) := by
  have hs : atomSpan ⟨6227,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6227,by decide⟩ = (⟨1091448819,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6227,by decide⟩ = (⟨179867,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6227_0_0j0
  · exact n6227_0_0j1
  · exact n6227_0_0j2
  · exact n6227_0_0j3
  · exact n6227_0_0j4
  · exact n6227_0_0j5
  · exact n6227_0_0j6
  · exact n6227_0_0j7
  · exact n6227_0_0j8
  · exact n6227_0_0j9
  · exact n6227_0_0j10
private theorem n6228_0_0j0 : SpanFeatureComponent (atomOwner ⟨6228,by decide⟩) 130 (⟨179867,276480,by decide,by decide⟩ : ℚ) (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6228_0_0v (by simp) n6228_0_0t0
private theorem n6228_0_0j1 : SpanFeatureComponent (atomOwner ⟨6228,by decide⟩) 130 (⟨179867,276480,by decide,by decide⟩ : ℚ) (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6228_0_0v (by simp) n6228_0_0t1
private theorem n6228_0_0j2 : SpanFeatureComponent (atomOwner ⟨6228,by decide⟩) 130 (⟨179867,276480,by decide,by decide⟩ : ℚ) (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6228_0_0v (by simp) n6228_0_0t2
private theorem n6228_0_0j3 : SpanFeatureComponent (atomOwner ⟨6228,by decide⟩) 130 (⟨179867,276480,by decide,by decide⟩ : ℚ) (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6228_0_0v (by simp) n6228_0_0t3
private theorem n6228_0_0j5 : SpanFeatureComponent (atomOwner ⟨6228,by decide⟩) 130 (⟨179867,276480,by decide,by decide⟩ : ℚ) (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6228_0_0v (by simp) n6228_0_0t5
private theorem n6228_0_0j6 : SpanFeatureComponent (atomOwner ⟨6228,by decide⟩) 130 (⟨179867,276480,by decide,by decide⟩ : ℚ) (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6228_0_0v (fun _ => activeSpan130) n6228_0_0t6
private theorem n6228_0_0j7 : SpanFeatureComponent (atomOwner ⟨6228,by decide⟩) 130 (⟨179867,276480,by decide,by decide⟩ : ℚ) (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6228_0_0v (by simp) n6228_0_0t7
private theorem n6228_0_0j8 : SpanFeatureComponent (atomOwner ⟨6228,by decide⟩) 130 (⟨179867,276480,by decide,by decide⟩ : ℚ) (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6228_0_0v (by simp) n6228_0_0t8
private theorem n6228_0_0j9 : SpanFeatureComponent (atomOwner ⟨6228,by decide⟩) 130 (⟨179867,276480,by decide,by decide⟩ : ℚ) (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6228_0_0v (by simp) n6228_0_0t9
private theorem n6228_0_0j4 : SpanFeatureComponent (atomOwner ⟨6228,by decide⟩) 130 (⟨179867,276480,by decide,by decide⟩ : ℚ) (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6228_valid endpointValue6229_valid endpointPass6228_4
private theorem n6228_0_0j10 : SpanFeatureComponent (atomOwner ⟨6228,by decide⟩) 130 (⟨179867,276480,by decide,by decide⟩ : ℚ) (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6228_valid endpointValue6229_valid endpointPass6228_10
theorem atomReplay6228 : Numerics.SpanFeatureBounds (atomOwner ⟨6228,by decide⟩) (atomSpan ⟨6228,by decide⟩) (atomLeft ⟨6228,by decide⟩) (atomRight ⟨6228,by decide⟩) := by
  have hs : atomSpan ⟨6228,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6228,by decide⟩ = (⟨179867,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6228,by decide⟩ = (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6228_0_0j0
  · exact n6228_0_0j1
  · exact n6228_0_0j2
  · exact n6228_0_0j3
  · exact n6228_0_0j4
  · exact n6228_0_0j5
  · exact n6228_0_0j6
  · exact n6228_0_0j7
  · exact n6228_0_0j8
  · exact n6228_0_0j9
  · exact n6228_0_0j10
private theorem n6229_0_0j0 : SpanFeatureComponent (atomOwner ⟨6229,by decide⟩) 130 (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) (⟨27287033,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6229_0_0v (by simp) n6229_0_0t0
private theorem n6229_0_0j1 : SpanFeatureComponent (atomOwner ⟨6229,by decide⟩) 130 (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) (⟨27287033,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6229_0_0v (by simp) n6229_0_0t1
private theorem n6229_0_0j2 : SpanFeatureComponent (atomOwner ⟨6229,by decide⟩) 130 (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) (⟨27287033,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6229_0_0v (by simp) n6229_0_0t2
private theorem n6229_0_0j3 : SpanFeatureComponent (atomOwner ⟨6229,by decide⟩) 130 (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) (⟨27287033,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6229_0_0v (by simp) n6229_0_0t3
private theorem n6229_0_0j5 : SpanFeatureComponent (atomOwner ⟨6229,by decide⟩) 130 (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) (⟨27287033,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6229_0_0v (by simp) n6229_0_0t5
private theorem n6229_0_0j6 : SpanFeatureComponent (atomOwner ⟨6229,by decide⟩) 130 (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) (⟨27287033,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6229_0_0v (fun _ => activeSpan130) n6229_0_0t6
private theorem n6229_0_0j7 : SpanFeatureComponent (atomOwner ⟨6229,by decide⟩) 130 (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) (⟨27287033,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6229_0_0v (by simp) n6229_0_0t7
private theorem n6229_0_0j8 : SpanFeatureComponent (atomOwner ⟨6229,by decide⟩) 130 (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) (⟨27287033,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6229_0_0v (by simp) n6229_0_0t8
private theorem n6229_0_0j9 : SpanFeatureComponent (atomOwner ⟨6229,by decide⟩) 130 (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) (⟨27287033,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6229_0_0v (by simp) n6229_0_0t9
private theorem n6229_0_0j4 : SpanFeatureComponent (atomOwner ⟨6229,by decide⟩) 130 (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) (⟨27287033,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6229_valid endpointValue6230_valid endpointPass6229_4
private theorem n6229_0_0j10 : SpanFeatureComponent (atomOwner ⟨6229,by decide⟩) 130 (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) (⟨27287033,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6229_valid endpointValue6230_valid endpointPass6229_10
theorem atomReplay6229 : Numerics.SpanFeatureBounds (atomOwner ⟨6229,by decide⟩) (atomSpan ⟨6229,by decide⟩) (atomLeft ⟨6229,by decide⟩) (atomRight ⟨6229,by decide⟩) := by
  have hs : atomSpan ⟨6229,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6229,by decide⟩ = (⟨29469701791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6229,by decide⟩ = (⟨27287033,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6229_0_0j0
  · exact n6229_0_0j1
  · exact n6229_0_0j2
  · exact n6229_0_0j3
  · exact n6229_0_0j4
  · exact n6229_0_0j5
  · exact n6229_0_0j6
  · exact n6229_0_0j7
  · exact n6229_0_0j8
  · exact n6229_0_0j9
  · exact n6229_0_0j10
private theorem n6230_0_0j0 : SpanFeatureComponent (atomOwner ⟨6230,by decide⟩) 130 (⟨27287033,41943040,by decide,by decide⟩ : ℚ) (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6230_0_0v (by simp) n6230_0_0t0
private theorem n6230_0_0j1 : SpanFeatureComponent (atomOwner ⟨6230,by decide⟩) 130 (⟨27287033,41943040,by decide,by decide⟩ : ℚ) (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6230_0_0v (by simp) n6230_0_0t1
private theorem n6230_0_0j2 : SpanFeatureComponent (atomOwner ⟨6230,by decide⟩) 130 (⟨27287033,41943040,by decide,by decide⟩ : ℚ) (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6230_0_0v (by simp) n6230_0_0t2
private theorem n6230_0_0j3 : SpanFeatureComponent (atomOwner ⟨6230,by decide⟩) 130 (⟨27287033,41943040,by decide,by decide⟩ : ℚ) (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6230_0_0v (by simp) n6230_0_0t3
private theorem n6230_0_0j5 : SpanFeatureComponent (atomOwner ⟨6230,by decide⟩) 130 (⟨27287033,41943040,by decide,by decide⟩ : ℚ) (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6230_0_0v (by simp) n6230_0_0t5
private theorem n6230_0_0j6 : SpanFeatureComponent (atomOwner ⟨6230,by decide⟩) 130 (⟨27287033,41943040,by decide,by decide⟩ : ℚ) (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6230_0_0v (fun _ => activeSpan130) n6230_0_0t6
private theorem n6230_0_0j7 : SpanFeatureComponent (atomOwner ⟨6230,by decide⟩) 130 (⟨27287033,41943040,by decide,by decide⟩ : ℚ) (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6230_0_0v (by simp) n6230_0_0t7
private theorem n6230_0_0j8 : SpanFeatureComponent (atomOwner ⟨6230,by decide⟩) 130 (⟨27287033,41943040,by decide,by decide⟩ : ℚ) (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6230_0_0v (by simp) n6230_0_0t8
private theorem n6230_0_0j9 : SpanFeatureComponent (atomOwner ⟨6230,by decide⟩) 130 (⟨27287033,41943040,by decide,by decide⟩ : ℚ) (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6230_0_0v (by simp) n6230_0_0t9
private theorem n6230_0_0j4 : SpanFeatureComponent (atomOwner ⟨6230,by decide⟩) 130 (⟨27287033,41943040,by decide,by decide⟩ : ℚ) (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6230_valid endpointValue6231_valid endpointPass6230_4
private theorem n6230_0_0j10 : SpanFeatureComponent (atomOwner ⟨6230,by decide⟩) 130 (⟨27287033,41943040,by decide,by decide⟩ : ℚ) (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6230_valid endpointValue6231_valid endpointPass6230_10
theorem atomReplay6230 : Numerics.SpanFeatureBounds (atomOwner ⟨6230,by decide⟩) (atomSpan ⟨6230,by decide⟩) (atomLeft ⟨6230,by decide⟩) (atomRight ⟨6230,by decide⟩) := by
  have hs : atomSpan ⟨6230,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6230,by decide⟩ = (⟨27287033,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6230,by decide⟩ = (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6230_0_0j0
  · exact n6230_0_0j1
  · exact n6230_0_0j2
  · exact n6230_0_0j3
  · exact n6230_0_0j4
  · exact n6230_0_0j5
  · exact n6230_0_0j6
  · exact n6230_0_0j7
  · exact n6230_0_0j8
  · exact n6230_0_0j9
  · exact n6230_0_0j10
private theorem n6231_0_0j0 : SpanFeatureComponent (atomOwner ⟨6231,by decide⟩) 130 (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) (⟨460477927,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6231_0_0v (by simp) n6231_0_0t0
private theorem n6231_0_0j1 : SpanFeatureComponent (atomOwner ⟨6231,by decide⟩) 130 (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) (⟨460477927,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6231_0_0v (by simp) n6231_0_0t1
private theorem n6231_0_0j2 : SpanFeatureComponent (atomOwner ⟨6231,by decide⟩) 130 (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) (⟨460477927,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6231_0_0v (by simp) n6231_0_0t2
private theorem n6231_0_0j3 : SpanFeatureComponent (atomOwner ⟨6231,by decide⟩) 130 (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) (⟨460477927,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6231_0_0v (by simp) n6231_0_0t3
private theorem n6231_0_0j5 : SpanFeatureComponent (atomOwner ⟨6231,by decide⟩) 130 (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) (⟨460477927,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6231_0_0v (by simp) n6231_0_0t5
private theorem n6231_0_0j6 : SpanFeatureComponent (atomOwner ⟨6231,by decide⟩) 130 (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) (⟨460477927,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6231_0_0v (fun _ => activeSpan130) n6231_0_0t6
private theorem n6231_0_0j7 : SpanFeatureComponent (atomOwner ⟨6231,by decide⟩) 130 (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) (⟨460477927,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6231_0_0v (by simp) n6231_0_0t7
private theorem n6231_0_0j8 : SpanFeatureComponent (atomOwner ⟨6231,by decide⟩) 130 (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) (⟨460477927,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6231_0_0v (by simp) n6231_0_0t8
private theorem n6231_0_0j9 : SpanFeatureComponent (atomOwner ⟨6231,by decide⟩) 130 (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) (⟨460477927,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6231_0_0v (by simp) n6231_0_0t9
private theorem n6231_0_0j4 : SpanFeatureComponent (atomOwner ⟨6231,by decide⟩) 130 (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) (⟨460477927,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6231_valid endpointValue6232_valid endpointPass6231_4
private theorem n6231_0_0j10 : SpanFeatureComponent (atomOwner ⟨6231,by decide⟩) 130 (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) (⟨460477927,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6231_valid endpointValue6232_valid endpointPass6231_10
theorem atomReplay6231 : Numerics.SpanFeatureBounds (atomOwner ⟨6231,by decide⟩) (atomSpan ⟨6231,by decide⟩) (atomLeft ⟨6231,by decide⟩) (atomRight ⟨6231,by decide⟩) := by
  have hs : atomSpan ⟨6231,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6231,by decide⟩ = (⟨29470290821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6231,by decide⟩ = (⟨460477927,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6231_0_0j0
  · exact n6231_0_0j1
  · exact n6231_0_0j2
  · exact n6231_0_0j3
  · exact n6231_0_0j4
  · exact n6231_0_0j5
  · exact n6231_0_0j6
  · exact n6231_0_0j7
  · exact n6231_0_0j8
  · exact n6231_0_0j9
  · exact n6231_0_0j10
private theorem n6232_0_0j0 : SpanFeatureComponent (atomOwner ⟨6232,by decide⟩) 130 (⟨460477927,707788800,by decide,by decide⟩ : ℚ) (⟨218302853,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6232_0_0v (by simp) n6232_0_0t0
private theorem n6232_0_0j1 : SpanFeatureComponent (atomOwner ⟨6232,by decide⟩) 130 (⟨460477927,707788800,by decide,by decide⟩ : ℚ) (⟨218302853,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6232_0_0v (by simp) n6232_0_0t1
private theorem n6232_0_0j2 : SpanFeatureComponent (atomOwner ⟨6232,by decide⟩) 130 (⟨460477927,707788800,by decide,by decide⟩ : ℚ) (⟨218302853,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6232_0_0v (by simp) n6232_0_0t2
private theorem n6232_0_0j3 : SpanFeatureComponent (atomOwner ⟨6232,by decide⟩) 130 (⟨460477927,707788800,by decide,by decide⟩ : ℚ) (⟨218302853,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6232_0_0v (by simp) n6232_0_0t3
private theorem n6232_0_0j5 : SpanFeatureComponent (atomOwner ⟨6232,by decide⟩) 130 (⟨460477927,707788800,by decide,by decide⟩ : ℚ) (⟨218302853,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6232_0_0v (by simp) n6232_0_0t5
private theorem n6232_0_0j6 : SpanFeatureComponent (atomOwner ⟨6232,by decide⟩) 130 (⟨460477927,707788800,by decide,by decide⟩ : ℚ) (⟨218302853,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6232_0_0v (fun _ => activeSpan130) n6232_0_0t6
private theorem n6232_0_0j7 : SpanFeatureComponent (atomOwner ⟨6232,by decide⟩) 130 (⟨460477927,707788800,by decide,by decide⟩ : ℚ) (⟨218302853,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6232_0_0v (by simp) n6232_0_0t7
private theorem n6232_0_0j8 : SpanFeatureComponent (atomOwner ⟨6232,by decide⟩) 130 (⟨460477927,707788800,by decide,by decide⟩ : ℚ) (⟨218302853,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6232_0_0v (by simp) n6232_0_0t8
private theorem n6232_0_0j9 : SpanFeatureComponent (atomOwner ⟨6232,by decide⟩) 130 (⟨460477927,707788800,by decide,by decide⟩ : ℚ) (⟨218302853,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6232_0_0v (by simp) n6232_0_0t9
private theorem n6232_0_0j4 : SpanFeatureComponent (atomOwner ⟨6232,by decide⟩) 130 (⟨460477927,707788800,by decide,by decide⟩ : ℚ) (⟨218302853,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6232_valid endpointValue6233_valid endpointPass6232_4
private theorem n6232_0_0j10 : SpanFeatureComponent (atomOwner ⟨6232,by decide⟩) 130 (⟨460477927,707788800,by decide,by decide⟩ : ℚ) (⟨218302853,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6232_valid endpointValue6233_valid endpointPass6232_10
theorem atomReplay6232 : Numerics.SpanFeatureBounds (atomOwner ⟨6232,by decide⟩) (atomSpan ⟨6232,by decide⟩) (atomLeft ⟨6232,by decide⟩) (atomRight ⟨6232,by decide⟩) := by
  have hs : atomSpan ⟨6232,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6232,by decide⟩ = (⟨460477927,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6232,by decide⟩ = (⟨218302853,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6232_0_0j0
  · exact n6232_0_0j1
  · exact n6232_0_0j2
  · exact n6232_0_0j3
  · exact n6232_0_0j4
  · exact n6232_0_0j5
  · exact n6232_0_0j6
  · exact n6232_0_0j7
  · exact n6232_0_0j8
  · exact n6232_0_0j9
  · exact n6232_0_0j10
private theorem n6233_0_0j0 : SpanFeatureComponent (atomOwner ⟨6233,by decide⟩) 130 (⟨218302853,335544320,by decide,by decide⟩ : ℚ) (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6233_0_0v (by simp) n6233_0_0t0
private theorem n6233_0_0j1 : SpanFeatureComponent (atomOwner ⟨6233,by decide⟩) 130 (⟨218302853,335544320,by decide,by decide⟩ : ℚ) (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6233_0_0v (by simp) n6233_0_0t1
private theorem n6233_0_0j2 : SpanFeatureComponent (atomOwner ⟨6233,by decide⟩) 130 (⟨218302853,335544320,by decide,by decide⟩ : ℚ) (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6233_0_0v (by simp) n6233_0_0t2
private theorem n6233_0_0j3 : SpanFeatureComponent (atomOwner ⟨6233,by decide⟩) 130 (⟨218302853,335544320,by decide,by decide⟩ : ℚ) (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6233_0_0v (by simp) n6233_0_0t3
private theorem n6233_0_0j5 : SpanFeatureComponent (atomOwner ⟨6233,by decide⟩) 130 (⟨218302853,335544320,by decide,by decide⟩ : ℚ) (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6233_0_0v (by simp) n6233_0_0t5
private theorem n6233_0_0j6 : SpanFeatureComponent (atomOwner ⟨6233,by decide⟩) 130 (⟨218302853,335544320,by decide,by decide⟩ : ℚ) (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6233_0_0v (fun _ => activeSpan130) n6233_0_0t6
private theorem n6233_0_0j7 : SpanFeatureComponent (atomOwner ⟨6233,by decide⟩) 130 (⟨218302853,335544320,by decide,by decide⟩ : ℚ) (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6233_0_0v (by simp) n6233_0_0t7
private theorem n6233_0_0j8 : SpanFeatureComponent (atomOwner ⟨6233,by decide⟩) 130 (⟨218302853,335544320,by decide,by decide⟩ : ℚ) (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6233_0_0v (by simp) n6233_0_0t8
private theorem n6233_0_0j9 : SpanFeatureComponent (atomOwner ⟨6233,by decide⟩) 130 (⟨218302853,335544320,by decide,by decide⟩ : ℚ) (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6233_0_0v (by simp) n6233_0_0t9
private theorem n6233_0_0j4 : SpanFeatureComponent (atomOwner ⟨6233,by decide⟩) 130 (⟨218302853,335544320,by decide,by decide⟩ : ℚ) (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6233_valid endpointValue6234_valid endpointPass6233_4
private theorem n6233_0_0j10 : SpanFeatureComponent (atomOwner ⟨6233,by decide⟩) 130 (⟨218302853,335544320,by decide,by decide⟩ : ℚ) (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6233_valid endpointValue6234_valid endpointPass6233_10
theorem atomReplay6233 : Numerics.SpanFeatureBounds (atomOwner ⟨6233,by decide⟩) (atomSpan ⟨6233,by decide⟩) (atomLeft ⟨6233,by decide⟩) (atomRight ⟨6233,by decide⟩) := by
  have hs : atomSpan ⟨6233,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6233,by decide⟩ = (⟨218302853,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6233,by decide⟩ = (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6233_0_0j0
  · exact n6233_0_0j1
  · exact n6233_0_0j2
  · exact n6233_0_0j3
  · exact n6233_0_0j4
  · exact n6233_0_0j5
  · exact n6233_0_0j6
  · exact n6233_0_0j7
  · exact n6233_0_0j8
  · exact n6233_0_0j9
  · exact n6233_0_0j10
private theorem n6234_0_0j0 : SpanFeatureComponent (atomOwner ⟨6234,by decide⟩) 130 (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6234_0_0v (by simp) n6234_0_0t0
private theorem n6234_0_0j1 : SpanFeatureComponent (atomOwner ⟨6234,by decide⟩) 130 (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6234_0_0v (by simp) n6234_0_0t1
private theorem n6234_0_0j2 : SpanFeatureComponent (atomOwner ⟨6234,by decide⟩) 130 (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6234_0_0v (by simp) n6234_0_0t2
private theorem n6234_0_0j3 : SpanFeatureComponent (atomOwner ⟨6234,by decide⟩) 130 (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6234_0_0v (by simp) n6234_0_0t3
private theorem n6234_0_0j5 : SpanFeatureComponent (atomOwner ⟨6234,by decide⟩) 130 (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6234_0_0v (by simp) n6234_0_0t5
private theorem n6234_0_0j6 : SpanFeatureComponent (atomOwner ⟨6234,by decide⟩) 130 (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6234_0_0v (fun _ => activeSpan130) n6234_0_0t6
private theorem n6234_0_0j7 : SpanFeatureComponent (atomOwner ⟨6234,by decide⟩) 130 (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6234_0_0v (by simp) n6234_0_0t7
private theorem n6234_0_0j8 : SpanFeatureComponent (atomOwner ⟨6234,by decide⟩) 130 (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6234_0_0v (by simp) n6234_0_0t8
private theorem n6234_0_0j9 : SpanFeatureComponent (atomOwner ⟨6234,by decide⟩) 130 (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6234_0_0v (by simp) n6234_0_0t9
private theorem n6234_0_0j4 : SpanFeatureComponent (atomOwner ⟨6234,by decide⟩) 130 (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6234_valid endpointValue6235_valid endpointPass6234_4
private theorem n6234_0_0j10 : SpanFeatureComponent (atomOwner ⟨6234,by decide⟩) 130 (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6234_valid endpointValue6235_valid endpointPass6234_10
theorem atomReplay6234 : Numerics.SpanFeatureBounds (atomOwner ⟨6234,by decide⟩) (atomSpan ⟨6234,by decide⟩) (atomLeft ⟨6234,by decide⟩) (atomRight ⟨6234,by decide⟩) := by
  have hs : atomSpan ⟨6234,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6234,by decide⟩ = (⟨3683898037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6234,by decide⟩ = (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6234_0_0j0
  · exact n6234_0_0j1
  · exact n6234_0_0j2
  · exact n6234_0_0j3
  · exact n6234_0_0j4
  · exact n6234_0_0j5
  · exact n6234_0_0j6
  · exact n6234_0_0j7
  · exact n6234_0_0j8
  · exact n6234_0_0j9
  · exact n6234_0_0j10
private theorem n6235_0_0j0 : SpanFeatureComponent (atomOwner ⟨6235,by decide⟩) 130 (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) (⟨2131929,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6235_0_0v (by simp) n6235_0_0t0
private theorem n6235_0_0j1 : SpanFeatureComponent (atomOwner ⟨6235,by decide⟩) 130 (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) (⟨2131929,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6235_0_0v (by simp) n6235_0_0t1
private theorem n6235_0_0j2 : SpanFeatureComponent (atomOwner ⟨6235,by decide⟩) 130 (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) (⟨2131929,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6235_0_0v (by simp) n6235_0_0t2
private theorem n6235_0_0j3 : SpanFeatureComponent (atomOwner ⟨6235,by decide⟩) 130 (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) (⟨2131929,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6235_0_0v (by simp) n6235_0_0t3
private theorem n6235_0_0j5 : SpanFeatureComponent (atomOwner ⟨6235,by decide⟩) 130 (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) (⟨2131929,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6235_0_0v (by simp) n6235_0_0t5
private theorem n6235_0_0j6 : SpanFeatureComponent (atomOwner ⟨6235,by decide⟩) 130 (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) (⟨2131929,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6235_0_0v (fun _ => activeSpan130) n6235_0_0t6
private theorem n6235_0_0j7 : SpanFeatureComponent (atomOwner ⟨6235,by decide⟩) 130 (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) (⟨2131929,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6235_0_0v (by simp) n6235_0_0t7
private theorem n6235_0_0j8 : SpanFeatureComponent (atomOwner ⟨6235,by decide⟩) 130 (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) (⟨2131929,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6235_0_0v (by simp) n6235_0_0t8
private theorem n6235_0_0j9 : SpanFeatureComponent (atomOwner ⟨6235,by decide⟩) 130 (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) (⟨2131929,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6235_0_0v (by simp) n6235_0_0t9
private theorem n6235_0_0j4 : SpanFeatureComponent (atomOwner ⟨6235,by decide⟩) 130 (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) (⟨2131929,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6235_valid endpointValue6236_valid endpointPass6235_4
private theorem n6235_0_0j10 : SpanFeatureComponent (atomOwner ⟨6235,by decide⟩) 130 (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) (⟨2131929,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6235_valid endpointValue6236_valid endpointPass6235_10
theorem atomReplay6235 : Numerics.SpanFeatureBounds (atomOwner ⟨6235,by decide⟩) (atomSpan ⟨6235,by decide⟩) (atomLeft ⟨6235,by decide⟩) (atomRight ⟨6235,by decide⟩) := by
  have hs : atomSpan ⟨6235,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6235,by decide⟩ = (⟨5894296949,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6235,by decide⟩ = (⟨2131929,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6235_0_0j0
  · exact n6235_0_0j1
  · exact n6235_0_0j2
  · exact n6235_0_0j3
  · exact n6235_0_0j4
  · exact n6235_0_0j5
  · exact n6235_0_0j6
  · exact n6235_0_0j7
  · exact n6235_0_0j8
  · exact n6235_0_0j9
  · exact n6235_0_0j10
private theorem n6236_0_0j0 : SpanFeatureComponent (atomOwner ⟨6236,by decide⟩) 130 (⟨2131929,3276800,by decide,by decide⟩ : ℚ) (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6236_0_0v (by simp) n6236_0_0t0
private theorem n6236_0_0j1 : SpanFeatureComponent (atomOwner ⟨6236,by decide⟩) 130 (⟨2131929,3276800,by decide,by decide⟩ : ℚ) (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6236_0_0v (by simp) n6236_0_0t1
private theorem n6236_0_0j2 : SpanFeatureComponent (atomOwner ⟨6236,by decide⟩) 130 (⟨2131929,3276800,by decide,by decide⟩ : ℚ) (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6236_0_0v (by simp) n6236_0_0t2
private theorem n6236_0_0j3 : SpanFeatureComponent (atomOwner ⟨6236,by decide⟩) 130 (⟨2131929,3276800,by decide,by decide⟩ : ℚ) (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6236_0_0v (by simp) n6236_0_0t3
private theorem n6236_0_0j5 : SpanFeatureComponent (atomOwner ⟨6236,by decide⟩) 130 (⟨2131929,3276800,by decide,by decide⟩ : ℚ) (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6236_0_0v (by simp) n6236_0_0t5
private theorem n6236_0_0j6 : SpanFeatureComponent (atomOwner ⟨6236,by decide⟩) 130 (⟨2131929,3276800,by decide,by decide⟩ : ℚ) (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6236_0_0v (fun _ => activeSpan130) n6236_0_0t6
private theorem n6236_0_0j7 : SpanFeatureComponent (atomOwner ⟨6236,by decide⟩) 130 (⟨2131929,3276800,by decide,by decide⟩ : ℚ) (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6236_0_0v (by simp) n6236_0_0t7
private theorem n6236_0_0j8 : SpanFeatureComponent (atomOwner ⟨6236,by decide⟩) 130 (⟨2131929,3276800,by decide,by decide⟩ : ℚ) (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6236_0_0v (by simp) n6236_0_0t8
private theorem n6236_0_0j9 : SpanFeatureComponent (atomOwner ⟨6236,by decide⟩) 130 (⟨2131929,3276800,by decide,by decide⟩ : ℚ) (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6236_0_0v (by simp) n6236_0_0t9
private theorem n6236_0_0j4 : SpanFeatureComponent (atomOwner ⟨6236,by decide⟩) 130 (⟨2131929,3276800,by decide,by decide⟩ : ℚ) (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6236_valid endpointValue6237_valid endpointPass6236_4
private theorem n6236_0_0j10 : SpanFeatureComponent (atomOwner ⟨6236,by decide⟩) 130 (⟨2131929,3276800,by decide,by decide⟩ : ℚ) (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6236_valid endpointValue6237_valid endpointPass6236_10
theorem atomReplay6236 : Numerics.SpanFeatureBounds (atomOwner ⟨6236,by decide⟩) (atomSpan ⟨6236,by decide⟩) (atomLeft ⟨6236,by decide⟩) (atomRight ⟨6236,by decide⟩) := by
  have hs : atomSpan ⟨6236,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6236,by decide⟩ = (⟨2131929,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6236,by decide⟩ = (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6236_0_0j0
  · exact n6236_0_0j1
  · exact n6236_0_0j2
  · exact n6236_0_0j3
  · exact n6236_0_0j4
  · exact n6236_0_0j5
  · exact n6236_0_0j6
  · exact n6236_0_0j7
  · exact n6236_0_0j8
  · exact n6236_0_0j9
  · exact n6236_0_0j10
private theorem n6237_0_0j0 : SpanFeatureComponent (atomOwner ⟨6237,by decide⟩) 130 (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6237_0_0v (by simp) n6237_0_0t0
private theorem n6237_0_0j1 : SpanFeatureComponent (atomOwner ⟨6237,by decide⟩) 130 (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6237_0_0v (by simp) n6237_0_0t1
private theorem n6237_0_0j2 : SpanFeatureComponent (atomOwner ⟨6237,by decide⟩) 130 (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6237_0_0v (by simp) n6237_0_0t2
private theorem n6237_0_0j3 : SpanFeatureComponent (atomOwner ⟨6237,by decide⟩) 130 (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6237_0_0v (by simp) n6237_0_0t3
private theorem n6237_0_0j5 : SpanFeatureComponent (atomOwner ⟨6237,by decide⟩) 130 (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6237_0_0v (by simp) n6237_0_0t5
private theorem n6237_0_0j6 : SpanFeatureComponent (atomOwner ⟨6237,by decide⟩) 130 (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6237_0_0v (fun _ => activeSpan130) n6237_0_0t6
private theorem n6237_0_0j7 : SpanFeatureComponent (atomOwner ⟨6237,by decide⟩) 130 (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6237_0_0v (by simp) n6237_0_0t7
private theorem n6237_0_0j8 : SpanFeatureComponent (atomOwner ⟨6237,by decide⟩) 130 (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6237_0_0v (by simp) n6237_0_0t8
private theorem n6237_0_0j9 : SpanFeatureComponent (atomOwner ⟨6237,by decide⟩) 130 (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6237_0_0v (by simp) n6237_0_0t9
private theorem n6237_0_0j4 : SpanFeatureComponent (atomOwner ⟨6237,by decide⟩) 130 (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6237_valid endpointValue6238_valid endpointPass6237_4
private theorem n6237_0_0j10 : SpanFeatureComponent (atomOwner ⟨6237,by decide⟩) 130 (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6237_valid endpointValue6238_valid endpointPass6237_10
theorem atomReplay6237 : Numerics.SpanFeatureBounds (atomOwner ⟨6237,by decide⟩) (atomSpan ⟨6237,by decide⟩) (atomLeft ⟨6237,by decide⟩) (atomRight ⟨6237,by decide⟩) := by
  have hs : atomSpan ⟨6237,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6237,by decide⟩ = (⟨29472089543,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6237,by decide⟩ = (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6237_0_0j0
  · exact n6237_0_0j1
  · exact n6237_0_0j2
  · exact n6237_0_0j3
  · exact n6237_0_0j4
  · exact n6237_0_0j5
  · exact n6237_0_0j6
  · exact n6237_0_0j7
  · exact n6237_0_0j8
  · exact n6237_0_0j9
  · exact n6237_0_0j10
private theorem n6238_0_0j0 : SpanFeatureComponent (atomOwner ⟨6238,by decide⟩) 130 (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6238_0_0v (by simp) n6238_0_0t0
private theorem n6238_0_0j1 : SpanFeatureComponent (atomOwner ⟨6238,by decide⟩) 130 (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6238_0_0v (by simp) n6238_0_0t1
private theorem n6238_0_0j2 : SpanFeatureComponent (atomOwner ⟨6238,by decide⟩) 130 (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6238_0_0v (by simp) n6238_0_0t2
private theorem n6238_0_0j3 : SpanFeatureComponent (atomOwner ⟨6238,by decide⟩) 130 (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6238_0_0v (by simp) n6238_0_0t3
private theorem n6238_0_0j5 : SpanFeatureComponent (atomOwner ⟨6238,by decide⟩) 130 (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6238_0_0v (by simp) n6238_0_0t5
private theorem n6238_0_0j6 : SpanFeatureComponent (atomOwner ⟨6238,by decide⟩) 130 (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6238_0_0v (fun _ => activeSpan130) n6238_0_0t6
private theorem n6238_0_0j7 : SpanFeatureComponent (atomOwner ⟨6238,by decide⟩) 130 (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6238_0_0v (by simp) n6238_0_0t7
private theorem n6238_0_0j8 : SpanFeatureComponent (atomOwner ⟨6238,by decide⟩) 130 (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6238_0_0v (by simp) n6238_0_0t8
private theorem n6238_0_0j9 : SpanFeatureComponent (atomOwner ⟨6238,by decide⟩) 130 (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6238_0_0v (by simp) n6238_0_0t9
private theorem n6238_0_0j4 : SpanFeatureComponent (atomOwner ⟨6238,by decide⟩) 130 (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6238_valid endpointValue6239_valid endpointPass6238_4
private theorem n6238_0_0j10 : SpanFeatureComponent (atomOwner ⟨6238,by decide⟩) 130 (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6238_valid endpointValue6239_valid endpointPass6238_10
theorem atomReplay6238 : Numerics.SpanFeatureBounds (atomOwner ⟨6238,by decide⟩) (atomSpan ⟨6238,by decide⟩) (atomLeft ⟨6238,by decide⟩) (atomRight ⟨6238,by decide⟩) := by
  have hs : atomSpan ⟨6238,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6238,by decide⟩ = (⟨736809847,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6238,by decide⟩ = (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6238_0_0j0
  · exact n6238_0_0j1
  · exact n6238_0_0j2
  · exact n6238_0_0j3
  · exact n6238_0_0j4
  · exact n6238_0_0j5
  · exact n6238_0_0j6
  · exact n6238_0_0j7
  · exact n6238_0_0j8
  · exact n6238_0_0j9
  · exact n6238_0_0j10
private theorem n6239_0_0j0 : SpanFeatureComponent (atomOwner ⟨6239,by decide⟩) 130 (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) (⟨18420629,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6239_0_0v (by simp) n6239_0_0t0
private theorem n6239_0_0j1 : SpanFeatureComponent (atomOwner ⟨6239,by decide⟩) 130 (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) (⟨18420629,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6239_0_0v (by simp) n6239_0_0t1
private theorem n6239_0_0j2 : SpanFeatureComponent (atomOwner ⟨6239,by decide⟩) 130 (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) (⟨18420629,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6239_0_0v (by simp) n6239_0_0t2
private theorem n6239_0_0j3 : SpanFeatureComponent (atomOwner ⟨6239,by decide⟩) 130 (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) (⟨18420629,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6239_0_0v (by simp) n6239_0_0t3
private theorem n6239_0_0j5 : SpanFeatureComponent (atomOwner ⟨6239,by decide⟩) 130 (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) (⟨18420629,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6239_0_0v (by simp) n6239_0_0t5
private theorem n6239_0_0j6 : SpanFeatureComponent (atomOwner ⟨6239,by decide⟩) 130 (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) (⟨18420629,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6239_0_0v (fun _ => activeSpan130) n6239_0_0t6
private theorem n6239_0_0j7 : SpanFeatureComponent (atomOwner ⟨6239,by decide⟩) 130 (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) (⟨18420629,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6239_0_0v (by simp) n6239_0_0t7
private theorem n6239_0_0j8 : SpanFeatureComponent (atomOwner ⟨6239,by decide⟩) 130 (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) (⟨18420629,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6239_0_0v (by simp) n6239_0_0t8
private theorem n6239_0_0j9 : SpanFeatureComponent (atomOwner ⟨6239,by decide⟩) 130 (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) (⟨18420629,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6239_0_0v (by simp) n6239_0_0t9
private theorem n6239_0_0j4 : SpanFeatureComponent (atomOwner ⟨6239,by decide⟩) 130 (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) (⟨18420629,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6239_valid endpointValue6240_valid endpointPass6239_4
private theorem n6239_0_0j10 : SpanFeatureComponent (atomOwner ⟨6239,by decide⟩) 130 (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) (⟨18420629,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6239_valid endpointValue6240_valid endpointPass6239_10
theorem atomReplay6239 : Numerics.SpanFeatureBounds (atomOwner ⟨6239,by decide⟩) (atomSpan ⟨6239,by decide⟩) (atomLeft ⟨6239,by decide⟩) (atomRight ⟨6239,by decide⟩) := by
  have hs : atomSpan ⟨6239,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6239,by decide⟩ = (⟨1091581463,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6239,by decide⟩ = (⟨18420629,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6239_0_0j0
  · exact n6239_0_0j1
  · exact n6239_0_0j2
  · exact n6239_0_0j3
  · exact n6239_0_0j4
  · exact n6239_0_0j5
  · exact n6239_0_0j6
  · exact n6239_0_0j7
  · exact n6239_0_0j8
  · exact n6239_0_0j9
  · exact n6239_0_0j10

theorem replayPart194 : CoversIndices AtomReplayed 6208 6240 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6208 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6208
  · intro h
    exact atomReplay6209
  · intro h
    exact atomReplay6210
  · intro h
    exact atomReplay6211
  · intro h
    exact atomReplay6212
  · intro h
    exact atomReplay6213
  · intro h
    exact atomReplay6214
  · intro h
    exact atomReplay6215
  · intro h
    exact atomReplay6216
  · intro h
    exact atomReplay6217
  · intro h
    exact atomReplay6218
  · intro h
    exact atomReplay6219
  · intro h
    exact atomReplay6220
  · intro h
    exact atomReplay6221
  · intro h
    exact atomReplay6222
  · intro h
    exact atomReplay6223
  · intro h
    exact atomReplay6224
  · intro h
    exact atomReplay6225
  · intro h
    exact atomReplay6226
  · intro h
    exact atomReplay6227
  · intro h
    exact atomReplay6228
  · intro h
    exact atomReplay6229
  · intro h
    exact atomReplay6230
  · intro h
    exact atomReplay6231
  · intro h
    exact atomReplay6232
  · intro h
    exact atomReplay6233
  · intro h
    exact atomReplay6234
  · intro h
    exact atomReplay6235
  · intro h
    exact atomReplay6236
  · intro h
    exact atomReplay6237
  · intro h
    exact atomReplay6238
  · intro h
    exact atomReplay6239
end Frankl.CertificateFeature
