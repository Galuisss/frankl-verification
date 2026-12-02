import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part183
import Frankl.CertificateFeatureReplay.Part181
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5856_0_0j0 : SpanFeatureComponent (atomOwner ⟨5856,by decide⟩) 129 (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) (⟨27175253,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5856_0_0v (by simp) n5856_0_0t0
private theorem n5856_0_0j1 : SpanFeatureComponent (atomOwner ⟨5856,by decide⟩) 129 (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) (⟨27175253,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5856_0_0v (by simp) n5856_0_0t1
private theorem n5856_0_0j2 : SpanFeatureComponent (atomOwner ⟨5856,by decide⟩) 129 (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) (⟨27175253,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5856_0_0v (by simp) n5856_0_0t2
private theorem n5856_0_0j3 : SpanFeatureComponent (atomOwner ⟨5856,by decide⟩) 129 (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) (⟨27175253,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5856_0_0v (by simp) n5856_0_0t3
private theorem n5856_0_0j5 : SpanFeatureComponent (atomOwner ⟨5856,by decide⟩) 129 (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) (⟨27175253,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5856_0_0v (by simp) n5856_0_0t5
private theorem n5856_0_0j6 : SpanFeatureComponent (atomOwner ⟨5856,by decide⟩) 129 (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) (⟨27175253,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5856_0_0v (fun _ => activeSpan129) n5856_0_0t6
private theorem n5856_0_0j7 : SpanFeatureComponent (atomOwner ⟨5856,by decide⟩) 129 (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) (⟨27175253,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5856_0_0v (by simp) n5856_0_0t7
private theorem n5856_0_0j8 : SpanFeatureComponent (atomOwner ⟨5856,by decide⟩) 129 (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) (⟨27175253,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5856_0_0v (by simp) n5856_0_0t8
private theorem n5856_0_0j9 : SpanFeatureComponent (atomOwner ⟨5856,by decide⟩) 129 (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) (⟨27175253,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5856_0_0v (by simp) n5856_0_0t9
private theorem n5856_0_0j4 : SpanFeatureComponent (atomOwner ⟨5856,by decide⟩) 129 (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) (⟨27175253,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5856_valid endpointValue5857_valid endpointPass5856_4
private theorem n5856_0_0j10 : SpanFeatureComponent (atomOwner ⟨5856,by decide⟩) 129 (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) (⟨27175253,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5856_valid endpointValue5857_valid endpointPass5856_10
theorem atomReplay5856 : Numerics.SpanFeatureBounds (atomOwner ⟨5856,by decide⟩) (atomSpan ⟨5856,by decide⟩) (atomLeft ⟨5856,by decide⟩) (atomRight ⟨5856,by decide⟩) := by
  have hs : atomSpan ⟨5856,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5856,by decide⟩ = (⟨29348836039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5856,by decide⟩ = (⟨27175253,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5856_0_0j0
  · exact n5856_0_0j1
  · exact n5856_0_0j2
  · exact n5856_0_0j3
  · exact n5856_0_0j4
  · exact n5856_0_0j5
  · exact n5856_0_0j6
  · exact n5856_0_0j7
  · exact n5856_0_0j8
  · exact n5856_0_0j9
  · exact n5856_0_0j10
private theorem n5857_0_0j0 : SpanFeatureComponent (atomOwner ⟨5857,by decide⟩) 129 (⟨27175253,41943040,by decide,by decide⟩ : ℚ) (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5857_0_0v (by simp) n5857_0_0t0
private theorem n5857_0_0j1 : SpanFeatureComponent (atomOwner ⟨5857,by decide⟩) 129 (⟨27175253,41943040,by decide,by decide⟩ : ℚ) (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5857_0_0v (by simp) n5857_0_0t1
private theorem n5857_0_0j2 : SpanFeatureComponent (atomOwner ⟨5857,by decide⟩) 129 (⟨27175253,41943040,by decide,by decide⟩ : ℚ) (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5857_0_0v (by simp) n5857_0_0t2
private theorem n5857_0_0j3 : SpanFeatureComponent (atomOwner ⟨5857,by decide⟩) 129 (⟨27175253,41943040,by decide,by decide⟩ : ℚ) (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5857_0_0v (by simp) n5857_0_0t3
private theorem n5857_0_0j5 : SpanFeatureComponent (atomOwner ⟨5857,by decide⟩) 129 (⟨27175253,41943040,by decide,by decide⟩ : ℚ) (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5857_0_0v (by simp) n5857_0_0t5
private theorem n5857_0_0j6 : SpanFeatureComponent (atomOwner ⟨5857,by decide⟩) 129 (⟨27175253,41943040,by decide,by decide⟩ : ℚ) (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5857_0_0v (fun _ => activeSpan129) n5857_0_0t6
private theorem n5857_0_0j7 : SpanFeatureComponent (atomOwner ⟨5857,by decide⟩) 129 (⟨27175253,41943040,by decide,by decide⟩ : ℚ) (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5857_0_0v (by simp) n5857_0_0t7
private theorem n5857_0_0j8 : SpanFeatureComponent (atomOwner ⟨5857,by decide⟩) 129 (⟨27175253,41943040,by decide,by decide⟩ : ℚ) (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5857_0_0v (by simp) n5857_0_0t8
private theorem n5857_0_0j9 : SpanFeatureComponent (atomOwner ⟨5857,by decide⟩) 129 (⟨27175253,41943040,by decide,by decide⟩ : ℚ) (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5857_0_0v (by simp) n5857_0_0t9
private theorem n5857_0_0j4 : SpanFeatureComponent (atomOwner ⟨5857,by decide⟩) 129 (⟨27175253,41943040,by decide,by decide⟩ : ℚ) (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5857_valid endpointValue5858_valid endpointPass5857_4
private theorem n5857_0_0j10 : SpanFeatureComponent (atomOwner ⟨5857,by decide⟩) 129 (⟨27175253,41943040,by decide,by decide⟩ : ℚ) (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5857_valid endpointValue5858_valid endpointPass5857_10
theorem atomReplay5857 : Numerics.SpanFeatureBounds (atomOwner ⟨5857,by decide⟩) (atomSpan ⟨5857,by decide⟩) (atomLeft ⟨5857,by decide⟩) (atomRight ⟨5857,by decide⟩) := by
  have hs : atomSpan ⟨5857,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5857,by decide⟩ = (⟨27175253,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5857,by decide⟩ = (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5857_0_0j0
  · exact n5857_0_0j1
  · exact n5857_0_0j2
  · exact n5857_0_0j3
  · exact n5857_0_0j4
  · exact n5857_0_0j5
  · exact n5857_0_0j6
  · exact n5857_0_0j7
  · exact n5857_0_0j8
  · exact n5857_0_0j9
  · exact n5857_0_0j10
private theorem n5858_0_0j0 : SpanFeatureComponent (atomOwner ⟨5858,by decide⟩) 129 (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) (⟨91719209,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5858_0_0v (by simp) n5858_0_0t0
private theorem n5858_0_0j1 : SpanFeatureComponent (atomOwner ⟨5858,by decide⟩) 129 (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) (⟨91719209,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5858_0_0v (by simp) n5858_0_0t1
private theorem n5858_0_0j2 : SpanFeatureComponent (atomOwner ⟨5858,by decide⟩) 129 (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) (⟨91719209,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5858_0_0v (by simp) n5858_0_0t2
private theorem n5858_0_0j3 : SpanFeatureComponent (atomOwner ⟨5858,by decide⟩) 129 (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) (⟨91719209,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5858_0_0v (by simp) n5858_0_0t3
private theorem n5858_0_0j5 : SpanFeatureComponent (atomOwner ⟨5858,by decide⟩) 129 (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) (⟨91719209,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5858_0_0v (by simp) n5858_0_0t5
private theorem n5858_0_0j6 : SpanFeatureComponent (atomOwner ⟨5858,by decide⟩) 129 (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) (⟨91719209,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5858_0_0v (fun _ => activeSpan129) n5858_0_0t6
private theorem n5858_0_0j7 : SpanFeatureComponent (atomOwner ⟨5858,by decide⟩) 129 (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) (⟨91719209,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5858_0_0v (by simp) n5858_0_0t7
private theorem n5858_0_0j8 : SpanFeatureComponent (atomOwner ⟨5858,by decide⟩) 129 (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) (⟨91719209,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5858_0_0v (by simp) n5858_0_0t8
private theorem n5858_0_0j9 : SpanFeatureComponent (atomOwner ⟨5858,by decide⟩) 129 (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) (⟨91719209,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5858_0_0v (by simp) n5858_0_0t9
private theorem n5858_0_0j4 : SpanFeatureComponent (atomOwner ⟨5858,by decide⟩) 129 (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) (⟨91719209,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5858_valid endpointValue5859_valid endpointPass5858_4
private theorem n5858_0_0j10 : SpanFeatureComponent (atomOwner ⟨5858,by decide⟩) 129 (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) (⟨91719209,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5858_valid endpointValue5859_valid endpointPass5858_10
theorem atomReplay5858 : Numerics.SpanFeatureBounds (atomOwner ⟨5858,by decide⟩) (atomSpan ⟨5858,by decide⟩) (atomLeft ⟨5858,by decide⟩) (atomRight ⟨5858,by decide⟩) := by
  have hs : atomSpan ⟨5858,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5858,by decide⟩ = (⟨29349710189,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5858,by decide⟩ = (⟨91719209,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5858_0_0j0
  · exact n5858_0_0j1
  · exact n5858_0_0j2
  · exact n5858_0_0j3
  · exact n5858_0_0j4
  · exact n5858_0_0j5
  · exact n5858_0_0j6
  · exact n5858_0_0j7
  · exact n5858_0_0j8
  · exact n5858_0_0j9
  · exact n5858_0_0j10
private theorem n5859_0_0j0 : SpanFeatureComponent (atomOwner ⟨5859,by decide⟩) 129 (⟨91719209,141557760,by decide,by decide⟩ : ℚ) (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5859_0_0v (by simp) n5859_0_0t0
private theorem n5859_0_0j1 : SpanFeatureComponent (atomOwner ⟨5859,by decide⟩) 129 (⟨91719209,141557760,by decide,by decide⟩ : ℚ) (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5859_0_0v (by simp) n5859_0_0t1
private theorem n5859_0_0j2 : SpanFeatureComponent (atomOwner ⟨5859,by decide⟩) 129 (⟨91719209,141557760,by decide,by decide⟩ : ℚ) (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5859_0_0v (by simp) n5859_0_0t2
private theorem n5859_0_0j3 : SpanFeatureComponent (atomOwner ⟨5859,by decide⟩) 129 (⟨91719209,141557760,by decide,by decide⟩ : ℚ) (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5859_0_0v (by simp) n5859_0_0t3
private theorem n5859_0_0j5 : SpanFeatureComponent (atomOwner ⟨5859,by decide⟩) 129 (⟨91719209,141557760,by decide,by decide⟩ : ℚ) (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5859_0_0v (by simp) n5859_0_0t5
private theorem n5859_0_0j6 : SpanFeatureComponent (atomOwner ⟨5859,by decide⟩) 129 (⟨91719209,141557760,by decide,by decide⟩ : ℚ) (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5859_0_0v (fun _ => activeSpan129) n5859_0_0t6
private theorem n5859_0_0j7 : SpanFeatureComponent (atomOwner ⟨5859,by decide⟩) 129 (⟨91719209,141557760,by decide,by decide⟩ : ℚ) (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5859_0_0v (by simp) n5859_0_0t7
private theorem n5859_0_0j8 : SpanFeatureComponent (atomOwner ⟨5859,by decide⟩) 129 (⟨91719209,141557760,by decide,by decide⟩ : ℚ) (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5859_0_0v (by simp) n5859_0_0t8
private theorem n5859_0_0j9 : SpanFeatureComponent (atomOwner ⟨5859,by decide⟩) 129 (⟨91719209,141557760,by decide,by decide⟩ : ℚ) (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5859_0_0v (by simp) n5859_0_0t9
private theorem n5859_0_0j4 : SpanFeatureComponent (atomOwner ⟨5859,by decide⟩) 129 (⟨91719209,141557760,by decide,by decide⟩ : ℚ) (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5859_valid endpointValue5860_valid endpointPass5859_4
private theorem n5859_0_0j10 : SpanFeatureComponent (atomOwner ⟨5859,by decide⟩) 129 (⟨91719209,141557760,by decide,by decide⟩ : ℚ) (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5859_valid endpointValue5860_valid endpointPass5859_10
theorem atomReplay5859 : Numerics.SpanFeatureBounds (atomOwner ⟨5859,by decide⟩) (atomSpan ⟨5859,by decide⟩) (atomLeft ⟨5859,by decide⟩) (atomRight ⟨5859,by decide⟩) := by
  have hs : atomSpan ⟨5859,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5859,by decide⟩ = (⟨91719209,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5859,by decide⟩ = (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5859_0_0j0
  · exact n5859_0_0j1
  · exact n5859_0_0j2
  · exact n5859_0_0j3
  · exact n5859_0_0j4
  · exact n5859_0_0j5
  · exact n5859_0_0j6
  · exact n5859_0_0j7
  · exact n5859_0_0j8
  · exact n5859_0_0j9
  · exact n5859_0_0j10
private theorem n5860_0_0j0 : SpanFeatureComponent (atomOwner ⟨5860,by decide⟩) 129 (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5860_0_0v (by simp) n5860_0_0t0
private theorem n5860_0_0j1 : SpanFeatureComponent (atomOwner ⟨5860,by decide⟩) 129 (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5860_0_0v (by simp) n5860_0_0t1
private theorem n5860_0_0j2 : SpanFeatureComponent (atomOwner ⟨5860,by decide⟩) 129 (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5860_0_0v (by simp) n5860_0_0t2
private theorem n5860_0_0j3 : SpanFeatureComponent (atomOwner ⟨5860,by decide⟩) 129 (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5860_0_0v (by simp) n5860_0_0t3
private theorem n5860_0_0j5 : SpanFeatureComponent (atomOwner ⟨5860,by decide⟩) 129 (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5860_0_0v (by simp) n5860_0_0t5
private theorem n5860_0_0j6 : SpanFeatureComponent (atomOwner ⟨5860,by decide⟩) 129 (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5860_0_0v (fun _ => activeSpan129) n5860_0_0t6
private theorem n5860_0_0j7 : SpanFeatureComponent (atomOwner ⟨5860,by decide⟩) 129 (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5860_0_0v (by simp) n5860_0_0t7
private theorem n5860_0_0j8 : SpanFeatureComponent (atomOwner ⟨5860,by decide⟩) 129 (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5860_0_0v (by simp) n5860_0_0t8
private theorem n5860_0_0j9 : SpanFeatureComponent (atomOwner ⟨5860,by decide⟩) 129 (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5860_0_0v (by simp) n5860_0_0t9
private theorem n5860_0_0j4 : SpanFeatureComponent (atomOwner ⟨5860,by decide⟩) 129 (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5860_valid endpointValue5861_valid endpointPass5860_4
private theorem n5860_0_0j10 : SpanFeatureComponent (atomOwner ⟨5860,by decide⟩) 129 (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5860_valid endpointValue5861_valid endpointPass5860_10
theorem atomReplay5860 : Numerics.SpanFeatureBounds (atomOwner ⟨5860,by decide⟩) (atomSpan ⟨5860,by decide⟩) (atomLeft ⟨5860,by decide⟩) (atomRight ⟨5860,by decide⟩) := by
  have hs : atomSpan ⟨5860,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5860,by decide⟩ = (⟨1087058641,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5860,by decide⟩ = (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5860_0_0j0
  · exact n5860_0_0j1
  · exact n5860_0_0j2
  · exact n5860_0_0j3
  · exact n5860_0_0j4
  · exact n5860_0_0j5
  · exact n5860_0_0j6
  · exact n5860_0_0j7
  · exact n5860_0_0j8
  · exact n5860_0_0j9
  · exact n5860_0_0j10
private theorem n5861_0_0j0 : SpanFeatureComponent (atomOwner ⟨5861,by decide⟩) 129 (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5861_0_0v (by simp) n5861_0_0t0
private theorem n5861_0_0j1 : SpanFeatureComponent (atomOwner ⟨5861,by decide⟩) 129 (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5861_0_0v (by simp) n5861_0_0t1
private theorem n5861_0_0j2 : SpanFeatureComponent (atomOwner ⟨5861,by decide⟩) 129 (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5861_0_0v (by simp) n5861_0_0t2
private theorem n5861_0_0j3 : SpanFeatureComponent (atomOwner ⟨5861,by decide⟩) 129 (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5861_0_0v (by simp) n5861_0_0t3
private theorem n5861_0_0j5 : SpanFeatureComponent (atomOwner ⟨5861,by decide⟩) 129 (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5861_0_0v (by simp) n5861_0_0t5
private theorem n5861_0_0j6 : SpanFeatureComponent (atomOwner ⟨5861,by decide⟩) 129 (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5861_0_0v (fun _ => activeSpan129) n5861_0_0t6
private theorem n5861_0_0j7 : SpanFeatureComponent (atomOwner ⟨5861,by decide⟩) 129 (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5861_0_0v (by simp) n5861_0_0t7
private theorem n5861_0_0j8 : SpanFeatureComponent (atomOwner ⟨5861,by decide⟩) 129 (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5861_0_0v (by simp) n5861_0_0t8
private theorem n5861_0_0j9 : SpanFeatureComponent (atomOwner ⟨5861,by decide⟩) 129 (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5861_0_0v (by simp) n5861_0_0t9
private theorem n5861_0_0j4 : SpanFeatureComponent (atomOwner ⟨5861,by decide⟩) 129 (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5861_valid endpointValue5862_valid endpointPass5861_4
private theorem n5861_0_0j10 : SpanFeatureComponent (atomOwner ⟨5861,by decide⟩) 129 (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5861_valid endpointValue5862_valid endpointPass5861_10
theorem atomReplay5861 : Numerics.SpanFeatureBounds (atomOwner ⟨5861,by decide⟩) (atomSpan ⟨5861,by decide⟩) (atomLeft ⟨5861,by decide⟩) (atomRight ⟨5861,by decide⟩) := by
  have hs : atomSpan ⟨5861,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5861,by decide⟩ = (⟨3668877433,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5861,by decide⟩ = (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5861_0_0j0
  · exact n5861_0_0j1
  · exact n5861_0_0j2
  · exact n5861_0_0j3
  · exact n5861_0_0j4
  · exact n5861_0_0j5
  · exact n5861_0_0j6
  · exact n5861_0_0j7
  · exact n5861_0_0j8
  · exact n5861_0_0j9
  · exact n5861_0_0j10
private theorem n5862_0_0j0 : SpanFeatureComponent (atomOwner ⟨5862,by decide⟩) 129 (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) (⟨265407,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5862_0_0v (by simp) n5862_0_0t0
private theorem n5862_0_0j1 : SpanFeatureComponent (atomOwner ⟨5862,by decide⟩) 129 (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) (⟨265407,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5862_0_0v (by simp) n5862_0_0t1
private theorem n5862_0_0j2 : SpanFeatureComponent (atomOwner ⟨5862,by decide⟩) 129 (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) (⟨265407,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5862_0_0v (by simp) n5862_0_0t2
private theorem n5862_0_0j3 : SpanFeatureComponent (atomOwner ⟨5862,by decide⟩) 129 (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) (⟨265407,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5862_0_0v (by simp) n5862_0_0t3
private theorem n5862_0_0j5 : SpanFeatureComponent (atomOwner ⟨5862,by decide⟩) 129 (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) (⟨265407,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5862_0_0v (by simp) n5862_0_0t5
private theorem n5862_0_0j6 : SpanFeatureComponent (atomOwner ⟨5862,by decide⟩) 129 (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) (⟨265407,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5862_0_0v (fun _ => activeSpan129) n5862_0_0t6
private theorem n5862_0_0j7 : SpanFeatureComponent (atomOwner ⟨5862,by decide⟩) 129 (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) (⟨265407,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5862_0_0v (by simp) n5862_0_0t7
private theorem n5862_0_0j8 : SpanFeatureComponent (atomOwner ⟨5862,by decide⟩) 129 (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) (⟨265407,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5862_0_0v (by simp) n5862_0_0t8
private theorem n5862_0_0j9 : SpanFeatureComponent (atomOwner ⟨5862,by decide⟩) 129 (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) (⟨265407,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5862_0_0v (by simp) n5862_0_0t9
private theorem n5862_0_0j4 : SpanFeatureComponent (atomOwner ⟨5862,by decide⟩) 129 (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) (⟨265407,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5862_valid endpointValue5863_valid endpointPass5862_4
private theorem n5862_0_0j10 : SpanFeatureComponent (atomOwner ⟨5862,by decide⟩) 129 (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) (⟨265407,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5862_valid endpointValue5863_valid endpointPass5862_10
theorem atomReplay5862 : Numerics.SpanFeatureBounds (atomOwner ⟨5862,by decide⟩) (atomSpan ⟨5862,by decide⟩) (atomLeft ⟨5862,by decide⟩) (atomRight ⟨5862,by decide⟩) := by
  have hs : atomSpan ⟨5862,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5862,by decide⟩ = (⟨5870291069,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5862,by decide⟩ = (⟨265407,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5862_0_0j0
  · exact n5862_0_0j1
  · exact n5862_0_0j2
  · exact n5862_0_0j3
  · exact n5862_0_0j4
  · exact n5862_0_0j5
  · exact n5862_0_0j6
  · exact n5862_0_0j7
  · exact n5862_0_0j8
  · exact n5862_0_0j9
  · exact n5862_0_0j10
private theorem n5863_0_0j0 : SpanFeatureComponent (atomOwner ⟨5863,by decide⟩) 129 (⟨265407,409600,by decide,by decide⟩ : ℚ) (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5863_0_0v (by simp) n5863_0_0t0
private theorem n5863_0_0j1 : SpanFeatureComponent (atomOwner ⟨5863,by decide⟩) 129 (⟨265407,409600,by decide,by decide⟩ : ℚ) (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5863_0_0v (by simp) n5863_0_0t1
private theorem n5863_0_0j2 : SpanFeatureComponent (atomOwner ⟨5863,by decide⟩) 129 (⟨265407,409600,by decide,by decide⟩ : ℚ) (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5863_0_0v (by simp) n5863_0_0t2
private theorem n5863_0_0j3 : SpanFeatureComponent (atomOwner ⟨5863,by decide⟩) 129 (⟨265407,409600,by decide,by decide⟩ : ℚ) (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5863_0_0v (by simp) n5863_0_0t3
private theorem n5863_0_0j5 : SpanFeatureComponent (atomOwner ⟨5863,by decide⟩) 129 (⟨265407,409600,by decide,by decide⟩ : ℚ) (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5863_0_0v (by simp) n5863_0_0t5
private theorem n5863_0_0j6 : SpanFeatureComponent (atomOwner ⟨5863,by decide⟩) 129 (⟨265407,409600,by decide,by decide⟩ : ℚ) (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5863_0_0v (fun _ => activeSpan129) n5863_0_0t6
private theorem n5863_0_0j7 : SpanFeatureComponent (atomOwner ⟨5863,by decide⟩) 129 (⟨265407,409600,by decide,by decide⟩ : ℚ) (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5863_0_0v (by simp) n5863_0_0t7
private theorem n5863_0_0j8 : SpanFeatureComponent (atomOwner ⟨5863,by decide⟩) 129 (⟨265407,409600,by decide,by decide⟩ : ℚ) (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5863_0_0v (by simp) n5863_0_0t8
private theorem n5863_0_0j9 : SpanFeatureComponent (atomOwner ⟨5863,by decide⟩) 129 (⟨265407,409600,by decide,by decide⟩ : ℚ) (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5863_0_0v (by simp) n5863_0_0t9
private theorem n5863_0_0j4 : SpanFeatureComponent (atomOwner ⟨5863,by decide⟩) 129 (⟨265407,409600,by decide,by decide⟩ : ℚ) (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5863_valid endpointValue5864_valid endpointPass5863_4
private theorem n5863_0_0j10 : SpanFeatureComponent (atomOwner ⟨5863,by decide⟩) 129 (⟨265407,409600,by decide,by decide⟩ : ℚ) (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5863_valid endpointValue5864_valid endpointPass5863_10
theorem atomReplay5863 : Numerics.SpanFeatureBounds (atomOwner ⟨5863,by decide⟩) (atomSpan ⟨5863,by decide⟩) (atomLeft ⟨5863,by decide⟩) (atomRight ⟨5863,by decide⟩) := by
  have hs : atomSpan ⟨5863,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5863,by decide⟩ = (⟨265407,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5863,by decide⟩ = (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5863_0_0j0
  · exact n5863_0_0j1
  · exact n5863_0_0j2
  · exact n5863_0_0j3
  · exact n5863_0_0j4
  · exact n5863_0_0j5
  · exact n5863_0_0j6
  · exact n5863_0_0j7
  · exact n5863_0_0j8
  · exact n5863_0_0j9
  · exact n5863_0_0j10
private theorem n5864_0_0j0 : SpanFeatureComponent (atomOwner ⟨5864,by decide⟩) 129 (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5864_0_0v (by simp) n5864_0_0t0
private theorem n5864_0_0j1 : SpanFeatureComponent (atomOwner ⟨5864,by decide⟩) 129 (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5864_0_0v (by simp) n5864_0_0t1
private theorem n5864_0_0j2 : SpanFeatureComponent (atomOwner ⟨5864,by decide⟩) 129 (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5864_0_0v (by simp) n5864_0_0t2
private theorem n5864_0_0j3 : SpanFeatureComponent (atomOwner ⟨5864,by decide⟩) 129 (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5864_0_0v (by simp) n5864_0_0t3
private theorem n5864_0_0j5 : SpanFeatureComponent (atomOwner ⟨5864,by decide⟩) 129 (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5864_0_0v (by simp) n5864_0_0t5
private theorem n5864_0_0j6 : SpanFeatureComponent (atomOwner ⟨5864,by decide⟩) 129 (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5864_0_0v (fun _ => activeSpan129) n5864_0_0t6
private theorem n5864_0_0j7 : SpanFeatureComponent (atomOwner ⟨5864,by decide⟩) 129 (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5864_0_0v (by simp) n5864_0_0t7
private theorem n5864_0_0j8 : SpanFeatureComponent (atomOwner ⟨5864,by decide⟩) 129 (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5864_0_0v (by simp) n5864_0_0t8
private theorem n5864_0_0j9 : SpanFeatureComponent (atomOwner ⟨5864,by decide⟩) 129 (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5864_0_0v (by simp) n5864_0_0t9
private theorem n5864_0_0j4 : SpanFeatureComponent (atomOwner ⟨5864,by decide⟩) 129 (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5864_valid endpointValue5865_valid endpointPass5864_4
private theorem n5864_0_0j10 : SpanFeatureComponent (atomOwner ⟨5864,by decide⟩) 129 (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5864_valid endpointValue5865_valid endpointPass5864_10
theorem atomReplay5864 : Numerics.SpanFeatureBounds (atomOwner ⟨5864,by decide⟩) (atomSpan ⟨5864,by decide⟩) (atomLeft ⟨5864,by decide⟩) (atomRight ⟨5864,by decide⟩) := by
  have hs : atomSpan ⟨5864,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5864,by decide⟩ = (⟨5870465251,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5864,by decide⟩ = (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5864_0_0j0
  · exact n5864_0_0j1
  · exact n5864_0_0j2
  · exact n5864_0_0j3
  · exact n5864_0_0j4
  · exact n5864_0_0j5
  · exact n5864_0_0j6
  · exact n5864_0_0j7
  · exact n5864_0_0j8
  · exact n5864_0_0j9
  · exact n5864_0_0j10
private theorem n5865_0_0j0 : SpanFeatureComponent (atomOwner ⟨5865,by decide⟩) 129 (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5865_0_0v (by simp) n5865_0_0t0
private theorem n5865_0_0j1 : SpanFeatureComponent (atomOwner ⟨5865,by decide⟩) 129 (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5865_0_0v (by simp) n5865_0_0t1
private theorem n5865_0_0j2 : SpanFeatureComponent (atomOwner ⟨5865,by decide⟩) 129 (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5865_0_0v (by simp) n5865_0_0t2
private theorem n5865_0_0j3 : SpanFeatureComponent (atomOwner ⟨5865,by decide⟩) 129 (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5865_0_0v (by simp) n5865_0_0t3
private theorem n5865_0_0j5 : SpanFeatureComponent (atomOwner ⟨5865,by decide⟩) 129 (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5865_0_0v (by simp) n5865_0_0t5
private theorem n5865_0_0j6 : SpanFeatureComponent (atomOwner ⟨5865,by decide⟩) 129 (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5865_0_0v (fun _ => activeSpan129) n5865_0_0t6
private theorem n5865_0_0j7 : SpanFeatureComponent (atomOwner ⟨5865,by decide⟩) 129 (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5865_0_0v (by simp) n5865_0_0t7
private theorem n5865_0_0j8 : SpanFeatureComponent (atomOwner ⟨5865,by decide⟩) 129 (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5865_0_0v (by simp) n5865_0_0t8
private theorem n5865_0_0j9 : SpanFeatureComponent (atomOwner ⟨5865,by decide⟩) 129 (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5865_0_0v (by simp) n5865_0_0t9
private theorem n5865_0_0j4 : SpanFeatureComponent (atomOwner ⟨5865,by decide⟩) 129 (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5865_valid endpointValue5866_valid endpointPass5865_4
private theorem n5865_0_0j10 : SpanFeatureComponent (atomOwner ⟨5865,by decide⟩) 129 (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5865_valid endpointValue5866_valid endpointPass5865_10
theorem atomReplay5865 : Numerics.SpanFeatureBounds (atomOwner ⟨5865,by decide⟩) (atomSpan ⟨5865,by decide⟩) (atomLeft ⟨5865,by decide⟩) (atomRight ⟨5865,by decide⟩) := by
  have hs : atomSpan ⟨5865,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5865,by decide⟩ = (⟨3669095159,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5865,by decide⟩ = (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5865_0_0j0
  · exact n5865_0_0j1
  · exact n5865_0_0j2
  · exact n5865_0_0j3
  · exact n5865_0_0j4
  · exact n5865_0_0j5
  · exact n5865_0_0j6
  · exact n5865_0_0j7
  · exact n5865_0_0j8
  · exact n5865_0_0j9
  · exact n5865_0_0j10
private theorem n5866_0_0j0 : SpanFeatureComponent (atomOwner ⟨5866,by decide⟩) 129 (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) (⟨18346019,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5866_0_0v (by simp) n5866_0_0t0
private theorem n5866_0_0j1 : SpanFeatureComponent (atomOwner ⟨5866,by decide⟩) 129 (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) (⟨18346019,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5866_0_0v (by simp) n5866_0_0t1
private theorem n5866_0_0j2 : SpanFeatureComponent (atomOwner ⟨5866,by decide⟩) 129 (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) (⟨18346019,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5866_0_0v (by simp) n5866_0_0t2
private theorem n5866_0_0j3 : SpanFeatureComponent (atomOwner ⟨5866,by decide⟩) 129 (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) (⟨18346019,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5866_0_0v (by simp) n5866_0_0t3
private theorem n5866_0_0j5 : SpanFeatureComponent (atomOwner ⟨5866,by decide⟩) 129 (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) (⟨18346019,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5866_0_0v (by simp) n5866_0_0t5
private theorem n5866_0_0j6 : SpanFeatureComponent (atomOwner ⟨5866,by decide⟩) 129 (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) (⟨18346019,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5866_0_0v (fun _ => activeSpan129) n5866_0_0t6
private theorem n5866_0_0j7 : SpanFeatureComponent (atomOwner ⟨5866,by decide⟩) 129 (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) (⟨18346019,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5866_0_0v (by simp) n5866_0_0t7
private theorem n5866_0_0j8 : SpanFeatureComponent (atomOwner ⟨5866,by decide⟩) 129 (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) (⟨18346019,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5866_0_0v (by simp) n5866_0_0t8
private theorem n5866_0_0j9 : SpanFeatureComponent (atomOwner ⟨5866,by decide⟩) 129 (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) (⟨18346019,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5866_0_0v (by simp) n5866_0_0t9
private theorem n5866_0_0j4 : SpanFeatureComponent (atomOwner ⟨5866,by decide⟩) 129 (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) (⟨18346019,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5866_valid endpointValue5867_valid endpointPass5866_4
private theorem n5866_0_0j10 : SpanFeatureComponent (atomOwner ⟨5866,by decide⟩) 129 (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) (⟨18346019,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5866_valid endpointValue5867_valid endpointPass5866_10
theorem atomReplay5866 : Numerics.SpanFeatureBounds (atomOwner ⟨5866,by decide⟩) (atomSpan ⟨5866,by decide⟩) (atomLeft ⟨5866,by decide⟩) (atomRight ⟨5866,by decide⟩) := by
  have hs : atomSpan ⟨5866,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5866,by decide⟩ = (⟨1087155407,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5866,by decide⟩ = (⟨18346019,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5866_0_0j0
  · exact n5866_0_0j1
  · exact n5866_0_0j2
  · exact n5866_0_0j3
  · exact n5866_0_0j4
  · exact n5866_0_0j5
  · exact n5866_0_0j6
  · exact n5866_0_0j7
  · exact n5866_0_0j8
  · exact n5866_0_0j9
  · exact n5866_0_0j10
private theorem n5867_0_0j0 : SpanFeatureComponent (atomOwner ⟨5867,by decide⟩) 129 (⟨18346019,28311552,by decide,by decide⟩ : ℚ) (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5867_0_0v (by simp) n5867_0_0t0
private theorem n5867_0_0j1 : SpanFeatureComponent (atomOwner ⟨5867,by decide⟩) 129 (⟨18346019,28311552,by decide,by decide⟩ : ℚ) (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5867_0_0v (by simp) n5867_0_0t1
private theorem n5867_0_0j2 : SpanFeatureComponent (atomOwner ⟨5867,by decide⟩) 129 (⟨18346019,28311552,by decide,by decide⟩ : ℚ) (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5867_0_0v (by simp) n5867_0_0t2
private theorem n5867_0_0j3 : SpanFeatureComponent (atomOwner ⟨5867,by decide⟩) 129 (⟨18346019,28311552,by decide,by decide⟩ : ℚ) (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5867_0_0v (by simp) n5867_0_0t3
private theorem n5867_0_0j5 : SpanFeatureComponent (atomOwner ⟨5867,by decide⟩) 129 (⟨18346019,28311552,by decide,by decide⟩ : ℚ) (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5867_0_0v (by simp) n5867_0_0t5
private theorem n5867_0_0j6 : SpanFeatureComponent (atomOwner ⟨5867,by decide⟩) 129 (⟨18346019,28311552,by decide,by decide⟩ : ℚ) (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5867_0_0v (fun _ => activeSpan129) n5867_0_0t6
private theorem n5867_0_0j7 : SpanFeatureComponent (atomOwner ⟨5867,by decide⟩) 129 (⟨18346019,28311552,by decide,by decide⟩ : ℚ) (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5867_0_0v (by simp) n5867_0_0t7
private theorem n5867_0_0j8 : SpanFeatureComponent (atomOwner ⟨5867,by decide⟩) 129 (⟨18346019,28311552,by decide,by decide⟩ : ℚ) (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5867_0_0v (by simp) n5867_0_0t8
private theorem n5867_0_0j9 : SpanFeatureComponent (atomOwner ⟨5867,by decide⟩) 129 (⟨18346019,28311552,by decide,by decide⟩ : ℚ) (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5867_0_0v (by simp) n5867_0_0t9
private theorem n5867_0_0j4 : SpanFeatureComponent (atomOwner ⟨5867,by decide⟩) 129 (⟨18346019,28311552,by decide,by decide⟩ : ℚ) (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5867_valid endpointValue5868_valid endpointPass5867_4
private theorem n5867_0_0j10 : SpanFeatureComponent (atomOwner ⟨5867,by decide⟩) 129 (⟨18346019,28311552,by decide,by decide⟩ : ℚ) (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5867_valid endpointValue5868_valid endpointPass5867_10
theorem atomReplay5867 : Numerics.SpanFeatureBounds (atomOwner ⟨5867,by decide⟩) (atomSpan ⟨5867,by decide⟩) (atomLeft ⟨5867,by decide⟩) (atomRight ⟨5867,by decide⟩) := by
  have hs : atomSpan ⟨5867,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5867,by decide⟩ = (⟨18346019,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5867,by decide⟩ = (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5867_0_0j0
  · exact n5867_0_0j1
  · exact n5867_0_0j2
  · exact n5867_0_0j3
  · exact n5867_0_0j4
  · exact n5867_0_0j5
  · exact n5867_0_0j6
  · exact n5867_0_0j7
  · exact n5867_0_0j8
  · exact n5867_0_0j9
  · exact n5867_0_0j10
private theorem n5868_0_0j0 : SpanFeatureComponent (atomOwner ⟨5868,by decide⟩) 129 (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) (⟨27180091,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5868_0_0v (by simp) n5868_0_0t0
private theorem n5868_0_0j1 : SpanFeatureComponent (atomOwner ⟨5868,by decide⟩) 129 (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) (⟨27180091,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5868_0_0v (by simp) n5868_0_0t1
private theorem n5868_0_0j2 : SpanFeatureComponent (atomOwner ⟨5868,by decide⟩) 129 (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) (⟨27180091,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5868_0_0v (by simp) n5868_0_0t2
private theorem n5868_0_0j3 : SpanFeatureComponent (atomOwner ⟨5868,by decide⟩) 129 (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) (⟨27180091,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5868_0_0v (by simp) n5868_0_0t3
private theorem n5868_0_0j5 : SpanFeatureComponent (atomOwner ⟨5868,by decide⟩) 129 (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) (⟨27180091,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5868_0_0v (by simp) n5868_0_0t5
private theorem n5868_0_0j6 : SpanFeatureComponent (atomOwner ⟨5868,by decide⟩) 129 (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) (⟨27180091,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5868_0_0v (fun _ => activeSpan129) n5868_0_0t6
private theorem n5868_0_0j7 : SpanFeatureComponent (atomOwner ⟨5868,by decide⟩) 129 (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) (⟨27180091,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5868_0_0v (by simp) n5868_0_0t7
private theorem n5868_0_0j8 : SpanFeatureComponent (atomOwner ⟨5868,by decide⟩) 129 (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) (⟨27180091,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5868_0_0v (by simp) n5868_0_0t8
private theorem n5868_0_0j9 : SpanFeatureComponent (atomOwner ⟨5868,by decide⟩) 129 (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) (⟨27180091,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5868_0_0v (by simp) n5868_0_0t9
private theorem n5868_0_0j4 : SpanFeatureComponent (atomOwner ⟨5868,by decide⟩) 129 (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) (⟨27180091,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5868_valid endpointValue5869_valid endpointPass5868_4
private theorem n5868_0_0j10 : SpanFeatureComponent (atomOwner ⟨5868,by decide⟩) 129 (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) (⟨27180091,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5868_valid endpointValue5869_valid endpointPass5868_10
theorem atomReplay5868 : Numerics.SpanFeatureBounds (atomOwner ⟨5868,by decide⟩) (atomSpan ⟨5868,by decide⟩) (atomLeft ⟨5868,by decide⟩) (atomRight ⟨5868,by decide⟩) := by
  have hs : atomSpan ⟨5868,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5868,by decide⟩ = (⟨29354064499,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5868,by decide⟩ = (⟨27180091,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5868_0_0j0
  · exact n5868_0_0j1
  · exact n5868_0_0j2
  · exact n5868_0_0j3
  · exact n5868_0_0j4
  · exact n5868_0_0j5
  · exact n5868_0_0j6
  · exact n5868_0_0j7
  · exact n5868_0_0j8
  · exact n5868_0_0j9
  · exact n5868_0_0j10
private theorem n5869_0_0j0 : SpanFeatureComponent (atomOwner ⟨5869,by decide⟩) 129 (⟨27180091,41943040,by decide,by decide⟩ : ℚ) (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5869_0_0v (by simp) n5869_0_0t0
private theorem n5869_0_0j1 : SpanFeatureComponent (atomOwner ⟨5869,by decide⟩) 129 (⟨27180091,41943040,by decide,by decide⟩ : ℚ) (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5869_0_0v (by simp) n5869_0_0t1
private theorem n5869_0_0j2 : SpanFeatureComponent (atomOwner ⟨5869,by decide⟩) 129 (⟨27180091,41943040,by decide,by decide⟩ : ℚ) (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5869_0_0v (by simp) n5869_0_0t2
private theorem n5869_0_0j3 : SpanFeatureComponent (atomOwner ⟨5869,by decide⟩) 129 (⟨27180091,41943040,by decide,by decide⟩ : ℚ) (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5869_0_0v (by simp) n5869_0_0t3
private theorem n5869_0_0j5 : SpanFeatureComponent (atomOwner ⟨5869,by decide⟩) 129 (⟨27180091,41943040,by decide,by decide⟩ : ℚ) (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5869_0_0v (by simp) n5869_0_0t5
private theorem n5869_0_0j6 : SpanFeatureComponent (atomOwner ⟨5869,by decide⟩) 129 (⟨27180091,41943040,by decide,by decide⟩ : ℚ) (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5869_0_0v (fun _ => activeSpan129) n5869_0_0t6
private theorem n5869_0_0j7 : SpanFeatureComponent (atomOwner ⟨5869,by decide⟩) 129 (⟨27180091,41943040,by decide,by decide⟩ : ℚ) (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5869_0_0v (by simp) n5869_0_0t7
private theorem n5869_0_0j8 : SpanFeatureComponent (atomOwner ⟨5869,by decide⟩) 129 (⟨27180091,41943040,by decide,by decide⟩ : ℚ) (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5869_0_0v (by simp) n5869_0_0t8
private theorem n5869_0_0j9 : SpanFeatureComponent (atomOwner ⟨5869,by decide⟩) 129 (⟨27180091,41943040,by decide,by decide⟩ : ℚ) (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5869_0_0v (by simp) n5869_0_0t9
private theorem n5869_0_0j4 : SpanFeatureComponent (atomOwner ⟨5869,by decide⟩) 129 (⟨27180091,41943040,by decide,by decide⟩ : ℚ) (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5869_valid endpointValue5870_valid endpointPass5869_4
private theorem n5869_0_0j10 : SpanFeatureComponent (atomOwner ⟨5869,by decide⟩) 129 (⟨27180091,41943040,by decide,by decide⟩ : ℚ) (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5869_valid endpointValue5870_valid endpointPass5869_10
theorem atomReplay5869 : Numerics.SpanFeatureBounds (atomOwner ⟨5869,by decide⟩) (atomSpan ⟨5869,by decide⟩) (atomLeft ⟨5869,by decide⟩) (atomRight ⟨5869,by decide⟩) := by
  have hs : atomSpan ⟨5869,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5869,by decide⟩ = (⟨27180091,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5869,by decide⟩ = (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5869_0_0j0
  · exact n5869_0_0j1
  · exact n5869_0_0j2
  · exact n5869_0_0j3
  · exact n5869_0_0j4
  · exact n5869_0_0j5
  · exact n5869_0_0j6
  · exact n5869_0_0j7
  · exact n5869_0_0j8
  · exact n5869_0_0j9
  · exact n5869_0_0j10
private theorem n5870_0_0j0 : SpanFeatureComponent (atomOwner ⟨5870,by decide⟩) 129 (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) (⟨57334697,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5870_0_0v (by simp) n5870_0_0t0
private theorem n5870_0_0j1 : SpanFeatureComponent (atomOwner ⟨5870,by decide⟩) 129 (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) (⟨57334697,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5870_0_0v (by simp) n5870_0_0t1
private theorem n5870_0_0j2 : SpanFeatureComponent (atomOwner ⟨5870,by decide⟩) 129 (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) (⟨57334697,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5870_0_0v (by simp) n5870_0_0t2
private theorem n5870_0_0j3 : SpanFeatureComponent (atomOwner ⟨5870,by decide⟩) 129 (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) (⟨57334697,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5870_0_0v (by simp) n5870_0_0t3
private theorem n5870_0_0j5 : SpanFeatureComponent (atomOwner ⟨5870,by decide⟩) 129 (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) (⟨57334697,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5870_0_0v (by simp) n5870_0_0t5
private theorem n5870_0_0j6 : SpanFeatureComponent (atomOwner ⟨5870,by decide⟩) 129 (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) (⟨57334697,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5870_0_0v (fun _ => activeSpan129) n5870_0_0t6
private theorem n5870_0_0j7 : SpanFeatureComponent (atomOwner ⟨5870,by decide⟩) 129 (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) (⟨57334697,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5870_0_0v (by simp) n5870_0_0t7
private theorem n5870_0_0j8 : SpanFeatureComponent (atomOwner ⟨5870,by decide⟩) 129 (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) (⟨57334697,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5870_0_0v (by simp) n5870_0_0t8
private theorem n5870_0_0j9 : SpanFeatureComponent (atomOwner ⟨5870,by decide⟩) 129 (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) (⟨57334697,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5870_0_0v (by simp) n5870_0_0t9
private theorem n5870_0_0j4 : SpanFeatureComponent (atomOwner ⟨5870,by decide⟩) 129 (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) (⟨57334697,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5870_valid endpointValue5871_valid endpointPass5870_4
private theorem n5870_0_0j10 : SpanFeatureComponent (atomOwner ⟨5870,by decide⟩) 129 (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) (⟨57334697,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5870_valid endpointValue5871_valid endpointPass5870_10
theorem atomReplay5870 : Numerics.SpanFeatureBounds (atomOwner ⟨5870,by decide⟩) (atomSpan ⟨5870,by decide⟩) (atomLeft ⟨5870,by decide⟩) (atomRight ⟨5870,by decide⟩) := by
  have hs : atomSpan ⟨5870,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5870,by decide⟩ = (⟨29354931737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5870,by decide⟩ = (⟨57334697,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5870_0_0j0
  · exact n5870_0_0j1
  · exact n5870_0_0j2
  · exact n5870_0_0j3
  · exact n5870_0_0j4
  · exact n5870_0_0j5
  · exact n5870_0_0j6
  · exact n5870_0_0j7
  · exact n5870_0_0j8
  · exact n5870_0_0j9
  · exact n5870_0_0j10
private theorem n5871_0_0j0 : SpanFeatureComponent (atomOwner ⟨5871,by decide⟩) 129 (⟨57334697,88473600,by decide,by decide⟩ : ℚ) (⟨217450353,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5871_0_0v (by simp) n5871_0_0t0
private theorem n5871_0_0j1 : SpanFeatureComponent (atomOwner ⟨5871,by decide⟩) 129 (⟨57334697,88473600,by decide,by decide⟩ : ℚ) (⟨217450353,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5871_0_0v (by simp) n5871_0_0t1
private theorem n5871_0_0j2 : SpanFeatureComponent (atomOwner ⟨5871,by decide⟩) 129 (⟨57334697,88473600,by decide,by decide⟩ : ℚ) (⟨217450353,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5871_0_0v (by simp) n5871_0_0t2
private theorem n5871_0_0j3 : SpanFeatureComponent (atomOwner ⟨5871,by decide⟩) 129 (⟨57334697,88473600,by decide,by decide⟩ : ℚ) (⟨217450353,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5871_0_0v (by simp) n5871_0_0t3
private theorem n5871_0_0j5 : SpanFeatureComponent (atomOwner ⟨5871,by decide⟩) 129 (⟨57334697,88473600,by decide,by decide⟩ : ℚ) (⟨217450353,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5871_0_0v (by simp) n5871_0_0t5
private theorem n5871_0_0j6 : SpanFeatureComponent (atomOwner ⟨5871,by decide⟩) 129 (⟨57334697,88473600,by decide,by decide⟩ : ℚ) (⟨217450353,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5871_0_0v (fun _ => activeSpan129) n5871_0_0t6
private theorem n5871_0_0j7 : SpanFeatureComponent (atomOwner ⟨5871,by decide⟩) 129 (⟨57334697,88473600,by decide,by decide⟩ : ℚ) (⟨217450353,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5871_0_0v (by simp) n5871_0_0t7
private theorem n5871_0_0j8 : SpanFeatureComponent (atomOwner ⟨5871,by decide⟩) 129 (⟨57334697,88473600,by decide,by decide⟩ : ℚ) (⟨217450353,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5871_0_0v (by simp) n5871_0_0t8
private theorem n5871_0_0j9 : SpanFeatureComponent (atomOwner ⟨5871,by decide⟩) 129 (⟨57334697,88473600,by decide,by decide⟩ : ℚ) (⟨217450353,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5871_0_0v (by simp) n5871_0_0t9
private theorem n5871_0_0j4 : SpanFeatureComponent (atomOwner ⟨5871,by decide⟩) 129 (⟨57334697,88473600,by decide,by decide⟩ : ℚ) (⟨217450353,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5871_valid endpointValue5872_valid endpointPass5871_4
private theorem n5871_0_0j10 : SpanFeatureComponent (atomOwner ⟨5871,by decide⟩) 129 (⟨57334697,88473600,by decide,by decide⟩ : ℚ) (⟨217450353,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5871_valid endpointValue5872_valid endpointPass5871_10
theorem atomReplay5871 : Numerics.SpanFeatureBounds (atomOwner ⟨5871,by decide⟩) (atomSpan ⟨5871,by decide⟩) (atomLeft ⟨5871,by decide⟩) (atomRight ⟨5871,by decide⟩) := by
  have hs : atomSpan ⟨5871,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5871,by decide⟩ = (⟨57334697,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5871,by decide⟩ = (⟨217450353,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5871_0_0j0
  · exact n5871_0_0j1
  · exact n5871_0_0j2
  · exact n5871_0_0j3
  · exact n5871_0_0j4
  · exact n5871_0_0j5
  · exact n5871_0_0j6
  · exact n5871_0_0j7
  · exact n5871_0_0j8
  · exact n5871_0_0j9
  · exact n5871_0_0j10
private theorem n5872_0_0j0 : SpanFeatureComponent (atomOwner ⟨5872,by decide⟩) 129 (⟨217450353,335544320,by decide,by decide⟩ : ℚ) (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5872_0_0v (by simp) n5872_0_0t0
private theorem n5872_0_0j1 : SpanFeatureComponent (atomOwner ⟨5872,by decide⟩) 129 (⟨217450353,335544320,by decide,by decide⟩ : ℚ) (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5872_0_0v (by simp) n5872_0_0t1
private theorem n5872_0_0j2 : SpanFeatureComponent (atomOwner ⟨5872,by decide⟩) 129 (⟨217450353,335544320,by decide,by decide⟩ : ℚ) (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5872_0_0v (by simp) n5872_0_0t2
private theorem n5872_0_0j3 : SpanFeatureComponent (atomOwner ⟨5872,by decide⟩) 129 (⟨217450353,335544320,by decide,by decide⟩ : ℚ) (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5872_0_0v (by simp) n5872_0_0t3
private theorem n5872_0_0j5 : SpanFeatureComponent (atomOwner ⟨5872,by decide⟩) 129 (⟨217450353,335544320,by decide,by decide⟩ : ℚ) (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5872_0_0v (by simp) n5872_0_0t5
private theorem n5872_0_0j6 : SpanFeatureComponent (atomOwner ⟨5872,by decide⟩) 129 (⟨217450353,335544320,by decide,by decide⟩ : ℚ) (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5872_0_0v (fun _ => activeSpan129) n5872_0_0t6
private theorem n5872_0_0j7 : SpanFeatureComponent (atomOwner ⟨5872,by decide⟩) 129 (⟨217450353,335544320,by decide,by decide⟩ : ℚ) (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5872_0_0v (by simp) n5872_0_0t7
private theorem n5872_0_0j8 : SpanFeatureComponent (atomOwner ⟨5872,by decide⟩) 129 (⟨217450353,335544320,by decide,by decide⟩ : ℚ) (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5872_0_0v (by simp) n5872_0_0t8
private theorem n5872_0_0j9 : SpanFeatureComponent (atomOwner ⟨5872,by decide⟩) 129 (⟨217450353,335544320,by decide,by decide⟩ : ℚ) (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5872_0_0v (by simp) n5872_0_0t9
private theorem n5872_0_0j4 : SpanFeatureComponent (atomOwner ⟨5872,by decide⟩) 129 (⟨217450353,335544320,by decide,by decide⟩ : ℚ) (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5872_valid endpointValue5873_valid endpointPass5872_4
private theorem n5872_0_0j10 : SpanFeatureComponent (atomOwner ⟨5872,by decide⟩) 129 (⟨217450353,335544320,by decide,by decide⟩ : ℚ) (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5872_valid endpointValue5873_valid endpointPass5872_10
theorem atomReplay5872 : Numerics.SpanFeatureBounds (atomOwner ⟨5872,by decide⟩) (atomSpan ⟨5872,by decide⟩) (atomLeft ⟨5872,by decide⟩) (atomRight ⟨5872,by decide⟩) := by
  have hs : atomSpan ⟨5872,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5872,by decide⟩ = (⟨217450353,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5872,by decide⟩ = (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5872_0_0j0
  · exact n5872_0_0j1
  · exact n5872_0_0j2
  · exact n5872_0_0j3
  · exact n5872_0_0j4
  · exact n5872_0_0j5
  · exact n5872_0_0j6
  · exact n5872_0_0j7
  · exact n5872_0_0j8
  · exact n5872_0_0j9
  · exact n5872_0_0j10
private theorem n5873_0_0j0 : SpanFeatureComponent (atomOwner ⟨5873,by decide⟩) 129 (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5873_0_0v (by simp) n5873_0_0t0
private theorem n5873_0_0j1 : SpanFeatureComponent (atomOwner ⟨5873,by decide⟩) 129 (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5873_0_0v (by simp) n5873_0_0t1
private theorem n5873_0_0j2 : SpanFeatureComponent (atomOwner ⟨5873,by decide⟩) 129 (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5873_0_0v (by simp) n5873_0_0t2
private theorem n5873_0_0j3 : SpanFeatureComponent (atomOwner ⟨5873,by decide⟩) 129 (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5873_0_0v (by simp) n5873_0_0t3
private theorem n5873_0_0j5 : SpanFeatureComponent (atomOwner ⟨5873,by decide⟩) 129 (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5873_0_0v (by simp) n5873_0_0t5
private theorem n5873_0_0j6 : SpanFeatureComponent (atomOwner ⟨5873,by decide⟩) 129 (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5873_0_0v (fun _ => activeSpan129) n5873_0_0t6
private theorem n5873_0_0j7 : SpanFeatureComponent (atomOwner ⟨5873,by decide⟩) 129 (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5873_0_0v (by simp) n5873_0_0t7
private theorem n5873_0_0j8 : SpanFeatureComponent (atomOwner ⟨5873,by decide⟩) 129 (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5873_0_0v (by simp) n5873_0_0t8
private theorem n5873_0_0j9 : SpanFeatureComponent (atomOwner ⟨5873,by decide⟩) 129 (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5873_0_0v (by simp) n5873_0_0t9
private theorem n5873_0_0j4 : SpanFeatureComponent (atomOwner ⟨5873,by decide⟩) 129 (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5873_valid endpointValue5874_valid endpointPass5873_4
private theorem n5873_0_0j10 : SpanFeatureComponent (atomOwner ⟨5873,by decide⟩) 129 (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5873_valid endpointValue5874_valid endpointPass5873_10
theorem atomReplay5873 : Numerics.SpanFeatureBounds (atomOwner ⟨5873,by decide⟩) (atomSpan ⟨5873,by decide⟩) (atomLeft ⟨5873,by decide⟩) (atomRight ⟨5873,by decide⟩) := by
  have hs : atomSpan ⟨5873,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5873,by decide⟩ = (⟨3669528763,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5873,by decide⟩ = (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5873_0_0j0
  · exact n5873_0_0j1
  · exact n5873_0_0j2
  · exact n5873_0_0j3
  · exact n5873_0_0j4
  · exact n5873_0_0j5
  · exact n5873_0_0j6
  · exact n5873_0_0j7
  · exact n5873_0_0j8
  · exact n5873_0_0j9
  · exact n5873_0_0j10
private theorem n5874_0_0j0 : SpanFeatureComponent (atomOwner ⟨5874,by decide⟩) 129 (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) (⟨16989059,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5874_0_0v (by simp) n5874_0_0t0
private theorem n5874_0_0j1 : SpanFeatureComponent (atomOwner ⟨5874,by decide⟩) 129 (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) (⟨16989059,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5874_0_0v (by simp) n5874_0_0t1
private theorem n5874_0_0j2 : SpanFeatureComponent (atomOwner ⟨5874,by decide⟩) 129 (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) (⟨16989059,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5874_0_0v (by simp) n5874_0_0t2
private theorem n5874_0_0j3 : SpanFeatureComponent (atomOwner ⟨5874,by decide⟩) 129 (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) (⟨16989059,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5874_0_0v (by simp) n5874_0_0t3
private theorem n5874_0_0j5 : SpanFeatureComponent (atomOwner ⟨5874,by decide⟩) 129 (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) (⟨16989059,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5874_0_0v (by simp) n5874_0_0t5
private theorem n5874_0_0j6 : SpanFeatureComponent (atomOwner ⟨5874,by decide⟩) 129 (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) (⟨16989059,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5874_0_0v (fun _ => activeSpan129) n5874_0_0t6
private theorem n5874_0_0j7 : SpanFeatureComponent (atomOwner ⟨5874,by decide⟩) 129 (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) (⟨16989059,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5874_0_0v (by simp) n5874_0_0t7
private theorem n5874_0_0j8 : SpanFeatureComponent (atomOwner ⟨5874,by decide⟩) 129 (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) (⟨16989059,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5874_0_0v (by simp) n5874_0_0t8
private theorem n5874_0_0j9 : SpanFeatureComponent (atomOwner ⟨5874,by decide⟩) 129 (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) (⟨16989059,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5874_0_0v (by simp) n5874_0_0t9
private theorem n5874_0_0j4 : SpanFeatureComponent (atomOwner ⟨5874,by decide⟩) 129 (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) (⟨16989059,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5874_valid endpointValue5875_valid endpointPass5874_4
private theorem n5874_0_0j10 : SpanFeatureComponent (atomOwner ⟨5874,by decide⟩) 129 (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) (⟨16989059,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5874_valid endpointValue5875_valid endpointPass5874_10
theorem atomReplay5874 : Numerics.SpanFeatureBounds (atomOwner ⟨5874,by decide⟩) (atomSpan ⟨5874,by decide⟩) (atomLeft ⟨5874,by decide⟩) (atomRight ⟨5874,by decide⟩) := by
  have hs : atomSpan ⟨5874,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5874,by decide⟩ = (⟨5871332441,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5874,by decide⟩ = (⟨16989059,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5874_0_0j0
  · exact n5874_0_0j1
  · exact n5874_0_0j2
  · exact n5874_0_0j3
  · exact n5874_0_0j4
  · exact n5874_0_0j5
  · exact n5874_0_0j6
  · exact n5874_0_0j7
  · exact n5874_0_0j8
  · exact n5874_0_0j9
  · exact n5874_0_0j10
private theorem n5875_0_0j0 : SpanFeatureComponent (atomOwner ⟨5875,by decide⟩) 129 (⟨16989059,26214400,by decide,by decide⟩ : ℚ) (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5875_0_0v (by simp) n5875_0_0t0
private theorem n5875_0_0j1 : SpanFeatureComponent (atomOwner ⟨5875,by decide⟩) 129 (⟨16989059,26214400,by decide,by decide⟩ : ℚ) (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5875_0_0v (by simp) n5875_0_0t1
private theorem n5875_0_0j2 : SpanFeatureComponent (atomOwner ⟨5875,by decide⟩) 129 (⟨16989059,26214400,by decide,by decide⟩ : ℚ) (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5875_0_0v (by simp) n5875_0_0t2
private theorem n5875_0_0j3 : SpanFeatureComponent (atomOwner ⟨5875,by decide⟩) 129 (⟨16989059,26214400,by decide,by decide⟩ : ℚ) (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5875_0_0v (by simp) n5875_0_0t3
private theorem n5875_0_0j5 : SpanFeatureComponent (atomOwner ⟨5875,by decide⟩) 129 (⟨16989059,26214400,by decide,by decide⟩ : ℚ) (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5875_0_0v (by simp) n5875_0_0t5
private theorem n5875_0_0j6 : SpanFeatureComponent (atomOwner ⟨5875,by decide⟩) 129 (⟨16989059,26214400,by decide,by decide⟩ : ℚ) (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5875_0_0v (fun _ => activeSpan129) n5875_0_0t6
private theorem n5875_0_0j7 : SpanFeatureComponent (atomOwner ⟨5875,by decide⟩) 129 (⟨16989059,26214400,by decide,by decide⟩ : ℚ) (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5875_0_0v (by simp) n5875_0_0t7
private theorem n5875_0_0j8 : SpanFeatureComponent (atomOwner ⟨5875,by decide⟩) 129 (⟨16989059,26214400,by decide,by decide⟩ : ℚ) (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5875_0_0v (by simp) n5875_0_0t8
private theorem n5875_0_0j9 : SpanFeatureComponent (atomOwner ⟨5875,by decide⟩) 129 (⟨16989059,26214400,by decide,by decide⟩ : ℚ) (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5875_0_0v (by simp) n5875_0_0t9
private theorem n5875_0_0j4 : SpanFeatureComponent (atomOwner ⟨5875,by decide⟩) 129 (⟨16989059,26214400,by decide,by decide⟩ : ℚ) (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5875_valid endpointValue5876_valid endpointPass5875_4
private theorem n5875_0_0j10 : SpanFeatureComponent (atomOwner ⟨5875,by decide⟩) 129 (⟨16989059,26214400,by decide,by decide⟩ : ℚ) (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5875_valid endpointValue5876_valid endpointPass5875_10
theorem atomReplay5875 : Numerics.SpanFeatureBounds (atomOwner ⟨5875,by decide⟩) (atomSpan ⟨5875,by decide⟩) (atomLeft ⟨5875,by decide⟩) (atomRight ⟨5875,by decide⟩) := by
  have hs : atomSpan ⟨5875,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5875,by decide⟩ = (⟨16989059,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5875,by decide⟩ = (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5875_0_0j0
  · exact n5875_0_0j1
  · exact n5875_0_0j2
  · exact n5875_0_0j3
  · exact n5875_0_0j4
  · exact n5875_0_0j5
  · exact n5875_0_0j6
  · exact n5875_0_0j7
  · exact n5875_0_0j8
  · exact n5875_0_0j9
  · exact n5875_0_0j10
private theorem n5876_0_0j0 : SpanFeatureComponent (atomOwner ⟨5876,by decide⟩) 129 (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5876_0_0v (by simp) n5876_0_0t0
private theorem n5876_0_0j1 : SpanFeatureComponent (atomOwner ⟨5876,by decide⟩) 129 (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5876_0_0v (by simp) n5876_0_0t1
private theorem n5876_0_0j2 : SpanFeatureComponent (atomOwner ⟨5876,by decide⟩) 129 (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5876_0_0v (by simp) n5876_0_0t2
private theorem n5876_0_0j3 : SpanFeatureComponent (atomOwner ⟨5876,by decide⟩) 129 (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5876_0_0v (by simp) n5876_0_0t3
private theorem n5876_0_0j5 : SpanFeatureComponent (atomOwner ⟨5876,by decide⟩) 129 (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5876_0_0v (by simp) n5876_0_0t5
private theorem n5876_0_0j6 : SpanFeatureComponent (atomOwner ⟨5876,by decide⟩) 129 (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5876_0_0v (fun _ => activeSpan129) n5876_0_0t6
private theorem n5876_0_0j7 : SpanFeatureComponent (atomOwner ⟨5876,by decide⟩) 129 (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5876_0_0v (by simp) n5876_0_0t7
private theorem n5876_0_0j8 : SpanFeatureComponent (atomOwner ⟨5876,by decide⟩) 129 (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5876_0_0v (by simp) n5876_0_0t8
private theorem n5876_0_0j9 : SpanFeatureComponent (atomOwner ⟨5876,by decide⟩) 129 (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5876_0_0v (by simp) n5876_0_0t9
private theorem n5876_0_0j4 : SpanFeatureComponent (atomOwner ⟨5876,by decide⟩) 129 (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5876_valid endpointValue5877_valid endpointPass5876_4
private theorem n5876_0_0j10 : SpanFeatureComponent (atomOwner ⟨5876,by decide⟩) 129 (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5876_valid endpointValue5877_valid endpointPass5876_10
theorem atomReplay5876 : Numerics.SpanFeatureBounds (atomOwner ⟨5876,by decide⟩) (atomSpan ⟨5876,by decide⟩) (atomLeft ⟨5876,by decide⟩) (atomRight ⟨5876,by decide⟩) := by
  have hs : atomSpan ⟨5876,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5876,by decide⟩ = (⟨29357525339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5876,by decide⟩ = (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5876_0_0j0
  · exact n5876_0_0j1
  · exact n5876_0_0j2
  · exact n5876_0_0j3
  · exact n5876_0_0j4
  · exact n5876_0_0j5
  · exact n5876_0_0j6
  · exact n5876_0_0j7
  · exact n5876_0_0j8
  · exact n5876_0_0j9
  · exact n5876_0_0j10
private theorem n5877_0_0j0 : SpanFeatureComponent (atomOwner ⟨5877,by decide⟩) 129 (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5877_0_0v (by simp) n5877_0_0t0
private theorem n5877_0_0j1 : SpanFeatureComponent (atomOwner ⟨5877,by decide⟩) 129 (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5877_0_0v (by simp) n5877_0_0t1
private theorem n5877_0_0j2 : SpanFeatureComponent (atomOwner ⟨5877,by decide⟩) 129 (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5877_0_0v (by simp) n5877_0_0t2
private theorem n5877_0_0j3 : SpanFeatureComponent (atomOwner ⟨5877,by decide⟩) 129 (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5877_0_0v (by simp) n5877_0_0t3
private theorem n5877_0_0j5 : SpanFeatureComponent (atomOwner ⟨5877,by decide⟩) 129 (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5877_0_0v (by simp) n5877_0_0t5
private theorem n5877_0_0j6 : SpanFeatureComponent (atomOwner ⟨5877,by decide⟩) 129 (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5877_0_0v (fun _ => activeSpan129) n5877_0_0t6
private theorem n5877_0_0j7 : SpanFeatureComponent (atomOwner ⟨5877,by decide⟩) 129 (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5877_0_0v (by simp) n5877_0_0t7
private theorem n5877_0_0j8 : SpanFeatureComponent (atomOwner ⟨5877,by decide⟩) 129 (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5877_0_0v (by simp) n5877_0_0t8
private theorem n5877_0_0j9 : SpanFeatureComponent (atomOwner ⟨5877,by decide⟩) 129 (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5877_0_0v (by simp) n5877_0_0t9
private theorem n5877_0_0j4 : SpanFeatureComponent (atomOwner ⟨5877,by decide⟩) 129 (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5877_valid endpointValue5878_valid endpointPass5877_4
private theorem n5877_0_0j10 : SpanFeatureComponent (atomOwner ⟨5877,by decide⟩) 129 (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5877_valid endpointValue5878_valid endpointPass5877_10
theorem atomReplay5877 : Numerics.SpanFeatureBounds (atomOwner ⟨5877,by decide⟩) (atomSpan ⟨5877,by decide⟩) (atomLeft ⟨5877,by decide⟩) (atomRight ⟨5877,by decide⟩) := by
  have hs : atomSpan ⟨5877,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5877,by decide⟩ = (⟨733948909,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5877,by decide⟩ = (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5877_0_0j0
  · exact n5877_0_0j1
  · exact n5877_0_0j2
  · exact n5877_0_0j3
  · exact n5877_0_0j4
  · exact n5877_0_0j5
  · exact n5877_0_0j6
  · exact n5877_0_0j7
  · exact n5877_0_0j8
  · exact n5877_0_0j9
  · exact n5877_0_0j10
private theorem n5878_0_0j0 : SpanFeatureComponent (atomOwner ⟨5878,by decide⟩) 129 (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) (⟨22399,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5878_0_0v (by simp) n5878_0_0t0
private theorem n5878_0_0j1 : SpanFeatureComponent (atomOwner ⟨5878,by decide⟩) 129 (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) (⟨22399,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5878_0_0v (by simp) n5878_0_0t1
private theorem n5878_0_0j2 : SpanFeatureComponent (atomOwner ⟨5878,by decide⟩) 129 (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) (⟨22399,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5878_0_0v (by simp) n5878_0_0t2
private theorem n5878_0_0j3 : SpanFeatureComponent (atomOwner ⟨5878,by decide⟩) 129 (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) (⟨22399,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5878_0_0v (by simp) n5878_0_0t3
private theorem n5878_0_0j5 : SpanFeatureComponent (atomOwner ⟨5878,by decide⟩) 129 (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) (⟨22399,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5878_0_0v (by simp) n5878_0_0t5
private theorem n5878_0_0j6 : SpanFeatureComponent (atomOwner ⟨5878,by decide⟩) 129 (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) (⟨22399,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5878_0_0v (fun _ => activeSpan129) n5878_0_0t6
private theorem n5878_0_0j7 : SpanFeatureComponent (atomOwner ⟨5878,by decide⟩) 129 (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) (⟨22399,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5878_0_0v (by simp) n5878_0_0t7
private theorem n5878_0_0j8 : SpanFeatureComponent (atomOwner ⟨5878,by decide⟩) 129 (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) (⟨22399,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5878_0_0v (by simp) n5878_0_0t8
private theorem n5878_0_0j9 : SpanFeatureComponent (atomOwner ⟨5878,by decide⟩) 129 (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) (⟨22399,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5878_0_0v (by simp) n5878_0_0t9
private theorem n5878_0_0j4 : SpanFeatureComponent (atomOwner ⟨5878,by decide⟩) 129 (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) (⟨22399,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5878_valid endpointValue5879_valid endpointPass5878_4
private theorem n5878_0_0j10 : SpanFeatureComponent (atomOwner ⟨5878,by decide⟩) 129 (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) (⟨22399,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5878_valid endpointValue5879_valid endpointPass5878_10
theorem atomReplay5878 : Numerics.SpanFeatureBounds (atomOwner ⟨5878,by decide⟩) (atomSpan ⟨5878,by decide⟩) (atomLeft ⟨5878,by decide⟩) (atomRight ⟨5878,by decide⟩) := by
  have hs : atomSpan ⟨5878,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5878,by decide⟩ = (⟨1087347667,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5878,by decide⟩ = (⟨22399,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5878_0_0j0
  · exact n5878_0_0j1
  · exact n5878_0_0j2
  · exact n5878_0_0j3
  · exact n5878_0_0j4
  · exact n5878_0_0j5
  · exact n5878_0_0j6
  · exact n5878_0_0j7
  · exact n5878_0_0j8
  · exact n5878_0_0j9
  · exact n5878_0_0j10
private theorem n5879_0_0j0 : SpanFeatureComponent (atomOwner ⟨5879,by decide⟩) 129 (⟨22399,34560,by decide,by decide⟩ : ℚ) (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5879_0_0v (by simp) n5879_0_0t0
private theorem n5879_0_0j1 : SpanFeatureComponent (atomOwner ⟨5879,by decide⟩) 129 (⟨22399,34560,by decide,by decide⟩ : ℚ) (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5879_0_0v (by simp) n5879_0_0t1
private theorem n5879_0_0j2 : SpanFeatureComponent (atomOwner ⟨5879,by decide⟩) 129 (⟨22399,34560,by decide,by decide⟩ : ℚ) (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5879_0_0v (by simp) n5879_0_0t2
private theorem n5879_0_0j3 : SpanFeatureComponent (atomOwner ⟨5879,by decide⟩) 129 (⟨22399,34560,by decide,by decide⟩ : ℚ) (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5879_0_0v (by simp) n5879_0_0t3
private theorem n5879_0_0j5 : SpanFeatureComponent (atomOwner ⟨5879,by decide⟩) 129 (⟨22399,34560,by decide,by decide⟩ : ℚ) (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5879_0_0v (by simp) n5879_0_0t5
private theorem n5879_0_0j6 : SpanFeatureComponent (atomOwner ⟨5879,by decide⟩) 129 (⟨22399,34560,by decide,by decide⟩ : ℚ) (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5879_0_0v (fun _ => activeSpan129) n5879_0_0t6
private theorem n5879_0_0j7 : SpanFeatureComponent (atomOwner ⟨5879,by decide⟩) 129 (⟨22399,34560,by decide,by decide⟩ : ℚ) (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5879_0_0v (by simp) n5879_0_0t7
private theorem n5879_0_0j8 : SpanFeatureComponent (atomOwner ⟨5879,by decide⟩) 129 (⟨22399,34560,by decide,by decide⟩ : ℚ) (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5879_0_0v (by simp) n5879_0_0t8
private theorem n5879_0_0j9 : SpanFeatureComponent (atomOwner ⟨5879,by decide⟩) 129 (⟨22399,34560,by decide,by decide⟩ : ℚ) (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5879_0_0v (by simp) n5879_0_0t9
private theorem n5879_0_0j4 : SpanFeatureComponent (atomOwner ⟨5879,by decide⟩) 129 (⟨22399,34560,by decide,by decide⟩ : ℚ) (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5879_valid endpointValue5880_valid endpointPass5879_4
private theorem n5879_0_0j10 : SpanFeatureComponent (atomOwner ⟨5879,by decide⟩) 129 (⟨22399,34560,by decide,by decide⟩ : ℚ) (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5879_valid endpointValue5880_valid endpointPass5879_10
theorem atomReplay5879 : Numerics.SpanFeatureBounds (atomOwner ⟨5879,by decide⟩) (atomSpan ⟨5879,by decide⟩) (atomLeft ⟨5879,by decide⟩) (atomRight ⟨5879,by decide⟩) := by
  have hs : atomSpan ⟨5879,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5879,by decide⟩ = (⟨22399,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5879,by decide⟩ = (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5879_0_0j0
  · exact n5879_0_0j1
  · exact n5879_0_0j2
  · exact n5879_0_0j3
  · exact n5879_0_0j4
  · exact n5879_0_0j5
  · exact n5879_0_0j6
  · exact n5879_0_0j7
  · exact n5879_0_0j8
  · exact n5879_0_0j9
  · exact n5879_0_0j10
private theorem n5880_0_0j0 : SpanFeatureComponent (atomOwner ⟨5880,by decide⟩) 129 (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) (⟨135924429,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5880_0_0v (by simp) n5880_0_0t0
private theorem n5880_0_0j1 : SpanFeatureComponent (atomOwner ⟨5880,by decide⟩) 129 (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) (⟨135924429,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5880_0_0v (by simp) n5880_0_0t1
private theorem n5880_0_0j2 : SpanFeatureComponent (atomOwner ⟨5880,by decide⟩) 129 (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) (⟨135924429,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5880_0_0v (by simp) n5880_0_0t2
private theorem n5880_0_0j3 : SpanFeatureComponent (atomOwner ⟨5880,by decide⟩) 129 (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) (⟨135924429,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5880_0_0v (by simp) n5880_0_0t3
private theorem n5880_0_0j5 : SpanFeatureComponent (atomOwner ⟨5880,by decide⟩) 129 (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) (⟨135924429,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5880_0_0v (by simp) n5880_0_0t5
private theorem n5880_0_0j6 : SpanFeatureComponent (atomOwner ⟨5880,by decide⟩) 129 (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) (⟨135924429,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5880_0_0v (fun _ => activeSpan129) n5880_0_0t6
private theorem n5880_0_0j7 : SpanFeatureComponent (atomOwner ⟨5880,by decide⟩) 129 (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) (⟨135924429,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5880_0_0v (by simp) n5880_0_0t7
private theorem n5880_0_0j8 : SpanFeatureComponent (atomOwner ⟨5880,by decide⟩) 129 (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) (⟨135924429,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5880_0_0v (by simp) n5880_0_0t8
private theorem n5880_0_0j9 : SpanFeatureComponent (atomOwner ⟨5880,by decide⟩) 129 (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) (⟨135924429,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5880_0_0v (by simp) n5880_0_0t9
private theorem n5880_0_0j4 : SpanFeatureComponent (atomOwner ⟨5880,by decide⟩) 129 (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) (⟨135924429,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5880_valid endpointValue5881_valid endpointPass5880_4
private theorem n5880_0_0j10 : SpanFeatureComponent (atomOwner ⟨5880,by decide⟩) 129 (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) (⟨135924429,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5880_valid endpointValue5881_valid endpointPass5880_10
theorem atomReplay5880 : Numerics.SpanFeatureBounds (atomOwner ⟨5880,by decide⟩) (atomSpan ⟨5880,by decide⟩) (atomLeft ⟨5880,by decide⟩) (atomRight ⟨5880,by decide⟩) := by
  have hs : atomSpan ⟨5880,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5880,by decide⟩ = (⟨29359247167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5880,by decide⟩ = (⟨135924429,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5880_0_0j0
  · exact n5880_0_0j1
  · exact n5880_0_0j2
  · exact n5880_0_0j3
  · exact n5880_0_0j4
  · exact n5880_0_0j5
  · exact n5880_0_0j6
  · exact n5880_0_0j7
  · exact n5880_0_0j8
  · exact n5880_0_0j9
  · exact n5880_0_0j10
private theorem n5881_0_0j0 : SpanFeatureComponent (atomOwner ⟨5881,by decide⟩) 129 (⟨135924429,209715200,by decide,by decide⟩ : ℚ) (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5881_0_0v (by simp) n5881_0_0t0
private theorem n5881_0_0j1 : SpanFeatureComponent (atomOwner ⟨5881,by decide⟩) 129 (⟨135924429,209715200,by decide,by decide⟩ : ℚ) (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5881_0_0v (by simp) n5881_0_0t1
private theorem n5881_0_0j2 : SpanFeatureComponent (atomOwner ⟨5881,by decide⟩) 129 (⟨135924429,209715200,by decide,by decide⟩ : ℚ) (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5881_0_0v (by simp) n5881_0_0t2
private theorem n5881_0_0j3 : SpanFeatureComponent (atomOwner ⟨5881,by decide⟩) 129 (⟨135924429,209715200,by decide,by decide⟩ : ℚ) (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5881_0_0v (by simp) n5881_0_0t3
private theorem n5881_0_0j5 : SpanFeatureComponent (atomOwner ⟨5881,by decide⟩) 129 (⟨135924429,209715200,by decide,by decide⟩ : ℚ) (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5881_0_0v (by simp) n5881_0_0t5
private theorem n5881_0_0j6 : SpanFeatureComponent (atomOwner ⟨5881,by decide⟩) 129 (⟨135924429,209715200,by decide,by decide⟩ : ℚ) (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5881_0_0v (fun _ => activeSpan129) n5881_0_0t6
private theorem n5881_0_0j7 : SpanFeatureComponent (atomOwner ⟨5881,by decide⟩) 129 (⟨135924429,209715200,by decide,by decide⟩ : ℚ) (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5881_0_0v (by simp) n5881_0_0t7
private theorem n5881_0_0j8 : SpanFeatureComponent (atomOwner ⟨5881,by decide⟩) 129 (⟨135924429,209715200,by decide,by decide⟩ : ℚ) (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5881_0_0v (by simp) n5881_0_0t8
private theorem n5881_0_0j9 : SpanFeatureComponent (atomOwner ⟨5881,by decide⟩) 129 (⟨135924429,209715200,by decide,by decide⟩ : ℚ) (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5881_0_0v (by simp) n5881_0_0t9
private theorem n5881_0_0j4 : SpanFeatureComponent (atomOwner ⟨5881,by decide⟩) 129 (⟨135924429,209715200,by decide,by decide⟩ : ℚ) (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5881_valid endpointValue5882_valid endpointPass5881_4
private theorem n5881_0_0j10 : SpanFeatureComponent (atomOwner ⟨5881,by decide⟩) 129 (⟨135924429,209715200,by decide,by decide⟩ : ℚ) (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5881_valid endpointValue5882_valid endpointPass5881_10
theorem atomReplay5881 : Numerics.SpanFeatureBounds (atomOwner ⟨5881,by decide⟩) (atomSpan ⟨5881,by decide⟩) (atomLeft ⟨5881,by decide⟩) (atomRight ⟨5881,by decide⟩) := by
  have hs : atomSpan ⟨5881,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5881,by decide⟩ = (⟨135924429,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5881,by decide⟩ = (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5881_0_0j0
  · exact n5881_0_0j1
  · exact n5881_0_0j2
  · exact n5881_0_0j3
  · exact n5881_0_0j4
  · exact n5881_0_0j5
  · exact n5881_0_0j6
  · exact n5881_0_0j7
  · exact n5881_0_0j8
  · exact n5881_0_0j9
  · exact n5881_0_0j10
private theorem n5882_0_0j0 : SpanFeatureComponent (atomOwner ⟨5882,by decide⟩) 129 (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) (⟨458758351,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5882_0_0v (by simp) n5882_0_0t0
private theorem n5882_0_0j1 : SpanFeatureComponent (atomOwner ⟨5882,by decide⟩) 129 (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) (⟨458758351,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5882_0_0v (by simp) n5882_0_0t1
private theorem n5882_0_0j2 : SpanFeatureComponent (atomOwner ⟨5882,by decide⟩) 129 (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) (⟨458758351,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5882_0_0v (by simp) n5882_0_0t2
private theorem n5882_0_0j3 : SpanFeatureComponent (atomOwner ⟨5882,by decide⟩) 129 (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) (⟨458758351,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5882_0_0v (by simp) n5882_0_0t3
private theorem n5882_0_0j5 : SpanFeatureComponent (atomOwner ⟨5882,by decide⟩) 129 (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) (⟨458758351,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5882_0_0v (by simp) n5882_0_0t5
private theorem n5882_0_0j6 : SpanFeatureComponent (atomOwner ⟨5882,by decide⟩) 129 (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) (⟨458758351,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5882_0_0v (fun _ => activeSpan129) n5882_0_0t6
private theorem n5882_0_0j7 : SpanFeatureComponent (atomOwner ⟨5882,by decide⟩) 129 (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) (⟨458758351,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5882_0_0v (by simp) n5882_0_0t7
private theorem n5882_0_0j8 : SpanFeatureComponent (atomOwner ⟨5882,by decide⟩) 129 (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) (⟨458758351,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5882_0_0v (by simp) n5882_0_0t8
private theorem n5882_0_0j9 : SpanFeatureComponent (atomOwner ⟨5882,by decide⟩) 129 (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) (⟨458758351,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5882_0_0v (by simp) n5882_0_0t9
private theorem n5882_0_0j4 : SpanFeatureComponent (atomOwner ⟨5882,by decide⟩) 129 (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) (⟨458758351,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5882_valid endpointValue5883_valid endpointPass5882_4
private theorem n5882_0_0j10 : SpanFeatureComponent (atomOwner ⟨5882,by decide⟩) 129 (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) (⟨458758351,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5882_valid endpointValue5883_valid endpointPass5882_10
theorem atomReplay5882 : Numerics.SpanFeatureBounds (atomOwner ⟨5882,by decide⟩) (atomSpan ⟨5882,by decide⟩) (atomLeft ⟨5882,by decide⟩) (atomRight ⟨5882,by decide⟩) := by
  have hs : atomSpan ⟨5882,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5882,by decide⟩ = (⟨5872021153,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5882,by decide⟩ = (⟨458758351,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5882_0_0j0
  · exact n5882_0_0j1
  · exact n5882_0_0j2
  · exact n5882_0_0j3
  · exact n5882_0_0j4
  · exact n5882_0_0j5
  · exact n5882_0_0j6
  · exact n5882_0_0j7
  · exact n5882_0_0j8
  · exact n5882_0_0j9
  · exact n5882_0_0j10
private theorem n5883_0_0j0 : SpanFeatureComponent (atomOwner ⟨5883,by decide⟩) 129 (⟨458758351,707788800,by decide,by decide⟩ : ℚ) (⟨217488613,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5883_0_0v (by simp) n5883_0_0t0
private theorem n5883_0_0j1 : SpanFeatureComponent (atomOwner ⟨5883,by decide⟩) 129 (⟨458758351,707788800,by decide,by decide⟩ : ℚ) (⟨217488613,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5883_0_0v (by simp) n5883_0_0t1
private theorem n5883_0_0j2 : SpanFeatureComponent (atomOwner ⟨5883,by decide⟩) 129 (⟨458758351,707788800,by decide,by decide⟩ : ℚ) (⟨217488613,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5883_0_0v (by simp) n5883_0_0t2
private theorem n5883_0_0j3 : SpanFeatureComponent (atomOwner ⟨5883,by decide⟩) 129 (⟨458758351,707788800,by decide,by decide⟩ : ℚ) (⟨217488613,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5883_0_0v (by simp) n5883_0_0t3
private theorem n5883_0_0j5 : SpanFeatureComponent (atomOwner ⟨5883,by decide⟩) 129 (⟨458758351,707788800,by decide,by decide⟩ : ℚ) (⟨217488613,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5883_0_0v (by simp) n5883_0_0t5
private theorem n5883_0_0j6 : SpanFeatureComponent (atomOwner ⟨5883,by decide⟩) 129 (⟨458758351,707788800,by decide,by decide⟩ : ℚ) (⟨217488613,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5883_0_0v (fun _ => activeSpan129) n5883_0_0t6
private theorem n5883_0_0j7 : SpanFeatureComponent (atomOwner ⟨5883,by decide⟩) 129 (⟨458758351,707788800,by decide,by decide⟩ : ℚ) (⟨217488613,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5883_0_0v (by simp) n5883_0_0t7
private theorem n5883_0_0j8 : SpanFeatureComponent (atomOwner ⟨5883,by decide⟩) 129 (⟨458758351,707788800,by decide,by decide⟩ : ℚ) (⟨217488613,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5883_0_0v (by simp) n5883_0_0t8
private theorem n5883_0_0j9 : SpanFeatureComponent (atomOwner ⟨5883,by decide⟩) 129 (⟨458758351,707788800,by decide,by decide⟩ : ℚ) (⟨217488613,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5883_0_0v (by simp) n5883_0_0t9
private theorem n5883_0_0j4 : SpanFeatureComponent (atomOwner ⟨5883,by decide⟩) 129 (⟨458758351,707788800,by decide,by decide⟩ : ℚ) (⟨217488613,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5883_valid endpointValue5884_valid endpointPass5883_4
private theorem n5883_0_0j10 : SpanFeatureComponent (atomOwner ⟨5883,by decide⟩) 129 (⟨458758351,707788800,by decide,by decide⟩ : ℚ) (⟨217488613,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5883_valid endpointValue5884_valid endpointPass5883_10
theorem atomReplay5883 : Numerics.SpanFeatureBounds (atomOwner ⟨5883,by decide⟩) (atomSpan ⟨5883,by decide⟩) (atomLeft ⟨5883,by decide⟩) (atomRight ⟨5883,by decide⟩) := by
  have hs : atomSpan ⟨5883,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5883,by decide⟩ = (⟨458758351,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5883,by decide⟩ = (⟨217488613,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5883_0_0j0
  · exact n5883_0_0j1
  · exact n5883_0_0j2
  · exact n5883_0_0j3
  · exact n5883_0_0j4
  · exact n5883_0_0j5
  · exact n5883_0_0j6
  · exact n5883_0_0j7
  · exact n5883_0_0j8
  · exact n5883_0_0j9
  · exact n5883_0_0j10
private theorem n5884_0_0j0 : SpanFeatureComponent (atomOwner ⟨5884,by decide⟩) 129 (⟨217488613,335544320,by decide,by decide⟩ : ℚ) (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5884_0_0v (by simp) n5884_0_0t0
private theorem n5884_0_0j1 : SpanFeatureComponent (atomOwner ⟨5884,by decide⟩) 129 (⟨217488613,335544320,by decide,by decide⟩ : ℚ) (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5884_0_0v (by simp) n5884_0_0t1
private theorem n5884_0_0j2 : SpanFeatureComponent (atomOwner ⟨5884,by decide⟩) 129 (⟨217488613,335544320,by decide,by decide⟩ : ℚ) (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5884_0_0v (by simp) n5884_0_0t2
private theorem n5884_0_0j3 : SpanFeatureComponent (atomOwner ⟨5884,by decide⟩) 129 (⟨217488613,335544320,by decide,by decide⟩ : ℚ) (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5884_0_0v (by simp) n5884_0_0t3
private theorem n5884_0_0j5 : SpanFeatureComponent (atomOwner ⟨5884,by decide⟩) 129 (⟨217488613,335544320,by decide,by decide⟩ : ℚ) (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5884_0_0v (by simp) n5884_0_0t5
private theorem n5884_0_0j6 : SpanFeatureComponent (atomOwner ⟨5884,by decide⟩) 129 (⟨217488613,335544320,by decide,by decide⟩ : ℚ) (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5884_0_0v (fun _ => activeSpan129) n5884_0_0t6
private theorem n5884_0_0j7 : SpanFeatureComponent (atomOwner ⟨5884,by decide⟩) 129 (⟨217488613,335544320,by decide,by decide⟩ : ℚ) (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5884_0_0v (by simp) n5884_0_0t7
private theorem n5884_0_0j8 : SpanFeatureComponent (atomOwner ⟨5884,by decide⟩) 129 (⟨217488613,335544320,by decide,by decide⟩ : ℚ) (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5884_0_0v (by simp) n5884_0_0t8
private theorem n5884_0_0j9 : SpanFeatureComponent (atomOwner ⟨5884,by decide⟩) 129 (⟨217488613,335544320,by decide,by decide⟩ : ℚ) (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5884_0_0v (by simp) n5884_0_0t9
private theorem n5884_0_0j4 : SpanFeatureComponent (atomOwner ⟨5884,by decide⟩) 129 (⟨217488613,335544320,by decide,by decide⟩ : ℚ) (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5884_valid endpointValue5885_valid endpointPass5884_4
private theorem n5884_0_0j10 : SpanFeatureComponent (atomOwner ⟨5884,by decide⟩) 129 (⟨217488613,335544320,by decide,by decide⟩ : ℚ) (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5884_valid endpointValue5885_valid endpointPass5884_10
theorem atomReplay5884 : Numerics.SpanFeatureBounds (atomOwner ⟨5884,by decide⟩) (atomSpan ⟨5884,by decide⟩) (atomLeft ⟨5884,by decide⟩) (atomRight ⟨5884,by decide⟩) := by
  have hs : atomSpan ⟨5884,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5884,by decide⟩ = (⟨217488613,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5884,by decide⟩ = (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5884_0_0j0
  · exact n5884_0_0j1
  · exact n5884_0_0j2
  · exact n5884_0_0j3
  · exact n5884_0_0j4
  · exact n5884_0_0j5
  · exact n5884_0_0j6
  · exact n5884_0_0j7
  · exact n5884_0_0j8
  · exact n5884_0_0j9
  · exact n5884_0_0j10
private theorem n5885_0_0j0 : SpanFeatureComponent (atomOwner ⟨5885,by decide⟩) 129 (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5885_0_0v (by simp) n5885_0_0t0
private theorem n5885_0_0j1 : SpanFeatureComponent (atomOwner ⟨5885,by decide⟩) 129 (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5885_0_0v (by simp) n5885_0_0t1
private theorem n5885_0_0j2 : SpanFeatureComponent (atomOwner ⟨5885,by decide⟩) 129 (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5885_0_0v (by simp) n5885_0_0t2
private theorem n5885_0_0j3 : SpanFeatureComponent (atomOwner ⟨5885,by decide⟩) 129 (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5885_0_0v (by simp) n5885_0_0t3
private theorem n5885_0_0j5 : SpanFeatureComponent (atomOwner ⟨5885,by decide⟩) 129 (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5885_0_0v (by simp) n5885_0_0t5
private theorem n5885_0_0j6 : SpanFeatureComponent (atomOwner ⟨5885,by decide⟩) 129 (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5885_0_0v (fun _ => activeSpan129) n5885_0_0t6
private theorem n5885_0_0j7 : SpanFeatureComponent (atomOwner ⟨5885,by decide⟩) 129 (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5885_0_0v (by simp) n5885_0_0t7
private theorem n5885_0_0j8 : SpanFeatureComponent (atomOwner ⟨5885,by decide⟩) 129 (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5885_0_0v (by simp) n5885_0_0t8
private theorem n5885_0_0j9 : SpanFeatureComponent (atomOwner ⟨5885,by decide⟩) 129 (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5885_0_0v (by simp) n5885_0_0t9
private theorem n5885_0_0j4 : SpanFeatureComponent (atomOwner ⟨5885,by decide⟩) 129 (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5885_valid endpointValue5886_valid endpointPass5885_4
private theorem n5885_0_0j10 : SpanFeatureComponent (atomOwner ⟨5885,by decide⟩) 129 (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5885_valid endpointValue5886_valid endpointPass5885_10
theorem atomReplay5885 : Numerics.SpanFeatureBounds (atomOwner ⟨5885,by decide⟩) (atomSpan ⟨5885,by decide⟩) (atomLeft ⟨5885,by decide⟩) (atomRight ⟨5885,by decide⟩) := by
  have hs : atomSpan ⟨5885,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5885,by decide⟩ = (⟨3670173829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5885,by decide⟩ = (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5885_0_0j0
  · exact n5885_0_0j1
  · exact n5885_0_0j2
  · exact n5885_0_0j3
  · exact n5885_0_0j4
  · exact n5885_0_0j5
  · exact n5885_0_0j6
  · exact n5885_0_0j7
  · exact n5885_0_0j8
  · exact n5885_0_0j9
  · exact n5885_0_0j10
private theorem n5886_0_0j0 : SpanFeatureComponent (atomOwner ⟨5886,by decide⟩) 129 (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) (⟨424801,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5886_0_0v (by simp) n5886_0_0t0
private theorem n5886_0_0j1 : SpanFeatureComponent (atomOwner ⟨5886,by decide⟩) 129 (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) (⟨424801,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5886_0_0v (by simp) n5886_0_0t1
private theorem n5886_0_0j2 : SpanFeatureComponent (atomOwner ⟨5886,by decide⟩) 129 (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) (⟨424801,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5886_0_0v (by simp) n5886_0_0t2
private theorem n5886_0_0j3 : SpanFeatureComponent (atomOwner ⟨5886,by decide⟩) 129 (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) (⟨424801,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5886_0_0v (by simp) n5886_0_0t3
private theorem n5886_0_0j5 : SpanFeatureComponent (atomOwner ⟨5886,by decide⟩) 129 (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) (⟨424801,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5886_0_0v (by simp) n5886_0_0t5
private theorem n5886_0_0j6 : SpanFeatureComponent (atomOwner ⟨5886,by decide⟩) 129 (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) (⟨424801,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5886_0_0v (fun _ => activeSpan129) n5886_0_0t6
private theorem n5886_0_0j7 : SpanFeatureComponent (atomOwner ⟨5886,by decide⟩) 129 (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) (⟨424801,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5886_0_0v (by simp) n5886_0_0t7
private theorem n5886_0_0j8 : SpanFeatureComponent (atomOwner ⟨5886,by decide⟩) 129 (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) (⟨424801,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5886_0_0v (by simp) n5886_0_0t8
private theorem n5886_0_0j9 : SpanFeatureComponent (atomOwner ⟨5886,by decide⟩) 129 (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) (⟨424801,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5886_0_0v (by simp) n5886_0_0t9
private theorem n5886_0_0j4 : SpanFeatureComponent (atomOwner ⟨5886,by decide⟩) 129 (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) (⟨424801,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5886_valid endpointValue5887_valid endpointPass5886_4
private theorem n5886_0_0j10 : SpanFeatureComponent (atomOwner ⟨5886,by decide⟩) 129 (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) (⟨424801,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5886_valid endpointValue5887_valid endpointPass5886_10
theorem atomReplay5886 : Numerics.SpanFeatureBounds (atomOwner ⟨5886,by decide⟩) (atomSpan ⟨5886,by decide⟩) (atomLeft ⟨5886,by decide⟩) (atomRight ⟨5886,by decide⟩) := by
  have hs : atomSpan ⟨5886,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5886,by decide⟩ = (⟨29361818089,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5886,by decide⟩ = (⟨424801,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5886_0_0j0
  · exact n5886_0_0j1
  · exact n5886_0_0j2
  · exact n5886_0_0j3
  · exact n5886_0_0j4
  · exact n5886_0_0j5
  · exact n5886_0_0j6
  · exact n5886_0_0j7
  · exact n5886_0_0j8
  · exact n5886_0_0j9
  · exact n5886_0_0j10
private theorem n5887_0_0j0 : SpanFeatureComponent (atomOwner ⟨5887,by decide⟩) 129 (⟨424801,655360,by decide,by decide⟩ : ℚ) (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5887_0_0v (by simp) n5887_0_0t0
private theorem n5887_0_0j1 : SpanFeatureComponent (atomOwner ⟨5887,by decide⟩) 129 (⟨424801,655360,by decide,by decide⟩ : ℚ) (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5887_0_0v (by simp) n5887_0_0t1
private theorem n5887_0_0j2 : SpanFeatureComponent (atomOwner ⟨5887,by decide⟩) 129 (⟨424801,655360,by decide,by decide⟩ : ℚ) (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5887_0_0v (by simp) n5887_0_0t2
private theorem n5887_0_0j3 : SpanFeatureComponent (atomOwner ⟨5887,by decide⟩) 129 (⟨424801,655360,by decide,by decide⟩ : ℚ) (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5887_0_0v (by simp) n5887_0_0t3
private theorem n5887_0_0j5 : SpanFeatureComponent (atomOwner ⟨5887,by decide⟩) 129 (⟨424801,655360,by decide,by decide⟩ : ℚ) (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5887_0_0v (by simp) n5887_0_0t5
private theorem n5887_0_0j6 : SpanFeatureComponent (atomOwner ⟨5887,by decide⟩) 129 (⟨424801,655360,by decide,by decide⟩ : ℚ) (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5887_0_0v (fun _ => activeSpan129) n5887_0_0t6
private theorem n5887_0_0j7 : SpanFeatureComponent (atomOwner ⟨5887,by decide⟩) 129 (⟨424801,655360,by decide,by decide⟩ : ℚ) (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5887_0_0v (by simp) n5887_0_0t7
private theorem n5887_0_0j8 : SpanFeatureComponent (atomOwner ⟨5887,by decide⟩) 129 (⟨424801,655360,by decide,by decide⟩ : ℚ) (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5887_0_0v (by simp) n5887_0_0t8
private theorem n5887_0_0j9 : SpanFeatureComponent (atomOwner ⟨5887,by decide⟩) 129 (⟨424801,655360,by decide,by decide⟩ : ℚ) (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5887_0_0v (by simp) n5887_0_0t9
private theorem n5887_0_0j4 : SpanFeatureComponent (atomOwner ⟨5887,by decide⟩) 129 (⟨424801,655360,by decide,by decide⟩ : ℚ) (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5887_valid endpointValue5888_valid endpointPass5887_4
private theorem n5887_0_0j10 : SpanFeatureComponent (atomOwner ⟨5887,by decide⟩) 129 (⟨424801,655360,by decide,by decide⟩ : ℚ) (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5887_valid endpointValue5888_valid endpointPass5887_10
theorem atomReplay5887 : Numerics.SpanFeatureBounds (atomOwner ⟨5887,by decide⟩) (atomSpan ⟨5887,by decide⟩) (atomLeft ⟨5887,by decide⟩) (atomRight ⟨5887,by decide⟩) := by
  have hs : atomSpan ⟨5887,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5887,by decide⟩ = (⟨424801,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5887,by decide⟩ = (⟨29362671719,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5887_0_0j0
  · exact n5887_0_0j1
  · exact n5887_0_0j2
  · exact n5887_0_0j3
  · exact n5887_0_0j4
  · exact n5887_0_0j5
  · exact n5887_0_0j6
  · exact n5887_0_0j7
  · exact n5887_0_0j8
  · exact n5887_0_0j9
  · exact n5887_0_0j10

theorem replayPart183 : CoversIndices AtomReplayed 5856 5888 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5856 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5856
  · intro h
    exact atomReplay5857
  · intro h
    exact atomReplay5858
  · intro h
    exact atomReplay5859
  · intro h
    exact atomReplay5860
  · intro h
    exact atomReplay5861
  · intro h
    exact atomReplay5862
  · intro h
    exact atomReplay5863
  · intro h
    exact atomReplay5864
  · intro h
    exact atomReplay5865
  · intro h
    exact atomReplay5866
  · intro h
    exact atomReplay5867
  · intro h
    exact atomReplay5868
  · intro h
    exact atomReplay5869
  · intro h
    exact atomReplay5870
  · intro h
    exact atomReplay5871
  · intro h
    exact atomReplay5872
  · intro h
    exact atomReplay5873
  · intro h
    exact atomReplay5874
  · intro h
    exact atomReplay5875
  · intro h
    exact atomReplay5876
  · intro h
    exact atomReplay5877
  · intro h
    exact atomReplay5878
  · intro h
    exact atomReplay5879
  · intro h
    exact atomReplay5880
  · intro h
    exact atomReplay5881
  · intro h
    exact atomReplay5882
  · intro h
    exact atomReplay5883
  · intro h
    exact atomReplay5884
  · intro h
    exact atomReplay5885
  · intro h
    exact atomReplay5886
  · intro h
    exact atomReplay5887
end Frankl.CertificateFeature
