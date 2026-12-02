import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part356
import Frankl.CertificateFeatureReplay.Part354
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11392_0_0j0 : SpanFeatureComponent (atomOwner ⟨11392,by decide⟩) 139 (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11392_0_0v (by simp) n11392_0_0t0
private theorem n11392_0_0j1 : SpanFeatureComponent (atomOwner ⟨11392,by decide⟩) 139 (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11392_0_0v (by simp) n11392_0_0t1
private theorem n11392_0_0j2 : SpanFeatureComponent (atomOwner ⟨11392,by decide⟩) 139 (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11392_0_0v (by simp) n11392_0_0t2
private theorem n11392_0_0j3 : SpanFeatureComponent (atomOwner ⟨11392,by decide⟩) 139 (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11392_0_0v (by simp) n11392_0_0t3
private theorem n11392_0_0j5 : SpanFeatureComponent (atomOwner ⟨11392,by decide⟩) 139 (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11392_0_0v (by simp) n11392_0_0t5
private theorem n11392_0_0j6 : SpanFeatureComponent (atomOwner ⟨11392,by decide⟩) 139 (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11392_0_0v (fun _ => activeSpan139) n11392_0_0t6
private theorem n11392_0_0j7 : SpanFeatureComponent (atomOwner ⟨11392,by decide⟩) 139 (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11392_0_0v (by simp) n11392_0_0t7
private theorem n11392_0_0j8 : SpanFeatureComponent (atomOwner ⟨11392,by decide⟩) 139 (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11392_0_0v (by simp) n11392_0_0t8
private theorem n11392_0_0j9 : SpanFeatureComponent (atomOwner ⟨11392,by decide⟩) 139 (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11392_0_0v (by simp) n11392_0_0t9
private theorem n11392_0_0j4 : SpanFeatureComponent (atomOwner ⟨11392,by decide⟩) 139 (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11392_valid endpointValue11393_valid endpointPass11392_4
private theorem n11392_0_0j10 : SpanFeatureComponent (atomOwner ⟨11392,by decide⟩) 139 (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11392_valid endpointValue11393_valid endpointPass11392_10
theorem atomReplay11392 : Numerics.SpanFeatureBounds (atomOwner ⟨11392,by decide⟩) (atomSpan ⟨11392,by decide⟩) (atomLeft ⟨11392,by decide⟩) (atomRight ⟨11392,by decide⟩) := by
  have hs : atomSpan ⟨11392,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11392,by decide⟩ = (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11392,by decide⟩ = (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11392_0_0j0
  · exact n11392_0_0j1
  · exact n11392_0_0j2
  · exact n11392_0_0j3
  · exact n11392_0_0j4
  · exact n11392_0_0j5
  · exact n11392_0_0j6
  · exact n11392_0_0j7
  · exact n11392_0_0j8
  · exact n11392_0_0j9
  · exact n11392_0_0j10
private theorem n11393_0_0j0 : SpanFeatureComponent (atomOwner ⟨11393,by decide⟩) 139 (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) (⟨98643517,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11393_0_0v (by simp) n11393_0_0t0
private theorem n11393_0_0j1 : SpanFeatureComponent (atomOwner ⟨11393,by decide⟩) 139 (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) (⟨98643517,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11393_0_0v (by simp) n11393_0_0t1
private theorem n11393_0_0j2 : SpanFeatureComponent (atomOwner ⟨11393,by decide⟩) 139 (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) (⟨98643517,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11393_0_0v (by simp) n11393_0_0t2
private theorem n11393_0_0j3 : SpanFeatureComponent (atomOwner ⟨11393,by decide⟩) 139 (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) (⟨98643517,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11393_0_0v (by simp) n11393_0_0t3
private theorem n11393_0_0j5 : SpanFeatureComponent (atomOwner ⟨11393,by decide⟩) 139 (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) (⟨98643517,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11393_0_0v (by simp) n11393_0_0t5
private theorem n11393_0_0j6 : SpanFeatureComponent (atomOwner ⟨11393,by decide⟩) 139 (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) (⟨98643517,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11393_0_0v (fun _ => activeSpan139) n11393_0_0t6
private theorem n11393_0_0j7 : SpanFeatureComponent (atomOwner ⟨11393,by decide⟩) 139 (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) (⟨98643517,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11393_0_0v (by simp) n11393_0_0t7
private theorem n11393_0_0j8 : SpanFeatureComponent (atomOwner ⟨11393,by decide⟩) 139 (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) (⟨98643517,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11393_0_0v (by simp) n11393_0_0t8
private theorem n11393_0_0j9 : SpanFeatureComponent (atomOwner ⟨11393,by decide⟩) 139 (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) (⟨98643517,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11393_0_0v (by simp) n11393_0_0t9
private theorem n11393_0_0j4 : SpanFeatureComponent (atomOwner ⟨11393,by decide⟩) 139 (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) (⟨98643517,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11393_valid endpointValue11394_valid endpointPass11393_4
private theorem n11393_0_0j10 : SpanFeatureComponent (atomOwner ⟨11393,by decide⟩) 139 (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) (⟨98643517,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11393_valid endpointValue11394_valid endpointPass11393_10
theorem atomReplay11393 : Numerics.SpanFeatureBounds (atomOwner ⟨11393,by decide⟩) (atomSpan ⟨11393,by decide⟩) (atomLeft ⟨11393,by decide⟩) (atomRight ⟨11393,by decide⟩) := by
  have hs : atomSpan ⟨11393,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11393,by decide⟩ = (⟨1169092487,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11393,by decide⟩ = (⟨98643517,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11393_0_0j0
  · exact n11393_0_0j1
  · exact n11393_0_0j2
  · exact n11393_0_0j3
  · exact n11393_0_0j4
  · exact n11393_0_0j5
  · exact n11393_0_0j6
  · exact n11393_0_0j7
  · exact n11393_0_0j8
  · exact n11393_0_0j9
  · exact n11393_0_0j10
private theorem n11394_0_0j0 : SpanFeatureComponent (atomOwner ⟨11394,by decide⟩) 139 (⟨98643517,141557760,by decide,by decide⟩ : ℚ) (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11394_0_0v (by simp) n11394_0_0t0
private theorem n11394_0_0j1 : SpanFeatureComponent (atomOwner ⟨11394,by decide⟩) 139 (⟨98643517,141557760,by decide,by decide⟩ : ℚ) (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11394_0_0v (by simp) n11394_0_0t1
private theorem n11394_0_0j2 : SpanFeatureComponent (atomOwner ⟨11394,by decide⟩) 139 (⟨98643517,141557760,by decide,by decide⟩ : ℚ) (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11394_0_0v (by simp) n11394_0_0t2
private theorem n11394_0_0j3 : SpanFeatureComponent (atomOwner ⟨11394,by decide⟩) 139 (⟨98643517,141557760,by decide,by decide⟩ : ℚ) (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11394_0_0v (by simp) n11394_0_0t3
private theorem n11394_0_0j5 : SpanFeatureComponent (atomOwner ⟨11394,by decide⟩) 139 (⟨98643517,141557760,by decide,by decide⟩ : ℚ) (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11394_0_0v (by simp) n11394_0_0t5
private theorem n11394_0_0j6 : SpanFeatureComponent (atomOwner ⟨11394,by decide⟩) 139 (⟨98643517,141557760,by decide,by decide⟩ : ℚ) (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11394_0_0v (fun _ => activeSpan139) n11394_0_0t6
private theorem n11394_0_0j7 : SpanFeatureComponent (atomOwner ⟨11394,by decide⟩) 139 (⟨98643517,141557760,by decide,by decide⟩ : ℚ) (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11394_0_0v (by simp) n11394_0_0t7
private theorem n11394_0_0j8 : SpanFeatureComponent (atomOwner ⟨11394,by decide⟩) 139 (⟨98643517,141557760,by decide,by decide⟩ : ℚ) (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11394_0_0v (by simp) n11394_0_0t8
private theorem n11394_0_0j9 : SpanFeatureComponent (atomOwner ⟨11394,by decide⟩) 139 (⟨98643517,141557760,by decide,by decide⟩ : ℚ) (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11394_0_0v (by simp) n11394_0_0t9
private theorem n11394_0_0j4 : SpanFeatureComponent (atomOwner ⟨11394,by decide⟩) 139 (⟨98643517,141557760,by decide,by decide⟩ : ℚ) (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11394_valid endpointValue11395_valid endpointPass11394_4
private theorem n11394_0_0j10 : SpanFeatureComponent (atomOwner ⟨11394,by decide⟩) 139 (⟨98643517,141557760,by decide,by decide⟩ : ℚ) (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11394_valid endpointValue11395_valid endpointPass11394_10
theorem atomReplay11394 : Numerics.SpanFeatureBounds (atomOwner ⟨11394,by decide⟩) (atomSpan ⟨11394,by decide⟩) (atomLeft ⟨11394,by decide⟩) (atomRight ⟨11394,by decide⟩) := by
  have hs : atomSpan ⟨11394,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11394,by decide⟩ = (⟨98643517,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11394,by decide⟩ = (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11394_0_0j0
  · exact n11394_0_0j1
  · exact n11394_0_0j2
  · exact n11394_0_0j3
  · exact n11394_0_0j4
  · exact n11394_0_0j5
  · exact n11394_0_0j6
  · exact n11394_0_0j7
  · exact n11394_0_0j8
  · exact n11394_0_0j9
  · exact n11394_0_0j10
private theorem n11395_0_0j0 : SpanFeatureComponent (atomOwner ⟨11395,by decide⟩) 139 (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) (⟨29228503,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11395_0_0v (by simp) n11395_0_0t0
private theorem n11395_0_0j1 : SpanFeatureComponent (atomOwner ⟨11395,by decide⟩) 139 (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) (⟨29228503,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11395_0_0v (by simp) n11395_0_0t1
private theorem n11395_0_0j2 : SpanFeatureComponent (atomOwner ⟨11395,by decide⟩) 139 (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) (⟨29228503,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11395_0_0v (by simp) n11395_0_0t2
private theorem n11395_0_0j3 : SpanFeatureComponent (atomOwner ⟨11395,by decide⟩) 139 (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) (⟨29228503,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11395_0_0v (by simp) n11395_0_0t3
private theorem n11395_0_0j5 : SpanFeatureComponent (atomOwner ⟨11395,by decide⟩) 139 (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) (⟨29228503,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11395_0_0v (by simp) n11395_0_0t5
private theorem n11395_0_0j6 : SpanFeatureComponent (atomOwner ⟨11395,by decide⟩) 139 (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) (⟨29228503,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11395_0_0v (fun _ => activeSpan139) n11395_0_0t6
private theorem n11395_0_0j7 : SpanFeatureComponent (atomOwner ⟨11395,by decide⟩) 139 (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) (⟨29228503,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11395_0_0v (by simp) n11395_0_0t7
private theorem n11395_0_0j8 : SpanFeatureComponent (atomOwner ⟨11395,by decide⟩) 139 (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) (⟨29228503,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11395_0_0v (by simp) n11395_0_0t8
private theorem n11395_0_0j9 : SpanFeatureComponent (atomOwner ⟨11395,by decide⟩) 139 (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) (⟨29228503,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11395_0_0v (by simp) n11395_0_0t9
private theorem n11395_0_0j4 : SpanFeatureComponent (atomOwner ⟨11395,by decide⟩) 139 (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) (⟨29228503,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11395_valid endpointValue11396_valid endpointPass11395_4
private theorem n11395_0_0j10 : SpanFeatureComponent (atomOwner ⟨11395,by decide⟩) 139 (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) (⟨29228503,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11395_valid endpointValue11396_valid endpointPass11395_10
theorem atomReplay11395 : Numerics.SpanFeatureBounds (atomOwner ⟨11395,by decide⟩) (atomSpan ⟨11395,by decide⟩) (atomLeft ⟨11395,by decide⟩) (atomRight ⟨11395,by decide⟩) := by
  have hs : atomSpan ⟨11395,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11395,by decide⟩ = (⟨31566354139,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11395,by decide⟩ = (⟨29228503,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11395_0_0j0
  · exact n11395_0_0j1
  · exact n11395_0_0j2
  · exact n11395_0_0j3
  · exact n11395_0_0j4
  · exact n11395_0_0j5
  · exact n11395_0_0j6
  · exact n11395_0_0j7
  · exact n11395_0_0j8
  · exact n11395_0_0j9
  · exact n11395_0_0j10
private theorem n11396_0_0j0 : SpanFeatureComponent (atomOwner ⟨11396,by decide⟩) 139 (⟨29228503,41943040,by decide,by decide⟩ : ℚ) (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11396_0_0v (by simp) n11396_0_0t0
private theorem n11396_0_0j1 : SpanFeatureComponent (atomOwner ⟨11396,by decide⟩) 139 (⟨29228503,41943040,by decide,by decide⟩ : ℚ) (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11396_0_0v (by simp) n11396_0_0t1
private theorem n11396_0_0j2 : SpanFeatureComponent (atomOwner ⟨11396,by decide⟩) 139 (⟨29228503,41943040,by decide,by decide⟩ : ℚ) (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11396_0_0v (by simp) n11396_0_0t2
private theorem n11396_0_0j3 : SpanFeatureComponent (atomOwner ⟨11396,by decide⟩) 139 (⟨29228503,41943040,by decide,by decide⟩ : ℚ) (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11396_0_0v (by simp) n11396_0_0t3
private theorem n11396_0_0j5 : SpanFeatureComponent (atomOwner ⟨11396,by decide⟩) 139 (⟨29228503,41943040,by decide,by decide⟩ : ℚ) (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11396_0_0v (by simp) n11396_0_0t5
private theorem n11396_0_0j6 : SpanFeatureComponent (atomOwner ⟨11396,by decide⟩) 139 (⟨29228503,41943040,by decide,by decide⟩ : ℚ) (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11396_0_0v (fun _ => activeSpan139) n11396_0_0t6
private theorem n11396_0_0j7 : SpanFeatureComponent (atomOwner ⟨11396,by decide⟩) 139 (⟨29228503,41943040,by decide,by decide⟩ : ℚ) (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11396_0_0v (by simp) n11396_0_0t7
private theorem n11396_0_0j8 : SpanFeatureComponent (atomOwner ⟨11396,by decide⟩) 139 (⟨29228503,41943040,by decide,by decide⟩ : ℚ) (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11396_0_0v (by simp) n11396_0_0t8
private theorem n11396_0_0j9 : SpanFeatureComponent (atomOwner ⟨11396,by decide⟩) 139 (⟨29228503,41943040,by decide,by decide⟩ : ℚ) (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11396_0_0v (by simp) n11396_0_0t9
private theorem n11396_0_0j4 : SpanFeatureComponent (atomOwner ⟨11396,by decide⟩) 139 (⟨29228503,41943040,by decide,by decide⟩ : ℚ) (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11396_valid endpointValue11397_valid endpointPass11396_4
private theorem n11396_0_0j10 : SpanFeatureComponent (atomOwner ⟨11396,by decide⟩) 139 (⟨29228503,41943040,by decide,by decide⟩ : ℚ) (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11396_valid endpointValue11397_valid endpointPass11396_10
theorem atomReplay11396 : Numerics.SpanFeatureBounds (atomOwner ⟨11396,by decide⟩) (atomSpan ⟨11396,by decide⟩) (atomLeft ⟨11396,by decide⟩) (atomRight ⟨11396,by decide⟩) := by
  have hs : atomSpan ⟨11396,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11396,by decide⟩ = (⟨29228503,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11396,by decide⟩ = (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11396_0_0j0
  · exact n11396_0_0j1
  · exact n11396_0_0j2
  · exact n11396_0_0j3
  · exact n11396_0_0j4
  · exact n11396_0_0j5
  · exact n11396_0_0j6
  · exact n11396_0_0j7
  · exact n11396_0_0j8
  · exact n11396_0_0j9
  · exact n11396_0_0j10
private theorem n11397_0_0j0 : SpanFeatureComponent (atomOwner ⟨11397,by decide⟩) 139 (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) (⟨120421,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11397_0_0v (by simp) n11397_0_0t0
private theorem n11397_0_0j1 : SpanFeatureComponent (atomOwner ⟨11397,by decide⟩) 139 (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) (⟨120421,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11397_0_0v (by simp) n11397_0_0t1
private theorem n11397_0_0j2 : SpanFeatureComponent (atomOwner ⟨11397,by decide⟩) 139 (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) (⟨120421,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11397_0_0v (by simp) n11397_0_0t2
private theorem n11397_0_0j3 : SpanFeatureComponent (atomOwner ⟨11397,by decide⟩) 139 (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) (⟨120421,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11397_0_0v (by simp) n11397_0_0t3
private theorem n11397_0_0j5 : SpanFeatureComponent (atomOwner ⟨11397,by decide⟩) 139 (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) (⟨120421,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11397_0_0v (by simp) n11397_0_0t5
private theorem n11397_0_0j6 : SpanFeatureComponent (atomOwner ⟨11397,by decide⟩) 139 (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) (⟨120421,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11397_0_0v (fun _ => activeSpan139) n11397_0_0t6
private theorem n11397_0_0j7 : SpanFeatureComponent (atomOwner ⟨11397,by decide⟩) 139 (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) (⟨120421,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11397_0_0v (by simp) n11397_0_0t7
private theorem n11397_0_0j8 : SpanFeatureComponent (atomOwner ⟨11397,by decide⟩) 139 (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) (⟨120421,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11397_0_0v (by simp) n11397_0_0t8
private theorem n11397_0_0j9 : SpanFeatureComponent (atomOwner ⟨11397,by decide⟩) 139 (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) (⟨120421,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11397_0_0v (by simp) n11397_0_0t9
private theorem n11397_0_0j4 : SpanFeatureComponent (atomOwner ⟨11397,by decide⟩) 139 (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) (⟨120421,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11397_valid endpointValue11398_valid endpointPass11397_4
private theorem n11397_0_0j10 : SpanFeatureComponent (atomOwner ⟨11397,by decide⟩) 139 (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) (⟨120421,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11397_valid endpointValue11398_valid endpointPass11397_10
theorem atomReplay11397 : Numerics.SpanFeatureBounds (atomOwner ⟨11397,by decide⟩) (atomSpan ⟨11397,by decide⟩) (atomLeft ⟨11397,by decide⟩) (atomRight ⟨11397,by decide⟩) := by
  have hs : atomSpan ⟨11397,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11397,by decide⟩ = (⟨31567212737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11397,by decide⟩ = (⟨120421,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11397_0_0j0
  · exact n11397_0_0j1
  · exact n11397_0_0j2
  · exact n11397_0_0j3
  · exact n11397_0_0j4
  · exact n11397_0_0j5
  · exact n11397_0_0j6
  · exact n11397_0_0j7
  · exact n11397_0_0j8
  · exact n11397_0_0j9
  · exact n11397_0_0j10
private theorem n11398_0_0j0 : SpanFeatureComponent (atomOwner ⟨11398,by decide⟩) 139 (⟨120421,172800,by decide,by decide⟩ : ℚ) (⟨233837577,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11398_0_0v (by simp) n11398_0_0t0
private theorem n11398_0_0j1 : SpanFeatureComponent (atomOwner ⟨11398,by decide⟩) 139 (⟨120421,172800,by decide,by decide⟩ : ℚ) (⟨233837577,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11398_0_0v (by simp) n11398_0_0t1
private theorem n11398_0_0j2 : SpanFeatureComponent (atomOwner ⟨11398,by decide⟩) 139 (⟨120421,172800,by decide,by decide⟩ : ℚ) (⟨233837577,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11398_0_0v (by simp) n11398_0_0t2
private theorem n11398_0_0j3 : SpanFeatureComponent (atomOwner ⟨11398,by decide⟩) 139 (⟨120421,172800,by decide,by decide⟩ : ℚ) (⟨233837577,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11398_0_0v (by simp) n11398_0_0t3
private theorem n11398_0_0j5 : SpanFeatureComponent (atomOwner ⟨11398,by decide⟩) 139 (⟨120421,172800,by decide,by decide⟩ : ℚ) (⟨233837577,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11398_0_0v (by simp) n11398_0_0t5
private theorem n11398_0_0j6 : SpanFeatureComponent (atomOwner ⟨11398,by decide⟩) 139 (⟨120421,172800,by decide,by decide⟩ : ℚ) (⟨233837577,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11398_0_0v (fun _ => activeSpan139) n11398_0_0t6
private theorem n11398_0_0j7 : SpanFeatureComponent (atomOwner ⟨11398,by decide⟩) 139 (⟨120421,172800,by decide,by decide⟩ : ℚ) (⟨233837577,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11398_0_0v (by simp) n11398_0_0t7
private theorem n11398_0_0j8 : SpanFeatureComponent (atomOwner ⟨11398,by decide⟩) 139 (⟨120421,172800,by decide,by decide⟩ : ℚ) (⟨233837577,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11398_0_0v (by simp) n11398_0_0t8
private theorem n11398_0_0j9 : SpanFeatureComponent (atomOwner ⟨11398,by decide⟩) 139 (⟨120421,172800,by decide,by decide⟩ : ℚ) (⟨233837577,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11398_0_0v (by simp) n11398_0_0t9
private theorem n11398_0_0j4 : SpanFeatureComponent (atomOwner ⟨11398,by decide⟩) 139 (⟨120421,172800,by decide,by decide⟩ : ℚ) (⟨233837577,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11398_valid endpointValue11399_valid endpointPass11398_4
private theorem n11398_0_0j10 : SpanFeatureComponent (atomOwner ⟨11398,by decide⟩) 139 (⟨120421,172800,by decide,by decide⟩ : ℚ) (⟨233837577,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11398_valid endpointValue11399_valid endpointPass11398_10
theorem atomReplay11398 : Numerics.SpanFeatureBounds (atomOwner ⟨11398,by decide⟩) (atomSpan ⟨11398,by decide⟩) (atomLeft ⟨11398,by decide⟩) (atomRight ⟨11398,by decide⟩) := by
  have hs : atomSpan ⟨11398,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11398,by decide⟩ = (⟨120421,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11398,by decide⟩ = (⟨233837577,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11398_0_0j0
  · exact n11398_0_0j1
  · exact n11398_0_0j2
  · exact n11398_0_0j3
  · exact n11398_0_0j4
  · exact n11398_0_0j5
  · exact n11398_0_0j6
  · exact n11398_0_0j7
  · exact n11398_0_0j8
  · exact n11398_0_0j9
  · exact n11398_0_0j10
private theorem n11399_0_0j0 : SpanFeatureComponent (atomOwner ⟨11399,by decide⟩) 139 (⟨233837577,335544320,by decide,by decide⟩ : ℚ) (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11399_0_0v (by simp) n11399_0_0t0
private theorem n11399_0_0j1 : SpanFeatureComponent (atomOwner ⟨11399,by decide⟩) 139 (⟨233837577,335544320,by decide,by decide⟩ : ℚ) (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11399_0_0v (by simp) n11399_0_0t1
private theorem n11399_0_0j2 : SpanFeatureComponent (atomOwner ⟨11399,by decide⟩) 139 (⟨233837577,335544320,by decide,by decide⟩ : ℚ) (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11399_0_0v (by simp) n11399_0_0t2
private theorem n11399_0_0j3 : SpanFeatureComponent (atomOwner ⟨11399,by decide⟩) 139 (⟨233837577,335544320,by decide,by decide⟩ : ℚ) (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11399_0_0v (by simp) n11399_0_0t3
private theorem n11399_0_0j5 : SpanFeatureComponent (atomOwner ⟨11399,by decide⟩) 139 (⟨233837577,335544320,by decide,by decide⟩ : ℚ) (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11399_0_0v (by simp) n11399_0_0t5
private theorem n11399_0_0j6 : SpanFeatureComponent (atomOwner ⟨11399,by decide⟩) 139 (⟨233837577,335544320,by decide,by decide⟩ : ℚ) (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11399_0_0v (fun _ => activeSpan139) n11399_0_0t6
private theorem n11399_0_0j7 : SpanFeatureComponent (atomOwner ⟨11399,by decide⟩) 139 (⟨233837577,335544320,by decide,by decide⟩ : ℚ) (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11399_0_0v (by simp) n11399_0_0t7
private theorem n11399_0_0j8 : SpanFeatureComponent (atomOwner ⟨11399,by decide⟩) 139 (⟨233837577,335544320,by decide,by decide⟩ : ℚ) (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11399_0_0v (by simp) n11399_0_0t8
private theorem n11399_0_0j9 : SpanFeatureComponent (atomOwner ⟨11399,by decide⟩) 139 (⟨233837577,335544320,by decide,by decide⟩ : ℚ) (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11399_0_0v (by simp) n11399_0_0t9
private theorem n11399_0_0j4 : SpanFeatureComponent (atomOwner ⟨11399,by decide⟩) 139 (⟨233837577,335544320,by decide,by decide⟩ : ℚ) (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11399_valid endpointValue11400_valid endpointPass11399_4
private theorem n11399_0_0j10 : SpanFeatureComponent (atomOwner ⟨11399,by decide⟩) 139 (⟨233837577,335544320,by decide,by decide⟩ : ℚ) (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11399_valid endpointValue11400_valid endpointPass11399_10
theorem atomReplay11399 : Numerics.SpanFeatureBounds (atomOwner ⟨11399,by decide⟩) (atomSpan ⟨11399,by decide⟩) (atomLeft ⟨11399,by decide⟩) (atomRight ⟨11399,by decide⟩) := by
  have hs : atomSpan ⟨11399,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11399,by decide⟩ = (⟨233837577,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11399,by decide⟩ = (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11399_0_0j0
  · exact n11399_0_0j1
  · exact n11399_0_0j2
  · exact n11399_0_0j3
  · exact n11399_0_0j4
  · exact n11399_0_0j5
  · exact n11399_0_0j6
  · exact n11399_0_0j7
  · exact n11399_0_0j8
  · exact n11399_0_0j9
  · exact n11399_0_0j10
private theorem n11400_0_0j0 : SpanFeatureComponent (atomOwner ⟨11400,by decide⟩) 139 (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11400_0_0v (by simp) n11400_0_0t0
private theorem n11400_0_0j1 : SpanFeatureComponent (atomOwner ⟨11400,by decide⟩) 139 (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11400_0_0v (by simp) n11400_0_0t1
private theorem n11400_0_0j2 : SpanFeatureComponent (atomOwner ⟨11400,by decide⟩) 139 (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11400_0_0v (by simp) n11400_0_0t2
private theorem n11400_0_0j3 : SpanFeatureComponent (atomOwner ⟨11400,by decide⟩) 139 (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11400_0_0v (by simp) n11400_0_0t3
private theorem n11400_0_0j5 : SpanFeatureComponent (atomOwner ⟨11400,by decide⟩) 139 (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11400_0_0v (by simp) n11400_0_0t5
private theorem n11400_0_0j6 : SpanFeatureComponent (atomOwner ⟨11400,by decide⟩) 139 (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11400_0_0v (fun _ => activeSpan139) n11400_0_0t6
private theorem n11400_0_0j7 : SpanFeatureComponent (atomOwner ⟨11400,by decide⟩) 139 (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11400_0_0v (by simp) n11400_0_0t7
private theorem n11400_0_0j8 : SpanFeatureComponent (atomOwner ⟨11400,by decide⟩) 139 (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11400_0_0v (by simp) n11400_0_0t8
private theorem n11400_0_0j9 : SpanFeatureComponent (atomOwner ⟨11400,by decide⟩) 139 (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11400_0_0v (by simp) n11400_0_0t9
private theorem n11400_0_0j4 : SpanFeatureComponent (atomOwner ⟨11400,by decide⟩) 139 (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11400_valid endpointValue11401_valid endpointPass11400_4
private theorem n11400_0_0j10 : SpanFeatureComponent (atomOwner ⟨11400,by decide⟩) 139 (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11400_valid endpointValue11401_valid endpointPass11400_10
theorem atomReplay11400 : Numerics.SpanFeatureBounds (atomOwner ⟨11400,by decide⟩) (atomSpan ⟨11400,by decide⟩) (atomLeft ⟨11400,by decide⟩) (atomRight ⟨11400,by decide⟩) := by
  have hs : atomSpan ⟨11400,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11400,by decide⟩ = (⟨3946062943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11400,by decide⟩ = (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11400_0_0j0
  · exact n11400_0_0j1
  · exact n11400_0_0j2
  · exact n11400_0_0j3
  · exact n11400_0_0j4
  · exact n11400_0_0j5
  · exact n11400_0_0j6
  · exact n11400_0_0j7
  · exact n11400_0_0j8
  · exact n11400_0_0j9
  · exact n11400_0_0j10
private theorem n11401_0_0j0 : SpanFeatureComponent (atomOwner ⟨11401,by decide⟩) 139 (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) (⟨18269309,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11401_0_0v (by simp) n11401_0_0t0
private theorem n11401_0_0j1 : SpanFeatureComponent (atomOwner ⟨11401,by decide⟩) 139 (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) (⟨18269309,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11401_0_0v (by simp) n11401_0_0t1
private theorem n11401_0_0j2 : SpanFeatureComponent (atomOwner ⟨11401,by decide⟩) 139 (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) (⟨18269309,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11401_0_0v (by simp) n11401_0_0t2
private theorem n11401_0_0j3 : SpanFeatureComponent (atomOwner ⟨11401,by decide⟩) 139 (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) (⟨18269309,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11401_0_0v (by simp) n11401_0_0t3
private theorem n11401_0_0j5 : SpanFeatureComponent (atomOwner ⟨11401,by decide⟩) 139 (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) (⟨18269309,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11401_0_0v (by simp) n11401_0_0t5
private theorem n11401_0_0j6 : SpanFeatureComponent (atomOwner ⟨11401,by decide⟩) 139 (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) (⟨18269309,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11401_0_0v (fun _ => activeSpan139) n11401_0_0t6
private theorem n11401_0_0j7 : SpanFeatureComponent (atomOwner ⟨11401,by decide⟩) 139 (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) (⟨18269309,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11401_0_0v (by simp) n11401_0_0t7
private theorem n11401_0_0j8 : SpanFeatureComponent (atomOwner ⟨11401,by decide⟩) 139 (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) (⟨18269309,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11401_0_0v (by simp) n11401_0_0t8
private theorem n11401_0_0j9 : SpanFeatureComponent (atomOwner ⟨11401,by decide⟩) 139 (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) (⟨18269309,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11401_0_0v (by simp) n11401_0_0t9
private theorem n11401_0_0j4 : SpanFeatureComponent (atomOwner ⟨11401,by decide⟩) 139 (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) (⟨18269309,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11401_valid endpointValue11402_valid endpointPass11401_4
private theorem n11401_0_0j10 : SpanFeatureComponent (atomOwner ⟨11401,by decide⟩) 139 (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) (⟨18269309,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11401_valid endpointValue11402_valid endpointPass11401_10
theorem atomReplay11401 : Numerics.SpanFeatureBounds (atomOwner ⟨11401,by decide⟩) (atomSpan ⟨11401,by decide⟩) (atomLeft ⟨11401,by decide⟩) (atomRight ⟨11401,by decide⟩) := by
  have hs : atomSpan ⟨11401,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11401,by decide⟩ = (⟨6313786913,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11401,by decide⟩ = (⟨18269309,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11401_0_0j0
  · exact n11401_0_0j1
  · exact n11401_0_0j2
  · exact n11401_0_0j3
  · exact n11401_0_0j4
  · exact n11401_0_0j5
  · exact n11401_0_0j6
  · exact n11401_0_0j7
  · exact n11401_0_0j8
  · exact n11401_0_0j9
  · exact n11401_0_0j10
private theorem n11402_0_0j0 : SpanFeatureComponent (atomOwner ⟨11402,by decide⟩) 139 (⟨18269309,26214400,by decide,by decide⟩ : ℚ) (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11402_0_0v (by simp) n11402_0_0t0
private theorem n11402_0_0j1 : SpanFeatureComponent (atomOwner ⟨11402,by decide⟩) 139 (⟨18269309,26214400,by decide,by decide⟩ : ℚ) (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11402_0_0v (by simp) n11402_0_0t1
private theorem n11402_0_0j2 : SpanFeatureComponent (atomOwner ⟨11402,by decide⟩) 139 (⟨18269309,26214400,by decide,by decide⟩ : ℚ) (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11402_0_0v (by simp) n11402_0_0t2
private theorem n11402_0_0j3 : SpanFeatureComponent (atomOwner ⟨11402,by decide⟩) 139 (⟨18269309,26214400,by decide,by decide⟩ : ℚ) (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11402_0_0v (by simp) n11402_0_0t3
private theorem n11402_0_0j5 : SpanFeatureComponent (atomOwner ⟨11402,by decide⟩) 139 (⟨18269309,26214400,by decide,by decide⟩ : ℚ) (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11402_0_0v (by simp) n11402_0_0t5
private theorem n11402_0_0j6 : SpanFeatureComponent (atomOwner ⟨11402,by decide⟩) 139 (⟨18269309,26214400,by decide,by decide⟩ : ℚ) (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11402_0_0v (fun _ => activeSpan139) n11402_0_0t6
private theorem n11402_0_0j7 : SpanFeatureComponent (atomOwner ⟨11402,by decide⟩) 139 (⟨18269309,26214400,by decide,by decide⟩ : ℚ) (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11402_0_0v (by simp) n11402_0_0t7
private theorem n11402_0_0j8 : SpanFeatureComponent (atomOwner ⟨11402,by decide⟩) 139 (⟨18269309,26214400,by decide,by decide⟩ : ℚ) (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11402_0_0v (by simp) n11402_0_0t8
private theorem n11402_0_0j9 : SpanFeatureComponent (atomOwner ⟨11402,by decide⟩) 139 (⟨18269309,26214400,by decide,by decide⟩ : ℚ) (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11402_0_0v (by simp) n11402_0_0t9
private theorem n11402_0_0j4 : SpanFeatureComponent (atomOwner ⟨11402,by decide⟩) 139 (⟨18269309,26214400,by decide,by decide⟩ : ℚ) (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11402_valid endpointValue11403_valid endpointPass11402_4
private theorem n11402_0_0j10 : SpanFeatureComponent (atomOwner ⟨11402,by decide⟩) 139 (⟨18269309,26214400,by decide,by decide⟩ : ℚ) (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11402_valid endpointValue11403_valid endpointPass11402_10
theorem atomReplay11402 : Numerics.SpanFeatureBounds (atomOwner ⟨11402,by decide⟩) (atomSpan ⟨11402,by decide⟩) (atomLeft ⟨11402,by decide⟩) (atomRight ⟨11402,by decide⟩) := by
  have hs : atomSpan ⟨11402,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11402,by decide⟩ = (⟨18269309,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11402,by decide⟩ = (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11402_0_0j0
  · exact n11402_0_0j1
  · exact n11402_0_0j2
  · exact n11402_0_0j3
  · exact n11402_0_0j4
  · exact n11402_0_0j5
  · exact n11402_0_0j6
  · exact n11402_0_0j7
  · exact n11402_0_0j8
  · exact n11402_0_0j9
  · exact n11402_0_0j10
private theorem n11403_0_0j0 : SpanFeatureComponent (atomOwner ⟨11403,by decide⟩) 139 (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) (⟨157851149,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11403_0_0v (by simp) n11403_0_0t0
private theorem n11403_0_0j1 : SpanFeatureComponent (atomOwner ⟨11403,by decide⟩) 139 (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) (⟨157851149,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11403_0_0v (by simp) n11403_0_0t1
private theorem n11403_0_0j2 : SpanFeatureComponent (atomOwner ⟨11403,by decide⟩) 139 (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) (⟨157851149,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11403_0_0v (by simp) n11403_0_0t2
private theorem n11403_0_0j3 : SpanFeatureComponent (atomOwner ⟨11403,by decide⟩) 139 (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) (⟨157851149,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11403_0_0v (by simp) n11403_0_0t3
private theorem n11403_0_0j5 : SpanFeatureComponent (atomOwner ⟨11403,by decide⟩) 139 (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) (⟨157851149,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11403_0_0v (by simp) n11403_0_0t5
private theorem n11403_0_0j6 : SpanFeatureComponent (atomOwner ⟨11403,by decide⟩) 139 (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) (⟨157851149,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11403_0_0v (fun _ => activeSpan139) n11403_0_0t6
private theorem n11403_0_0j7 : SpanFeatureComponent (atomOwner ⟨11403,by decide⟩) 139 (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) (⟨157851149,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11403_0_0v (by simp) n11403_0_0t7
private theorem n11403_0_0j8 : SpanFeatureComponent (atomOwner ⟨11403,by decide⟩) 139 (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) (⟨157851149,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11403_0_0v (by simp) n11403_0_0t8
private theorem n11403_0_0j9 : SpanFeatureComponent (atomOwner ⟨11403,by decide⟩) 139 (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) (⟨157851149,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11403_0_0v (by simp) n11403_0_0t9
private theorem n11403_0_0j4 : SpanFeatureComponent (atomOwner ⟨11403,by decide⟩) 139 (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) (⟨157851149,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11403_valid endpointValue11404_valid endpointPass11403_4
private theorem n11403_0_0j10 : SpanFeatureComponent (atomOwner ⟨11403,by decide⟩) 139 (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) (⟨157851149,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11403_valid endpointValue11404_valid endpointPass11403_10
theorem atomReplay11403 : Numerics.SpanFeatureBounds (atomOwner ⟨11403,by decide⟩) (atomSpan ⟨11403,by decide⟩) (atomLeft ⟨11403,by decide⟩) (atomRight ⟨11403,by decide⟩) := by
  have hs : atomSpan ⟨11403,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11403,by decide⟩ = (⟨31569797699,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11403,by decide⟩ = (⟨157851149,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11403_0_0j0
  · exact n11403_0_0j1
  · exact n11403_0_0j2
  · exact n11403_0_0j3
  · exact n11403_0_0j4
  · exact n11403_0_0j5
  · exact n11403_0_0j6
  · exact n11403_0_0j7
  · exact n11403_0_0j8
  · exact n11403_0_0j9
  · exact n11403_0_0j10
private theorem n11404_0_0j0 : SpanFeatureComponent (atomOwner ⟨11404,by decide⟩) 139 (⟨157851149,226492416,by decide,by decide⟩ : ℚ) (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11404_0_0v (by simp) n11404_0_0t0
private theorem n11404_0_0j1 : SpanFeatureComponent (atomOwner ⟨11404,by decide⟩) 139 (⟨157851149,226492416,by decide,by decide⟩ : ℚ) (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11404_0_0v (by simp) n11404_0_0t1
private theorem n11404_0_0j2 : SpanFeatureComponent (atomOwner ⟨11404,by decide⟩) 139 (⟨157851149,226492416,by decide,by decide⟩ : ℚ) (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11404_0_0v (by simp) n11404_0_0t2
private theorem n11404_0_0j3 : SpanFeatureComponent (atomOwner ⟨11404,by decide⟩) 139 (⟨157851149,226492416,by decide,by decide⟩ : ℚ) (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11404_0_0v (by simp) n11404_0_0t3
private theorem n11404_0_0j5 : SpanFeatureComponent (atomOwner ⟨11404,by decide⟩) 139 (⟨157851149,226492416,by decide,by decide⟩ : ℚ) (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11404_0_0v (by simp) n11404_0_0t5
private theorem n11404_0_0j6 : SpanFeatureComponent (atomOwner ⟨11404,by decide⟩) 139 (⟨157851149,226492416,by decide,by decide⟩ : ℚ) (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11404_0_0v (fun _ => activeSpan139) n11404_0_0t6
private theorem n11404_0_0j7 : SpanFeatureComponent (atomOwner ⟨11404,by decide⟩) 139 (⟨157851149,226492416,by decide,by decide⟩ : ℚ) (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11404_0_0v (by simp) n11404_0_0t7
private theorem n11404_0_0j8 : SpanFeatureComponent (atomOwner ⟨11404,by decide⟩) 139 (⟨157851149,226492416,by decide,by decide⟩ : ℚ) (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11404_0_0v (by simp) n11404_0_0t8
private theorem n11404_0_0j9 : SpanFeatureComponent (atomOwner ⟨11404,by decide⟩) 139 (⟨157851149,226492416,by decide,by decide⟩ : ℚ) (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11404_0_0v (by simp) n11404_0_0t9
private theorem n11404_0_0j4 : SpanFeatureComponent (atomOwner ⟨11404,by decide⟩) 139 (⟨157851149,226492416,by decide,by decide⟩ : ℚ) (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11404_valid endpointValue11405_valid endpointPass11404_4
private theorem n11404_0_0j10 : SpanFeatureComponent (atomOwner ⟨11404,by decide⟩) 139 (⟨157851149,226492416,by decide,by decide⟩ : ℚ) (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11404_valid endpointValue11405_valid endpointPass11404_10
theorem atomReplay11404 : Numerics.SpanFeatureBounds (atomOwner ⟨11404,by decide⟩) (atomSpan ⟨11404,by decide⟩) (atomLeft ⟨11404,by decide⟩) (atomRight ⟨11404,by decide⟩) := by
  have hs : atomSpan ⟨11404,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11404,by decide⟩ = (⟨157851149,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11404,by decide⟩ = (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11404_0_0j0
  · exact n11404_0_0j1
  · exact n11404_0_0j2
  · exact n11404_0_0j3
  · exact n11404_0_0j4
  · exact n11404_0_0j5
  · exact n11404_0_0j6
  · exact n11404_0_0j7
  · exact n11404_0_0j8
  · exact n11404_0_0j9
  · exact n11404_0_0j10
private theorem n11405_0_0j0 : SpanFeatureComponent (atomOwner ⟨11405,by decide⟩) 139 (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) (⟨12332459,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11405_0_0v (by simp) n11405_0_0t0
private theorem n11405_0_0j1 : SpanFeatureComponent (atomOwner ⟨11405,by decide⟩) 139 (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) (⟨12332459,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11405_0_0v (by simp) n11405_0_0t1
private theorem n11405_0_0j2 : SpanFeatureComponent (atomOwner ⟨11405,by decide⟩) 139 (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) (⟨12332459,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11405_0_0v (by simp) n11405_0_0t2
private theorem n11405_0_0j3 : SpanFeatureComponent (atomOwner ⟨11405,by decide⟩) 139 (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) (⟨12332459,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11405_0_0v (by simp) n11405_0_0t3
private theorem n11405_0_0j5 : SpanFeatureComponent (atomOwner ⟨11405,by decide⟩) 139 (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) (⟨12332459,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11405_0_0v (by simp) n11405_0_0t5
private theorem n11405_0_0j6 : SpanFeatureComponent (atomOwner ⟨11405,by decide⟩) 139 (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) (⟨12332459,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11405_0_0v (fun _ => activeSpan139) n11405_0_0t6
private theorem n11405_0_0j7 : SpanFeatureComponent (atomOwner ⟨11405,by decide⟩) 139 (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) (⟨12332459,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11405_0_0v (by simp) n11405_0_0t7
private theorem n11405_0_0j8 : SpanFeatureComponent (atomOwner ⟨11405,by decide⟩) 139 (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) (⟨12332459,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11405_0_0v (by simp) n11405_0_0t8
private theorem n11405_0_0j9 : SpanFeatureComponent (atomOwner ⟨11405,by decide⟩) 139 (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) (⟨12332459,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11405_0_0v (by simp) n11405_0_0t9
private theorem n11405_0_0j4 : SpanFeatureComponent (atomOwner ⟨11405,by decide⟩) 139 (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) (⟨12332459,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11405_valid endpointValue11406_valid endpointPass11405_4
private theorem n11405_0_0j10 : SpanFeatureComponent (atomOwner ⟨11405,by decide⟩) 139 (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) (⟨12332459,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11405_valid endpointValue11406_valid endpointPass11405_10
theorem atomReplay11405 : Numerics.SpanFeatureBounds (atomOwner ⟨11405,by decide⟩) (atomSpan ⟨11405,by decide⟩) (atomLeft ⟨11405,by decide⟩) (atomRight ⟨11405,by decide⟩) := by
  have hs : atomSpan ⟨11405,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11405,by decide⟩ = (⟨1169283787,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11405,by decide⟩ = (⟨12332459,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11405_0_0j0
  · exact n11405_0_0j1
  · exact n11405_0_0j2
  · exact n11405_0_0j3
  · exact n11405_0_0j4
  · exact n11405_0_0j5
  · exact n11405_0_0j6
  · exact n11405_0_0j7
  · exact n11405_0_0j8
  · exact n11405_0_0j9
  · exact n11405_0_0j10
private theorem n11406_0_0j0 : SpanFeatureComponent (atomOwner ⟨11406,by decide⟩) 139 (⟨12332459,17694720,by decide,by decide⟩ : ℚ) (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11406_0_0v (by simp) n11406_0_0t0
private theorem n11406_0_0j1 : SpanFeatureComponent (atomOwner ⟨11406,by decide⟩) 139 (⟨12332459,17694720,by decide,by decide⟩ : ℚ) (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11406_0_0v (by simp) n11406_0_0t1
private theorem n11406_0_0j2 : SpanFeatureComponent (atomOwner ⟨11406,by decide⟩) 139 (⟨12332459,17694720,by decide,by decide⟩ : ℚ) (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11406_0_0v (by simp) n11406_0_0t2
private theorem n11406_0_0j3 : SpanFeatureComponent (atomOwner ⟨11406,by decide⟩) 139 (⟨12332459,17694720,by decide,by decide⟩ : ℚ) (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11406_0_0v (by simp) n11406_0_0t3
private theorem n11406_0_0j5 : SpanFeatureComponent (atomOwner ⟨11406,by decide⟩) 139 (⟨12332459,17694720,by decide,by decide⟩ : ℚ) (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11406_0_0v (by simp) n11406_0_0t5
private theorem n11406_0_0j6 : SpanFeatureComponent (atomOwner ⟨11406,by decide⟩) 139 (⟨12332459,17694720,by decide,by decide⟩ : ℚ) (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11406_0_0v (fun _ => activeSpan139) n11406_0_0t6
private theorem n11406_0_0j7 : SpanFeatureComponent (atomOwner ⟨11406,by decide⟩) 139 (⟨12332459,17694720,by decide,by decide⟩ : ℚ) (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11406_0_0v (by simp) n11406_0_0t7
private theorem n11406_0_0j8 : SpanFeatureComponent (atomOwner ⟨11406,by decide⟩) 139 (⟨12332459,17694720,by decide,by decide⟩ : ℚ) (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11406_0_0v (by simp) n11406_0_0t8
private theorem n11406_0_0j9 : SpanFeatureComponent (atomOwner ⟨11406,by decide⟩) 139 (⟨12332459,17694720,by decide,by decide⟩ : ℚ) (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11406_0_0v (by simp) n11406_0_0t9
private theorem n11406_0_0j4 : SpanFeatureComponent (atomOwner ⟨11406,by decide⟩) 139 (⟨12332459,17694720,by decide,by decide⟩ : ℚ) (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11406_valid endpointValue11407_valid endpointPass11406_4
private theorem n11406_0_0j10 : SpanFeatureComponent (atomOwner ⟨11406,by decide⟩) 139 (⟨12332459,17694720,by decide,by decide⟩ : ℚ) (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11406_valid endpointValue11407_valid endpointPass11406_10
theorem atomReplay11406 : Numerics.SpanFeatureBounds (atomOwner ⟨11406,by decide⟩) (atomSpan ⟨11406,by decide⟩) (atomLeft ⟨11406,by decide⟩) (atomRight ⟨11406,by decide⟩) := by
  have hs : atomSpan ⟨11406,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11406,by decide⟩ = (⟨12332459,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11406,by decide⟩ = (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11406_0_0j0
  · exact n11406_0_0j1
  · exact n11406_0_0j2
  · exact n11406_0_0j3
  · exact n11406_0_0j4
  · exact n11406_0_0j5
  · exact n11406_0_0j6
  · exact n11406_0_0j7
  · exact n11406_0_0j8
  · exact n11406_0_0j9
  · exact n11406_0_0j10
private theorem n11407_0_0j0 : SpanFeatureComponent (atomOwner ⟨11407,by decide⟩) 139 (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) (⟨146166489,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11407_0_0v (by simp) n11407_0_0t0
private theorem n11407_0_0j1 : SpanFeatureComponent (atomOwner ⟨11407,by decide⟩) 139 (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) (⟨146166489,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11407_0_0v (by simp) n11407_0_0t1
private theorem n11407_0_0j2 : SpanFeatureComponent (atomOwner ⟨11407,by decide⟩) 139 (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) (⟨146166489,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11407_0_0v (by simp) n11407_0_0t2
private theorem n11407_0_0j3 : SpanFeatureComponent (atomOwner ⟨11407,by decide⟩) 139 (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) (⟨146166489,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11407_0_0v (by simp) n11407_0_0t3
private theorem n11407_0_0j5 : SpanFeatureComponent (atomOwner ⟨11407,by decide⟩) 139 (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) (⟨146166489,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11407_0_0v (by simp) n11407_0_0t5
private theorem n11407_0_0j6 : SpanFeatureComponent (atomOwner ⟨11407,by decide⟩) 139 (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) (⟨146166489,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11407_0_0v (fun _ => activeSpan139) n11407_0_0t6
private theorem n11407_0_0j7 : SpanFeatureComponent (atomOwner ⟨11407,by decide⟩) 139 (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) (⟨146166489,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11407_0_0v (by simp) n11407_0_0t7
private theorem n11407_0_0j8 : SpanFeatureComponent (atomOwner ⟨11407,by decide⟩) 139 (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) (⟨146166489,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11407_0_0v (by simp) n11407_0_0t8
private theorem n11407_0_0j9 : SpanFeatureComponent (atomOwner ⟨11407,by decide⟩) 139 (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) (⟨146166489,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11407_0_0v (by simp) n11407_0_0t9
private theorem n11407_0_0j4 : SpanFeatureComponent (atomOwner ⟨11407,by decide⟩) 139 (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) (⟨146166489,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11407_valid endpointValue11408_valid endpointPass11407_4
private theorem n11407_0_0j10 : SpanFeatureComponent (atomOwner ⟨11407,by decide⟩) 139 (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) (⟨146166489,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11407_valid endpointValue11408_valid endpointPass11407_10
theorem atomReplay11407 : Numerics.SpanFeatureBounds (atomOwner ⟨11407,by decide⟩) (atomSpan ⟨11407,by decide⟩) (atomLeft ⟨11407,by decide⟩) (atomRight ⟨11407,by decide⟩) := by
  have hs : atomSpan ⟨11407,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11407,by decide⟩ = (⟨31571528167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11407,by decide⟩ = (⟨146166489,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11407_0_0j0
  · exact n11407_0_0j1
  · exact n11407_0_0j2
  · exact n11407_0_0j3
  · exact n11407_0_0j4
  · exact n11407_0_0j5
  · exact n11407_0_0j6
  · exact n11407_0_0j7
  · exact n11407_0_0j8
  · exact n11407_0_0j9
  · exact n11407_0_0j10
private theorem n11408_0_0j0 : SpanFeatureComponent (atomOwner ⟨11408,by decide⟩) 139 (⟨146166489,209715200,by decide,by decide⟩ : ℚ) (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11408_0_0v (by simp) n11408_0_0t0
private theorem n11408_0_0j1 : SpanFeatureComponent (atomOwner ⟨11408,by decide⟩) 139 (⟨146166489,209715200,by decide,by decide⟩ : ℚ) (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11408_0_0v (by simp) n11408_0_0t1
private theorem n11408_0_0j2 : SpanFeatureComponent (atomOwner ⟨11408,by decide⟩) 139 (⟨146166489,209715200,by decide,by decide⟩ : ℚ) (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11408_0_0v (by simp) n11408_0_0t2
private theorem n11408_0_0j3 : SpanFeatureComponent (atomOwner ⟨11408,by decide⟩) 139 (⟨146166489,209715200,by decide,by decide⟩ : ℚ) (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11408_0_0v (by simp) n11408_0_0t3
private theorem n11408_0_0j5 : SpanFeatureComponent (atomOwner ⟨11408,by decide⟩) 139 (⟨146166489,209715200,by decide,by decide⟩ : ℚ) (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11408_0_0v (by simp) n11408_0_0t5
private theorem n11408_0_0j6 : SpanFeatureComponent (atomOwner ⟨11408,by decide⟩) 139 (⟨146166489,209715200,by decide,by decide⟩ : ℚ) (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11408_0_0v (fun _ => activeSpan139) n11408_0_0t6
private theorem n11408_0_0j7 : SpanFeatureComponent (atomOwner ⟨11408,by decide⟩) 139 (⟨146166489,209715200,by decide,by decide⟩ : ℚ) (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11408_0_0v (by simp) n11408_0_0t7
private theorem n11408_0_0j8 : SpanFeatureComponent (atomOwner ⟨11408,by decide⟩) 139 (⟨146166489,209715200,by decide,by decide⟩ : ℚ) (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11408_0_0v (by simp) n11408_0_0t8
private theorem n11408_0_0j9 : SpanFeatureComponent (atomOwner ⟨11408,by decide⟩) 139 (⟨146166489,209715200,by decide,by decide⟩ : ℚ) (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11408_0_0v (by simp) n11408_0_0t9
private theorem n11408_0_0j4 : SpanFeatureComponent (atomOwner ⟨11408,by decide⟩) 139 (⟨146166489,209715200,by decide,by decide⟩ : ℚ) (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11408_valid endpointValue11409_valid endpointPass11408_4
private theorem n11408_0_0j10 : SpanFeatureComponent (atomOwner ⟨11408,by decide⟩) 139 (⟨146166489,209715200,by decide,by decide⟩ : ℚ) (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11408_valid endpointValue11409_valid endpointPass11408_10
theorem atomReplay11408 : Numerics.SpanFeatureBounds (atomOwner ⟨11408,by decide⟩) (atomSpan ⟨11408,by decide⟩) (atomLeft ⟨11408,by decide⟩) (atomRight ⟨11408,by decide⟩) := by
  have hs : atomSpan ⟨11408,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11408,by decide⟩ = (⟨146166489,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11408,by decide⟩ = (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11408_0_0j0
  · exact n11408_0_0j1
  · exact n11408_0_0j2
  · exact n11408_0_0j3
  · exact n11408_0_0j4
  · exact n11408_0_0j5
  · exact n11408_0_0j6
  · exact n11408_0_0j7
  · exact n11408_0_0j8
  · exact n11408_0_0j9
  · exact n11408_0_0j10
private theorem n11409_0_0j0 : SpanFeatureComponent (atomOwner ⟨11409,by decide⟩) 139 (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) (⟨493325461,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11409_0_0v (by simp) n11409_0_0t0
private theorem n11409_0_0j1 : SpanFeatureComponent (atomOwner ⟨11409,by decide⟩) 139 (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) (⟨493325461,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11409_0_0v (by simp) n11409_0_0t1
private theorem n11409_0_0j2 : SpanFeatureComponent (atomOwner ⟨11409,by decide⟩) 139 (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) (⟨493325461,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11409_0_0v (by simp) n11409_0_0t2
private theorem n11409_0_0j3 : SpanFeatureComponent (atomOwner ⟨11409,by decide⟩) 139 (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) (⟨493325461,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11409_0_0v (by simp) n11409_0_0t3
private theorem n11409_0_0j5 : SpanFeatureComponent (atomOwner ⟨11409,by decide⟩) 139 (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) (⟨493325461,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11409_0_0v (by simp) n11409_0_0t5
private theorem n11409_0_0j6 : SpanFeatureComponent (atomOwner ⟨11409,by decide⟩) 139 (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) (⟨493325461,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11409_0_0v (fun _ => activeSpan139) n11409_0_0t6
private theorem n11409_0_0j7 : SpanFeatureComponent (atomOwner ⟨11409,by decide⟩) 139 (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) (⟨493325461,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11409_0_0v (by simp) n11409_0_0t7
private theorem n11409_0_0j8 : SpanFeatureComponent (atomOwner ⟨11409,by decide⟩) 139 (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) (⟨493325461,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11409_0_0v (by simp) n11409_0_0t8
private theorem n11409_0_0j9 : SpanFeatureComponent (atomOwner ⟨11409,by decide⟩) 139 (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) (⟨493325461,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11409_0_0v (by simp) n11409_0_0t9
private theorem n11409_0_0j4 : SpanFeatureComponent (atomOwner ⟨11409,by decide⟩) 139 (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) (⟨493325461,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11409_valid endpointValue11410_valid endpointPass11409_4
private theorem n11409_0_0j10 : SpanFeatureComponent (atomOwner ⟨11409,by decide⟩) 139 (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) (⟨493325461,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11409_valid endpointValue11410_valid endpointPass11409_10
theorem atomReplay11409 : Numerics.SpanFeatureBounds (atomOwner ⟨11409,by decide⟩) (atomSpan ⟨11409,by decide⟩) (atomLeft ⟨11409,by decide⟩) (atomRight ⟨11409,by decide⟩) := by
  have hs : atomSpan ⟨11409,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11409,by decide⟩ = (⟨6314479081,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11409,by decide⟩ = (⟨493325461,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11409_0_0j0
  · exact n11409_0_0j1
  · exact n11409_0_0j2
  · exact n11409_0_0j3
  · exact n11409_0_0j4
  · exact n11409_0_0j5
  · exact n11409_0_0j6
  · exact n11409_0_0j7
  · exact n11409_0_0j8
  · exact n11409_0_0j9
  · exact n11409_0_0j10
private theorem n11410_0_0j0 : SpanFeatureComponent (atomOwner ⟨11410,by decide⟩) 139 (⟨493325461,707788800,by decide,by decide⟩ : ℚ) (⟨233876029,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11410_0_0v (by simp) n11410_0_0t0
private theorem n11410_0_0j1 : SpanFeatureComponent (atomOwner ⟨11410,by decide⟩) 139 (⟨493325461,707788800,by decide,by decide⟩ : ℚ) (⟨233876029,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11410_0_0v (by simp) n11410_0_0t1
private theorem n11410_0_0j2 : SpanFeatureComponent (atomOwner ⟨11410,by decide⟩) 139 (⟨493325461,707788800,by decide,by decide⟩ : ℚ) (⟨233876029,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11410_0_0v (by simp) n11410_0_0t2
private theorem n11410_0_0j3 : SpanFeatureComponent (atomOwner ⟨11410,by decide⟩) 139 (⟨493325461,707788800,by decide,by decide⟩ : ℚ) (⟨233876029,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11410_0_0v (by simp) n11410_0_0t3
private theorem n11410_0_0j5 : SpanFeatureComponent (atomOwner ⟨11410,by decide⟩) 139 (⟨493325461,707788800,by decide,by decide⟩ : ℚ) (⟨233876029,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11410_0_0v (by simp) n11410_0_0t5
private theorem n11410_0_0j6 : SpanFeatureComponent (atomOwner ⟨11410,by decide⟩) 139 (⟨493325461,707788800,by decide,by decide⟩ : ℚ) (⟨233876029,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11410_0_0v (fun _ => activeSpan139) n11410_0_0t6
private theorem n11410_0_0j7 : SpanFeatureComponent (atomOwner ⟨11410,by decide⟩) 139 (⟨493325461,707788800,by decide,by decide⟩ : ℚ) (⟨233876029,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11410_0_0v (by simp) n11410_0_0t7
private theorem n11410_0_0j8 : SpanFeatureComponent (atomOwner ⟨11410,by decide⟩) 139 (⟨493325461,707788800,by decide,by decide⟩ : ℚ) (⟨233876029,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11410_0_0v (by simp) n11410_0_0t8
private theorem n11410_0_0j9 : SpanFeatureComponent (atomOwner ⟨11410,by decide⟩) 139 (⟨493325461,707788800,by decide,by decide⟩ : ℚ) (⟨233876029,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11410_0_0v (by simp) n11410_0_0t9
private theorem n11410_0_0j4 : SpanFeatureComponent (atomOwner ⟨11410,by decide⟩) 139 (⟨493325461,707788800,by decide,by decide⟩ : ℚ) (⟨233876029,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11410_valid endpointValue11411_valid endpointPass11410_4
private theorem n11410_0_0j10 : SpanFeatureComponent (atomOwner ⟨11410,by decide⟩) 139 (⟨493325461,707788800,by decide,by decide⟩ : ℚ) (⟨233876029,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11410_valid endpointValue11411_valid endpointPass11410_10
theorem atomReplay11410 : Numerics.SpanFeatureBounds (atomOwner ⟨11410,by decide⟩) (atomSpan ⟨11410,by decide⟩) (atomLeft ⟨11410,by decide⟩) (atomRight ⟨11410,by decide⟩) := by
  have hs : atomSpan ⟨11410,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11410,by decide⟩ = (⟨493325461,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11410,by decide⟩ = (⟨233876029,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11410_0_0j0
  · exact n11410_0_0j1
  · exact n11410_0_0j2
  · exact n11410_0_0j3
  · exact n11410_0_0j4
  · exact n11410_0_0j5
  · exact n11410_0_0j6
  · exact n11410_0_0j7
  · exact n11410_0_0j8
  · exact n11410_0_0j9
  · exact n11410_0_0j10
private theorem n11411_0_0j0 : SpanFeatureComponent (atomOwner ⟨11411,by decide⟩) 139 (⟨233876029,335544320,by decide,by decide⟩ : ℚ) (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11411_0_0v (by simp) n11411_0_0t0
private theorem n11411_0_0j1 : SpanFeatureComponent (atomOwner ⟨11411,by decide⟩) 139 (⟨233876029,335544320,by decide,by decide⟩ : ℚ) (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11411_0_0v (by simp) n11411_0_0t1
private theorem n11411_0_0j2 : SpanFeatureComponent (atomOwner ⟨11411,by decide⟩) 139 (⟨233876029,335544320,by decide,by decide⟩ : ℚ) (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11411_0_0v (by simp) n11411_0_0t2
private theorem n11411_0_0j3 : SpanFeatureComponent (atomOwner ⟨11411,by decide⟩) 139 (⟨233876029,335544320,by decide,by decide⟩ : ℚ) (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11411_0_0v (by simp) n11411_0_0t3
private theorem n11411_0_0j5 : SpanFeatureComponent (atomOwner ⟨11411,by decide⟩) 139 (⟨233876029,335544320,by decide,by decide⟩ : ℚ) (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11411_0_0v (by simp) n11411_0_0t5
private theorem n11411_0_0j6 : SpanFeatureComponent (atomOwner ⟨11411,by decide⟩) 139 (⟨233876029,335544320,by decide,by decide⟩ : ℚ) (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11411_0_0v (fun _ => activeSpan139) n11411_0_0t6
private theorem n11411_0_0j7 : SpanFeatureComponent (atomOwner ⟨11411,by decide⟩) 139 (⟨233876029,335544320,by decide,by decide⟩ : ℚ) (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11411_0_0v (by simp) n11411_0_0t7
private theorem n11411_0_0j8 : SpanFeatureComponent (atomOwner ⟨11411,by decide⟩) 139 (⟨233876029,335544320,by decide,by decide⟩ : ℚ) (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11411_0_0v (by simp) n11411_0_0t8
private theorem n11411_0_0j9 : SpanFeatureComponent (atomOwner ⟨11411,by decide⟩) 139 (⟨233876029,335544320,by decide,by decide⟩ : ℚ) (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11411_0_0v (by simp) n11411_0_0t9
private theorem n11411_0_0j4 : SpanFeatureComponent (atomOwner ⟨11411,by decide⟩) 139 (⟨233876029,335544320,by decide,by decide⟩ : ℚ) (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11411_valid endpointValue11412_valid endpointPass11411_4
private theorem n11411_0_0j10 : SpanFeatureComponent (atomOwner ⟨11411,by decide⟩) 139 (⟨233876029,335544320,by decide,by decide⟩ : ℚ) (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11411_valid endpointValue11412_valid endpointPass11411_10
theorem atomReplay11411 : Numerics.SpanFeatureBounds (atomOwner ⟨11411,by decide⟩) (atomSpan ⟨11411,by decide⟩) (atomLeft ⟨11411,by decide⟩) (atomRight ⟨11411,by decide⟩) := by
  have hs : atomSpan ⟨11411,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11411,by decide⟩ = (⟨233876029,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11411,by decide⟩ = (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11411_0_0j0
  · exact n11411_0_0j1
  · exact n11411_0_0j2
  · exact n11411_0_0j3
  · exact n11411_0_0j4
  · exact n11411_0_0j5
  · exact n11411_0_0j6
  · exact n11411_0_0j7
  · exact n11411_0_0j8
  · exact n11411_0_0j9
  · exact n11411_0_0j10
private theorem n11412_0_0j0 : SpanFeatureComponent (atomOwner ⟨11412,by decide⟩) 139 (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11412_0_0v (by simp) n11412_0_0t0
private theorem n11412_0_0j1 : SpanFeatureComponent (atomOwner ⟨11412,by decide⟩) 139 (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11412_0_0v (by simp) n11412_0_0t1
private theorem n11412_0_0j2 : SpanFeatureComponent (atomOwner ⟨11412,by decide⟩) 139 (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11412_0_0v (by simp) n11412_0_0t2
private theorem n11412_0_0j3 : SpanFeatureComponent (atomOwner ⟨11412,by decide⟩) 139 (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11412_0_0v (by simp) n11412_0_0t3
private theorem n11412_0_0j5 : SpanFeatureComponent (atomOwner ⟨11412,by decide⟩) 139 (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11412_0_0v (by simp) n11412_0_0t5
private theorem n11412_0_0j6 : SpanFeatureComponent (atomOwner ⟨11412,by decide⟩) 139 (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11412_0_0v (fun _ => activeSpan139) n11412_0_0t6
private theorem n11412_0_0j7 : SpanFeatureComponent (atomOwner ⟨11412,by decide⟩) 139 (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11412_0_0v (by simp) n11412_0_0t7
private theorem n11412_0_0j8 : SpanFeatureComponent (atomOwner ⟨11412,by decide⟩) 139 (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11412_0_0v (by simp) n11412_0_0t8
private theorem n11412_0_0j9 : SpanFeatureComponent (atomOwner ⟨11412,by decide⟩) 139 (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11412_0_0v (by simp) n11412_0_0t9
private theorem n11412_0_0j4 : SpanFeatureComponent (atomOwner ⟨11412,by decide⟩) 139 (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11412_valid endpointValue11413_valid endpointPass11412_4
private theorem n11412_0_0j10 : SpanFeatureComponent (atomOwner ⟨11412,by decide⟩) 139 (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11412_valid endpointValue11413_valid endpointPass11412_10
theorem atomReplay11412 : Numerics.SpanFeatureBounds (atomOwner ⟨11412,by decide⟩) (atomSpan ⟨11412,by decide⟩) (atomLeft ⟨11412,by decide⟩) (atomRight ⟨11412,by decide⟩) := by
  have hs : atomSpan ⟨11412,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11412,by decide⟩ = (⟨3946712329,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11412,by decide⟩ = (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11412_0_0j0
  · exact n11412_0_0j1
  · exact n11412_0_0j2
  · exact n11412_0_0j3
  · exact n11412_0_0j4
  · exact n11412_0_0j5
  · exact n11412_0_0j6
  · exact n11412_0_0j7
  · exact n11412_0_0j8
  · exact n11412_0_0j9
  · exact n11412_0_0j10
private theorem n11413_0_0j0 : SpanFeatureComponent (atomOwner ⟨11413,by decide⟩) 139 (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) (⟨57101,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11413_0_0v (by simp) n11413_0_0t0
private theorem n11413_0_0j1 : SpanFeatureComponent (atomOwner ⟨11413,by decide⟩) 139 (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) (⟨57101,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11413_0_0v (by simp) n11413_0_0t1
private theorem n11413_0_0j2 : SpanFeatureComponent (atomOwner ⟨11413,by decide⟩) 139 (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) (⟨57101,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11413_0_0v (by simp) n11413_0_0t2
private theorem n11413_0_0j3 : SpanFeatureComponent (atomOwner ⟨11413,by decide⟩) 139 (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) (⟨57101,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11413_0_0v (by simp) n11413_0_0t3
private theorem n11413_0_0j5 : SpanFeatureComponent (atomOwner ⟨11413,by decide⟩) 139 (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) (⟨57101,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11413_0_0v (by simp) n11413_0_0t5
private theorem n11413_0_0j6 : SpanFeatureComponent (atomOwner ⟨11413,by decide⟩) 139 (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) (⟨57101,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11413_0_0v (fun _ => activeSpan139) n11413_0_0t6
private theorem n11413_0_0j7 : SpanFeatureComponent (atomOwner ⟨11413,by decide⟩) 139 (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) (⟨57101,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11413_0_0v (by simp) n11413_0_0t7
private theorem n11413_0_0j8 : SpanFeatureComponent (atomOwner ⟨11413,by decide⟩) 139 (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) (⟨57101,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11413_0_0v (by simp) n11413_0_0t8
private theorem n11413_0_0j9 : SpanFeatureComponent (atomOwner ⟨11413,by decide⟩) 139 (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) (⟨57101,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11413_0_0v (by simp) n11413_0_0t9
private theorem n11413_0_0j4 : SpanFeatureComponent (atomOwner ⟨11413,by decide⟩) 139 (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) (⟨57101,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11413_valid endpointValue11414_valid endpointPass11413_4
private theorem n11413_0_0j10 : SpanFeatureComponent (atomOwner ⟨11413,by decide⟩) 139 (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) (⟨57101,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11413_valid endpointValue11414_valid endpointPass11413_10
theorem atomReplay11413 : Numerics.SpanFeatureBounds (atomOwner ⟨11413,by decide⟩) (atomSpan ⟨11413,by decide⟩) (atomLeft ⟨11413,by decide⟩) (atomRight ⟨11413,by decide⟩) := by
  have hs : atomSpan ⟨11413,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11413,by decide⟩ = (⟨31574133649,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11413,by decide⟩ = (⟨57101,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11413_0_0j0
  · exact n11413_0_0j1
  · exact n11413_0_0j2
  · exact n11413_0_0j3
  · exact n11413_0_0j4
  · exact n11413_0_0j5
  · exact n11413_0_0j6
  · exact n11413_0_0j7
  · exact n11413_0_0j8
  · exact n11413_0_0j9
  · exact n11413_0_0j10
private theorem n11414_0_0j0 : SpanFeatureComponent (atomOwner ⟨11414,by decide⟩) 139 (⟨57101,81920,by decide,by decide⟩ : ℚ) (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11414_0_0v (by simp) n11414_0_0t0
private theorem n11414_0_0j1 : SpanFeatureComponent (atomOwner ⟨11414,by decide⟩) 139 (⟨57101,81920,by decide,by decide⟩ : ℚ) (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11414_0_0v (by simp) n11414_0_0t1
private theorem n11414_0_0j2 : SpanFeatureComponent (atomOwner ⟨11414,by decide⟩) 139 (⟨57101,81920,by decide,by decide⟩ : ℚ) (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11414_0_0v (by simp) n11414_0_0t2
private theorem n11414_0_0j3 : SpanFeatureComponent (atomOwner ⟨11414,by decide⟩) 139 (⟨57101,81920,by decide,by decide⟩ : ℚ) (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11414_0_0v (by simp) n11414_0_0t3
private theorem n11414_0_0j5 : SpanFeatureComponent (atomOwner ⟨11414,by decide⟩) 139 (⟨57101,81920,by decide,by decide⟩ : ℚ) (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11414_0_0v (by simp) n11414_0_0t5
private theorem n11414_0_0j6 : SpanFeatureComponent (atomOwner ⟨11414,by decide⟩) 139 (⟨57101,81920,by decide,by decide⟩ : ℚ) (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11414_0_0v (fun _ => activeSpan139) n11414_0_0t6
private theorem n11414_0_0j7 : SpanFeatureComponent (atomOwner ⟨11414,by decide⟩) 139 (⟨57101,81920,by decide,by decide⟩ : ℚ) (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11414_0_0v (by simp) n11414_0_0t7
private theorem n11414_0_0j8 : SpanFeatureComponent (atomOwner ⟨11414,by decide⟩) 139 (⟨57101,81920,by decide,by decide⟩ : ℚ) (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11414_0_0v (by simp) n11414_0_0t8
private theorem n11414_0_0j9 : SpanFeatureComponent (atomOwner ⟨11414,by decide⟩) 139 (⟨57101,81920,by decide,by decide⟩ : ℚ) (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11414_0_0v (by simp) n11414_0_0t9
private theorem n11414_0_0j4 : SpanFeatureComponent (atomOwner ⟨11414,by decide⟩) 139 (⟨57101,81920,by decide,by decide⟩ : ℚ) (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11414_valid endpointValue11415_valid endpointPass11414_4
private theorem n11414_0_0j10 : SpanFeatureComponent (atomOwner ⟨11414,by decide⟩) 139 (⟨57101,81920,by decide,by decide⟩ : ℚ) (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11414_valid endpointValue11415_valid endpointPass11414_10
theorem atomReplay11414 : Numerics.SpanFeatureBounds (atomOwner ⟨11414,by decide⟩) (atomSpan ⟨11414,by decide⟩) (atomLeft ⟨11414,by decide⟩) (atomRight ⟨11414,by decide⟩) := by
  have hs : atomSpan ⟨11414,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11414,by decide⟩ = (⟨57101,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11414,by decide⟩ = (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11414_0_0j0
  · exact n11414_0_0j1
  · exact n11414_0_0j2
  · exact n11414_0_0j3
  · exact n11414_0_0j4
  · exact n11414_0_0j5
  · exact n11414_0_0j6
  · exact n11414_0_0j7
  · exact n11414_0_0j8
  · exact n11414_0_0j9
  · exact n11414_0_0j10
private theorem n11415_0_0j0 : SpanFeatureComponent (atomOwner ⟨11415,by decide⟩) 139 (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11415_0_0v (by simp) n11415_0_0t0
private theorem n11415_0_0j1 : SpanFeatureComponent (atomOwner ⟨11415,by decide⟩) 139 (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11415_0_0v (by simp) n11415_0_0t1
private theorem n11415_0_0j2 : SpanFeatureComponent (atomOwner ⟨11415,by decide⟩) 139 (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11415_0_0v (by simp) n11415_0_0t2
private theorem n11415_0_0j3 : SpanFeatureComponent (atomOwner ⟨11415,by decide⟩) 139 (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11415_0_0v (by simp) n11415_0_0t3
private theorem n11415_0_0j5 : SpanFeatureComponent (atomOwner ⟨11415,by decide⟩) 139 (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11415_0_0v (by simp) n11415_0_0t5
private theorem n11415_0_0j6 : SpanFeatureComponent (atomOwner ⟨11415,by decide⟩) 139 (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11415_0_0v (fun _ => activeSpan139) n11415_0_0t6
private theorem n11415_0_0j7 : SpanFeatureComponent (atomOwner ⟨11415,by decide⟩) 139 (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11415_0_0v (by simp) n11415_0_0t7
private theorem n11415_0_0j8 : SpanFeatureComponent (atomOwner ⟨11415,by decide⟩) 139 (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11415_0_0v (by simp) n11415_0_0t8
private theorem n11415_0_0j9 : SpanFeatureComponent (atomOwner ⟨11415,by decide⟩) 139 (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11415_0_0v (by simp) n11415_0_0t9
private theorem n11415_0_0j4 : SpanFeatureComponent (atomOwner ⟨11415,by decide⟩) 139 (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11415_valid endpointValue11416_valid endpointPass11415_4
private theorem n11415_0_0j10 : SpanFeatureComponent (atomOwner ⟨11415,by decide⟩) 139 (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11415_valid endpointValue11416_valid endpointPass11415_10
theorem atomReplay11415 : Numerics.SpanFeatureBounds (atomOwner ⟨11415,by decide⟩) (atomSpan ⟨11415,by decide⟩) (atomLeft ⟨11415,by decide⟩) (atomRight ⟨11415,by decide⟩) := by
  have hs : atomSpan ⟨11415,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11415,by decide⟩ = (⟨31575004559,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11415,by decide⟩ = (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11415_0_0j0
  · exact n11415_0_0j1
  · exact n11415_0_0j2
  · exact n11415_0_0j3
  · exact n11415_0_0j4
  · exact n11415_0_0j5
  · exact n11415_0_0j6
  · exact n11415_0_0j7
  · exact n11415_0_0j8
  · exact n11415_0_0j9
  · exact n11415_0_0j10
private theorem n11416_0_0j0 : SpanFeatureComponent (atomOwner ⟨11416,by decide⟩) 139 (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11416_0_0v (by simp) n11416_0_0t0
private theorem n11416_0_0j1 : SpanFeatureComponent (atomOwner ⟨11416,by decide⟩) 139 (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11416_0_0v (by simp) n11416_0_0t1
private theorem n11416_0_0j2 : SpanFeatureComponent (atomOwner ⟨11416,by decide⟩) 139 (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11416_0_0v (by simp) n11416_0_0t2
private theorem n11416_0_0j3 : SpanFeatureComponent (atomOwner ⟨11416,by decide⟩) 139 (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11416_0_0v (by simp) n11416_0_0t3
private theorem n11416_0_0j5 : SpanFeatureComponent (atomOwner ⟨11416,by decide⟩) 139 (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11416_0_0v (by simp) n11416_0_0t5
private theorem n11416_0_0j6 : SpanFeatureComponent (atomOwner ⟨11416,by decide⟩) 139 (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11416_0_0v (fun _ => activeSpan139) n11416_0_0t6
private theorem n11416_0_0j7 : SpanFeatureComponent (atomOwner ⟨11416,by decide⟩) 139 (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11416_0_0v (by simp) n11416_0_0t7
private theorem n11416_0_0j8 : SpanFeatureComponent (atomOwner ⟨11416,by decide⟩) 139 (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11416_0_0v (by simp) n11416_0_0t8
private theorem n11416_0_0j9 : SpanFeatureComponent (atomOwner ⟨11416,by decide⟩) 139 (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11416_0_0v (by simp) n11416_0_0t9
private theorem n11416_0_0j4 : SpanFeatureComponent (atomOwner ⟨11416,by decide⟩) 139 (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11416_valid endpointValue11417_valid endpointPass11416_4
private theorem n11416_0_0j10 : SpanFeatureComponent (atomOwner ⟨11416,by decide⟩) 139 (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11416_valid endpointValue11417_valid endpointPass11416_10
theorem atomReplay11416 : Numerics.SpanFeatureBounds (atomOwner ⟨11416,by decide⟩) (atomSpan ⟨11416,by decide⟩) (atomLeft ⟨11416,by decide⟩) (atomRight ⟨11416,by decide⟩) := by
  have hs : atomSpan ⟨11416,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11416,by decide⟩ = (⟨789386011,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11416,by decide⟩ = (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11416_0_0j0
  · exact n11416_0_0j1
  · exact n11416_0_0j2
  · exact n11416_0_0j3
  · exact n11416_0_0j4
  · exact n11416_0_0j5
  · exact n11416_0_0j6
  · exact n11416_0_0j7
  · exact n11416_0_0j8
  · exact n11416_0_0j9
  · exact n11416_0_0j10
private theorem n11417_0_0j0 : SpanFeatureComponent (atomOwner ⟨11417,by decide⟩) 139 (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) (⟨493379891,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11417_0_0v (by simp) n11417_0_0t0
private theorem n11417_0_0j1 : SpanFeatureComponent (atomOwner ⟨11417,by decide⟩) 139 (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) (⟨493379891,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11417_0_0v (by simp) n11417_0_0t1
private theorem n11417_0_0j2 : SpanFeatureComponent (atomOwner ⟨11417,by decide⟩) 139 (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) (⟨493379891,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11417_0_0v (by simp) n11417_0_0t2
private theorem n11417_0_0j3 : SpanFeatureComponent (atomOwner ⟨11417,by decide⟩) 139 (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) (⟨493379891,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11417_0_0v (by simp) n11417_0_0t3
private theorem n11417_0_0j5 : SpanFeatureComponent (atomOwner ⟨11417,by decide⟩) 139 (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) (⟨493379891,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11417_0_0v (by simp) n11417_0_0t5
private theorem n11417_0_0j6 : SpanFeatureComponent (atomOwner ⟨11417,by decide⟩) 139 (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) (⟨493379891,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11417_0_0v (fun _ => activeSpan139) n11417_0_0t6
private theorem n11417_0_0j7 : SpanFeatureComponent (atomOwner ⟨11417,by decide⟩) 139 (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) (⟨493379891,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11417_0_0v (by simp) n11417_0_0t7
private theorem n11417_0_0j8 : SpanFeatureComponent (atomOwner ⟨11417,by decide⟩) 139 (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) (⟨493379891,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11417_0_0v (by simp) n11417_0_0t8
private theorem n11417_0_0j9 : SpanFeatureComponent (atomOwner ⟨11417,by decide⟩) 139 (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) (⟨493379891,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11417_0_0v (by simp) n11417_0_0t9
private theorem n11417_0_0j4 : SpanFeatureComponent (atomOwner ⟨11417,by decide⟩) 139 (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) (⟨493379891,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11417_valid endpointValue11418_valid endpointPass11417_4
private theorem n11417_0_0j10 : SpanFeatureComponent (atomOwner ⟨11417,by decide⟩) 139 (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) (⟨493379891,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11417_valid endpointValue11418_valid endpointPass11417_10
theorem atomReplay11417 : Numerics.SpanFeatureBounds (atomOwner ⟨11417,by decide⟩) (atomSpan ⟨11417,by decide⟩) (atomLeft ⟨11417,by decide⟩) (atomRight ⟨11417,by decide⟩) := by
  have hs : atomSpan ⟨11417,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11417,by decide⟩ = (⟨1169476911,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11417,by decide⟩ = (⟨493379891,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11417_0_0j0
  · exact n11417_0_0j1
  · exact n11417_0_0j2
  · exact n11417_0_0j3
  · exact n11417_0_0j4
  · exact n11417_0_0j5
  · exact n11417_0_0j6
  · exact n11417_0_0j7
  · exact n11417_0_0j8
  · exact n11417_0_0j9
  · exact n11417_0_0j10
private theorem n11418_0_0j0 : SpanFeatureComponent (atomOwner ⟨11418,by decide⟩) 139 (⟨493379891,707788800,by decide,by decide⟩ : ℚ) (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11418_0_0v (by simp) n11418_0_0t0
private theorem n11418_0_0j1 : SpanFeatureComponent (atomOwner ⟨11418,by decide⟩) 139 (⟨493379891,707788800,by decide,by decide⟩ : ℚ) (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11418_0_0v (by simp) n11418_0_0t1
private theorem n11418_0_0j2 : SpanFeatureComponent (atomOwner ⟨11418,by decide⟩) 139 (⟨493379891,707788800,by decide,by decide⟩ : ℚ) (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11418_0_0v (by simp) n11418_0_0t2
private theorem n11418_0_0j3 : SpanFeatureComponent (atomOwner ⟨11418,by decide⟩) 139 (⟨493379891,707788800,by decide,by decide⟩ : ℚ) (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11418_0_0v (by simp) n11418_0_0t3
private theorem n11418_0_0j5 : SpanFeatureComponent (atomOwner ⟨11418,by decide⟩) 139 (⟨493379891,707788800,by decide,by decide⟩ : ℚ) (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11418_0_0v (by simp) n11418_0_0t5
private theorem n11418_0_0j6 : SpanFeatureComponent (atomOwner ⟨11418,by decide⟩) 139 (⟨493379891,707788800,by decide,by decide⟩ : ℚ) (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11418_0_0v (fun _ => activeSpan139) n11418_0_0t6
private theorem n11418_0_0j7 : SpanFeatureComponent (atomOwner ⟨11418,by decide⟩) 139 (⟨493379891,707788800,by decide,by decide⟩ : ℚ) (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11418_0_0v (by simp) n11418_0_0t7
private theorem n11418_0_0j8 : SpanFeatureComponent (atomOwner ⟨11418,by decide⟩) 139 (⟨493379891,707788800,by decide,by decide⟩ : ℚ) (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11418_0_0v (by simp) n11418_0_0t8
private theorem n11418_0_0j9 : SpanFeatureComponent (atomOwner ⟨11418,by decide⟩) 139 (⟨493379891,707788800,by decide,by decide⟩ : ℚ) (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11418_0_0v (by simp) n11418_0_0t9
private theorem n11418_0_0j4 : SpanFeatureComponent (atomOwner ⟨11418,by decide⟩) 139 (⟨493379891,707788800,by decide,by decide⟩ : ℚ) (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11418_valid endpointValue11419_valid endpointPass11418_4
private theorem n11418_0_0j10 : SpanFeatureComponent (atomOwner ⟨11418,by decide⟩) 139 (⟨493379891,707788800,by decide,by decide⟩ : ℚ) (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11418_valid endpointValue11419_valid endpointPass11418_10
theorem atomReplay11418 : Numerics.SpanFeatureBounds (atomOwner ⟨11418,by decide⟩) (atomSpan ⟨11418,by decide⟩) (atomLeft ⟨11418,by decide⟩) (atomRight ⟨11418,by decide⟩) := by
  have hs : atomSpan ⟨11418,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11418,by decide⟩ = (⟨493379891,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11418,by decide⟩ = (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11418_0_0j0
  · exact n11418_0_0j1
  · exact n11418_0_0j2
  · exact n11418_0_0j3
  · exact n11418_0_0j4
  · exact n11418_0_0j5
  · exact n11418_0_0j6
  · exact n11418_0_0j7
  · exact n11418_0_0j8
  · exact n11418_0_0j9
  · exact n11418_0_0j10
private theorem n11419_0_0j0 : SpanFeatureComponent (atomOwner ⟨11419,by decide⟩) 139 (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) (⟨146190679,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11419_0_0v (by simp) n11419_0_0t0
private theorem n11419_0_0j1 : SpanFeatureComponent (atomOwner ⟨11419,by decide⟩) 139 (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) (⟨146190679,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11419_0_0v (by simp) n11419_0_0t1
private theorem n11419_0_0j2 : SpanFeatureComponent (atomOwner ⟨11419,by decide⟩) 139 (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) (⟨146190679,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11419_0_0v (by simp) n11419_0_0t2
private theorem n11419_0_0j3 : SpanFeatureComponent (atomOwner ⟨11419,by decide⟩) 139 (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) (⟨146190679,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11419_0_0v (by simp) n11419_0_0t3
private theorem n11419_0_0j5 : SpanFeatureComponent (atomOwner ⟨11419,by decide⟩) 139 (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) (⟨146190679,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11419_0_0v (by simp) n11419_0_0t5
private theorem n11419_0_0j6 : SpanFeatureComponent (atomOwner ⟨11419,by decide⟩) 139 (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) (⟨146190679,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11419_0_0v (fun _ => activeSpan139) n11419_0_0t6
private theorem n11419_0_0j7 : SpanFeatureComponent (atomOwner ⟨11419,by decide⟩) 139 (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) (⟨146190679,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11419_0_0v (by simp) n11419_0_0t7
private theorem n11419_0_0j8 : SpanFeatureComponent (atomOwner ⟨11419,by decide⟩) 139 (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) (⟨146190679,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11419_0_0v (by simp) n11419_0_0t8
private theorem n11419_0_0j9 : SpanFeatureComponent (atomOwner ⟨11419,by decide⟩) 139 (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) (⟨146190679,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11419_0_0v (by simp) n11419_0_0t9
private theorem n11419_0_0j4 : SpanFeatureComponent (atomOwner ⟨11419,by decide⟩) 139 (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) (⟨146190679,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11419_valid endpointValue11420_valid endpointPass11419_4
private theorem n11419_0_0j10 : SpanFeatureComponent (atomOwner ⟨11419,by decide⟩) 139 (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) (⟨146190679,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11419_valid endpointValue11420_valid endpointPass11419_10
theorem atomReplay11419 : Numerics.SpanFeatureBounds (atomOwner ⟨11419,by decide⟩) (atomSpan ⟨11419,by decide⟩) (atomLeft ⟨11419,by decide⟩) (atomRight ⟨11419,by decide⟩) := by
  have hs : atomSpan ⟨11419,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11419,by decide⟩ = (⟨6315349943,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11419,by decide⟩ = (⟨146190679,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11419_0_0j0
  · exact n11419_0_0j1
  · exact n11419_0_0j2
  · exact n11419_0_0j3
  · exact n11419_0_0j4
  · exact n11419_0_0j5
  · exact n11419_0_0j6
  · exact n11419_0_0j7
  · exact n11419_0_0j8
  · exact n11419_0_0j9
  · exact n11419_0_0j10
private theorem n11420_0_0j0 : SpanFeatureComponent (atomOwner ⟨11420,by decide⟩) 139 (⟨146190679,209715200,by decide,by decide⟩ : ℚ) (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11420_0_0v (by simp) n11420_0_0t0
private theorem n11420_0_0j1 : SpanFeatureComponent (atomOwner ⟨11420,by decide⟩) 139 (⟨146190679,209715200,by decide,by decide⟩ : ℚ) (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11420_0_0v (by simp) n11420_0_0t1
private theorem n11420_0_0j2 : SpanFeatureComponent (atomOwner ⟨11420,by decide⟩) 139 (⟨146190679,209715200,by decide,by decide⟩ : ℚ) (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11420_0_0v (by simp) n11420_0_0t2
private theorem n11420_0_0j3 : SpanFeatureComponent (atomOwner ⟨11420,by decide⟩) 139 (⟨146190679,209715200,by decide,by decide⟩ : ℚ) (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11420_0_0v (by simp) n11420_0_0t3
private theorem n11420_0_0j5 : SpanFeatureComponent (atomOwner ⟨11420,by decide⟩) 139 (⟨146190679,209715200,by decide,by decide⟩ : ℚ) (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11420_0_0v (by simp) n11420_0_0t5
private theorem n11420_0_0j6 : SpanFeatureComponent (atomOwner ⟨11420,by decide⟩) 139 (⟨146190679,209715200,by decide,by decide⟩ : ℚ) (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11420_0_0v (fun _ => activeSpan139) n11420_0_0t6
private theorem n11420_0_0j7 : SpanFeatureComponent (atomOwner ⟨11420,by decide⟩) 139 (⟨146190679,209715200,by decide,by decide⟩ : ℚ) (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11420_0_0v (by simp) n11420_0_0t7
private theorem n11420_0_0j8 : SpanFeatureComponent (atomOwner ⟨11420,by decide⟩) 139 (⟨146190679,209715200,by decide,by decide⟩ : ℚ) (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11420_0_0v (by simp) n11420_0_0t8
private theorem n11420_0_0j9 : SpanFeatureComponent (atomOwner ⟨11420,by decide⟩) 139 (⟨146190679,209715200,by decide,by decide⟩ : ℚ) (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11420_0_0v (by simp) n11420_0_0t9
private theorem n11420_0_0j4 : SpanFeatureComponent (atomOwner ⟨11420,by decide⟩) 139 (⟨146190679,209715200,by decide,by decide⟩ : ℚ) (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11420_valid endpointValue11421_valid endpointPass11420_4
private theorem n11420_0_0j10 : SpanFeatureComponent (atomOwner ⟨11420,by decide⟩) 139 (⟨146190679,209715200,by decide,by decide⟩ : ℚ) (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11420_valid endpointValue11421_valid endpointPass11420_10
theorem atomReplay11420 : Numerics.SpanFeatureBounds (atomOwner ⟨11420,by decide⟩) (atomSpan ⟨11420,by decide⟩) (atomLeft ⟨11420,by decide⟩) (atomRight ⟨11420,by decide⟩) := by
  have hs : atomSpan ⟨11420,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11420,by decide⟩ = (⟨146190679,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11420,by decide⟩ = (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11420_0_0j0
  · exact n11420_0_0j1
  · exact n11420_0_0j2
  · exact n11420_0_0j3
  · exact n11420_0_0j4
  · exact n11420_0_0j5
  · exact n11420_0_0j6
  · exact n11420_0_0j7
  · exact n11420_0_0j8
  · exact n11420_0_0j9
  · exact n11420_0_0j10
private theorem n11421_0_0j0 : SpanFeatureComponent (atomOwner ⟨11421,by decide⟩) 139 (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) (⟨61675901,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11421_0_0v (by simp) n11421_0_0t0
private theorem n11421_0_0j1 : SpanFeatureComponent (atomOwner ⟨11421,by decide⟩) 139 (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) (⟨61675901,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11421_0_0v (by simp) n11421_0_0t1
private theorem n11421_0_0j2 : SpanFeatureComponent (atomOwner ⟨11421,by decide⟩) 139 (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) (⟨61675901,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11421_0_0v (by simp) n11421_0_0t2
private theorem n11421_0_0j3 : SpanFeatureComponent (atomOwner ⟨11421,by decide⟩) 139 (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) (⟨61675901,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11421_0_0v (by simp) n11421_0_0t3
private theorem n11421_0_0j5 : SpanFeatureComponent (atomOwner ⟨11421,by decide⟩) 139 (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) (⟨61675901,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11421_0_0v (by simp) n11421_0_0t5
private theorem n11421_0_0j6 : SpanFeatureComponent (atomOwner ⟨11421,by decide⟩) 139 (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) (⟨61675901,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11421_0_0v (fun _ => activeSpan139) n11421_0_0t6
private theorem n11421_0_0j7 : SpanFeatureComponent (atomOwner ⟨11421,by decide⟩) 139 (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) (⟨61675901,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11421_0_0v (by simp) n11421_0_0t7
private theorem n11421_0_0j8 : SpanFeatureComponent (atomOwner ⟨11421,by decide⟩) 139 (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) (⟨61675901,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11421_0_0v (by simp) n11421_0_0t8
private theorem n11421_0_0j9 : SpanFeatureComponent (atomOwner ⟨11421,by decide⟩) 139 (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) (⟨61675901,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11421_0_0v (by simp) n11421_0_0t9
private theorem n11421_0_0j4 : SpanFeatureComponent (atomOwner ⟨11421,by decide⟩) 139 (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) (⟨61675901,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11421_valid endpointValue11422_valid endpointPass11421_4
private theorem n11421_0_0j10 : SpanFeatureComponent (atomOwner ⟨11421,by decide⟩) 139 (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) (⟨61675901,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11421_valid endpointValue11422_valid endpointPass11421_10
theorem atomReplay11421 : Numerics.SpanFeatureBounds (atomOwner ⟨11421,by decide⟩) (atomSpan ⟨11421,by decide⟩) (atomLeft ⟨11421,by decide⟩) (atomRight ⟨11421,by decide⟩) := by
  have hs : atomSpan ⟨11421,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11421,by decide⟩ = (⟨6315524773,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11421,by decide⟩ = (⟨61675901,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11421_0_0j0
  · exact n11421_0_0j1
  · exact n11421_0_0j2
  · exact n11421_0_0j3
  · exact n11421_0_0j4
  · exact n11421_0_0j5
  · exact n11421_0_0j6
  · exact n11421_0_0j7
  · exact n11421_0_0j8
  · exact n11421_0_0j9
  · exact n11421_0_0j10
private theorem n11422_0_0j0 : SpanFeatureComponent (atomOwner ⟨11422,by decide⟩) 139 (⟨61675901,88473600,by decide,by decide⟩ : ℚ) (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11422_0_0v (by simp) n11422_0_0t0
private theorem n11422_0_0j1 : SpanFeatureComponent (atomOwner ⟨11422,by decide⟩) 139 (⟨61675901,88473600,by decide,by decide⟩ : ℚ) (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11422_0_0v (by simp) n11422_0_0t1
private theorem n11422_0_0j2 : SpanFeatureComponent (atomOwner ⟨11422,by decide⟩) 139 (⟨61675901,88473600,by decide,by decide⟩ : ℚ) (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11422_0_0v (by simp) n11422_0_0t2
private theorem n11422_0_0j3 : SpanFeatureComponent (atomOwner ⟨11422,by decide⟩) 139 (⟨61675901,88473600,by decide,by decide⟩ : ℚ) (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11422_0_0v (by simp) n11422_0_0t3
private theorem n11422_0_0j5 : SpanFeatureComponent (atomOwner ⟨11422,by decide⟩) 139 (⟨61675901,88473600,by decide,by decide⟩ : ℚ) (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11422_0_0v (by simp) n11422_0_0t5
private theorem n11422_0_0j6 : SpanFeatureComponent (atomOwner ⟨11422,by decide⟩) 139 (⟨61675901,88473600,by decide,by decide⟩ : ℚ) (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11422_0_0v (fun _ => activeSpan139) n11422_0_0t6
private theorem n11422_0_0j7 : SpanFeatureComponent (atomOwner ⟨11422,by decide⟩) 139 (⟨61675901,88473600,by decide,by decide⟩ : ℚ) (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11422_0_0v (by simp) n11422_0_0t7
private theorem n11422_0_0j8 : SpanFeatureComponent (atomOwner ⟨11422,by decide⟩) 139 (⟨61675901,88473600,by decide,by decide⟩ : ℚ) (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11422_0_0v (by simp) n11422_0_0t8
private theorem n11422_0_0j9 : SpanFeatureComponent (atomOwner ⟨11422,by decide⟩) 139 (⟨61675901,88473600,by decide,by decide⟩ : ℚ) (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11422_0_0v (by simp) n11422_0_0t9
private theorem n11422_0_0j4 : SpanFeatureComponent (atomOwner ⟨11422,by decide⟩) 139 (⟨61675901,88473600,by decide,by decide⟩ : ℚ) (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11422_valid endpointValue11423_valid endpointPass11422_4
private theorem n11422_0_0j10 : SpanFeatureComponent (atomOwner ⟨11422,by decide⟩) 139 (⟨61675901,88473600,by decide,by decide⟩ : ℚ) (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11422_valid endpointValue11423_valid endpointPass11422_10
theorem atomReplay11422 : Numerics.SpanFeatureBounds (atomOwner ⟨11422,by decide⟩) (atomSpan ⟨11422,by decide⟩) (atomLeft ⟨11422,by decide⟩) (atomRight ⟨11422,by decide⟩) := by
  have hs : atomSpan ⟨11422,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11422,by decide⟩ = (⟨61675901,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11422,by decide⟩ = (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11422_0_0j0
  · exact n11422_0_0j1
  · exact n11422_0_0j2
  · exact n11422_0_0j3
  · exact n11422_0_0j4
  · exact n11422_0_0j5
  · exact n11422_0_0j6
  · exact n11422_0_0j7
  · exact n11422_0_0j8
  · exact n11422_0_0j9
  · exact n11422_0_0j10
private theorem n11423_0_0j0 : SpanFeatureComponent (atomOwner ⟨11423,by decide⟩) 139 (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11423_0_0v (by simp) n11423_0_0t0
private theorem n11423_0_0j1 : SpanFeatureComponent (atomOwner ⟨11423,by decide⟩) 139 (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11423_0_0v (by simp) n11423_0_0t1
private theorem n11423_0_0j2 : SpanFeatureComponent (atomOwner ⟨11423,by decide⟩) 139 (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11423_0_0v (by simp) n11423_0_0t2
private theorem n11423_0_0j3 : SpanFeatureComponent (atomOwner ⟨11423,by decide⟩) 139 (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11423_0_0v (by simp) n11423_0_0t3
private theorem n11423_0_0j5 : SpanFeatureComponent (atomOwner ⟨11423,by decide⟩) 139 (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11423_0_0v (by simp) n11423_0_0t5
private theorem n11423_0_0j6 : SpanFeatureComponent (atomOwner ⟨11423,by decide⟩) 139 (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11423_0_0v (fun _ => activeSpan139) n11423_0_0t6
private theorem n11423_0_0j7 : SpanFeatureComponent (atomOwner ⟨11423,by decide⟩) 139 (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11423_0_0v (by simp) n11423_0_0t7
private theorem n11423_0_0j8 : SpanFeatureComponent (atomOwner ⟨11423,by decide⟩) 139 (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11423_0_0v (by simp) n11423_0_0t8
private theorem n11423_0_0j9 : SpanFeatureComponent (atomOwner ⟨11423,by decide⟩) 139 (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11423_0_0v (by simp) n11423_0_0t9
private theorem n11423_0_0j4 : SpanFeatureComponent (atomOwner ⟨11423,by decide⟩) 139 (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11423_valid endpointValue11424_valid endpointPass11423_4
private theorem n11423_0_0j10 : SpanFeatureComponent (atomOwner ⟨11423,by decide⟩) 139 (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11423_valid endpointValue11424_valid endpointPass11423_10
theorem atomReplay11423 : Numerics.SpanFeatureBounds (atomOwner ⟨11423,by decide⟩) (atomSpan ⟨11423,by decide⟩) (atomLeft ⟨11423,by decide⟩) (atomRight ⟨11423,by decide⟩) := by
  have hs : atomSpan ⟨11423,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11423,by decide⟩ = (⟨1169574037,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11423,by decide⟩ = (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11423_0_0j0
  · exact n11423_0_0j1
  · exact n11423_0_0j2
  · exact n11423_0_0j3
  · exact n11423_0_0j4
  · exact n11423_0_0j5
  · exact n11423_0_0j6
  · exact n11423_0_0j7
  · exact n11423_0_0j8
  · exact n11423_0_0j9
  · exact n11423_0_0j10

theorem replayPart356 : CoversIndices AtomReplayed 11392 11424 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11392 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11392
  · intro h
    exact atomReplay11393
  · intro h
    exact atomReplay11394
  · intro h
    exact atomReplay11395
  · intro h
    exact atomReplay11396
  · intro h
    exact atomReplay11397
  · intro h
    exact atomReplay11398
  · intro h
    exact atomReplay11399
  · intro h
    exact atomReplay11400
  · intro h
    exact atomReplay11401
  · intro h
    exact atomReplay11402
  · intro h
    exact atomReplay11403
  · intro h
    exact atomReplay11404
  · intro h
    exact atomReplay11405
  · intro h
    exact atomReplay11406
  · intro h
    exact atomReplay11407
  · intro h
    exact atomReplay11408
  · intro h
    exact atomReplay11409
  · intro h
    exact atomReplay11410
  · intro h
    exact atomReplay11411
  · intro h
    exact atomReplay11412
  · intro h
    exact atomReplay11413
  · intro h
    exact atomReplay11414
  · intro h
    exact atomReplay11415
  · intro h
    exact atomReplay11416
  · intro h
    exact atomReplay11417
  · intro h
    exact atomReplay11418
  · intro h
    exact atomReplay11419
  · intro h
    exact atomReplay11420
  · intro h
    exact atomReplay11421
  · intro h
    exact atomReplay11422
  · intro h
    exact atomReplay11423
end Frankl.CertificateFeature
