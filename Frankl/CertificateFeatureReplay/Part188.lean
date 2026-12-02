import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part188
import Frankl.CertificateFeatureReplay.Part186
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6016_0_0j0 : SpanFeatureComponent (atomOwner ⟨6016,by decide⟩) 129 (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) (⟨147059419,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6016_0_0v (by simp) n6016_0_0t0
private theorem n6016_0_0j1 : SpanFeatureComponent (atomOwner ⟨6016,by decide⟩) 129 (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) (⟨147059419,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6016_0_0v (by simp) n6016_0_0t1
private theorem n6016_0_0j2 : SpanFeatureComponent (atomOwner ⟨6016,by decide⟩) 129 (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) (⟨147059419,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6016_0_0v (by simp) n6016_0_0t2
private theorem n6016_0_0j3 : SpanFeatureComponent (atomOwner ⟨6016,by decide⟩) 129 (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) (⟨147059419,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6016_0_0v (by simp) n6016_0_0t3
private theorem n6016_0_0j5 : SpanFeatureComponent (atomOwner ⟨6016,by decide⟩) 129 (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) (⟨147059419,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6016_0_0v (by simp) n6016_0_0t5
private theorem n6016_0_0j6 : SpanFeatureComponent (atomOwner ⟨6016,by decide⟩) 129 (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) (⟨147059419,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6016_0_0v (fun _ => activeSpan129) n6016_0_0t6
private theorem n6016_0_0j7 : SpanFeatureComponent (atomOwner ⟨6016,by decide⟩) 129 (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) (⟨147059419,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6016_0_0v (by simp) n6016_0_0t7
private theorem n6016_0_0j8 : SpanFeatureComponent (atomOwner ⟨6016,by decide⟩) 129 (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) (⟨147059419,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6016_0_0v (by simp) n6016_0_0t8
private theorem n6016_0_0j9 : SpanFeatureComponent (atomOwner ⟨6016,by decide⟩) 129 (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) (⟨147059419,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6016_0_0v (by simp) n6016_0_0t9
private theorem n6016_0_0j4 : SpanFeatureComponent (atomOwner ⟨6016,by decide⟩) 129 (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) (⟨147059419,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6016_valid endpointValue6017_valid endpointPass6016_4
private theorem n6016_0_0j10 : SpanFeatureComponent (atomOwner ⟨6016,by decide⟩) 129 (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) (⟨147059419,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6016_valid endpointValue6017_valid endpointPass6016_10
theorem atomReplay6016 : Numerics.SpanFeatureBounds (atomOwner ⟨6016,by decide⟩) (atomSpan ⟨6016,by decide⟩) (atomLeft ⟨6016,by decide⟩) (atomRight ⟨6016,by decide⟩) := by
  have hs : atomSpan ⟨6016,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6016,by decide⟩ = (⟨1089317157,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6016,by decide⟩ = (⟨147059419,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6016_0_0j0
  · exact n6016_0_0j1
  · exact n6016_0_0j2
  · exact n6016_0_0j3
  · exact n6016_0_0j4
  · exact n6016_0_0j5
  · exact n6016_0_0j6
  · exact n6016_0_0j7
  · exact n6016_0_0j8
  · exact n6016_0_0j9
  · exact n6016_0_0j10
private theorem n6017_0_0j0 : SpanFeatureComponent (atomOwner ⟨6017,by decide⟩) 129 (⟨147059419,226492416,by decide,by decide⟩ : ℚ) (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6017_0_0v (by simp) n6017_0_0t0
private theorem n6017_0_0j1 : SpanFeatureComponent (atomOwner ⟨6017,by decide⟩) 129 (⟨147059419,226492416,by decide,by decide⟩ : ℚ) (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6017_0_0v (by simp) n6017_0_0t1
private theorem n6017_0_0j2 : SpanFeatureComponent (atomOwner ⟨6017,by decide⟩) 129 (⟨147059419,226492416,by decide,by decide⟩ : ℚ) (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6017_0_0v (by simp) n6017_0_0t2
private theorem n6017_0_0j3 : SpanFeatureComponent (atomOwner ⟨6017,by decide⟩) 129 (⟨147059419,226492416,by decide,by decide⟩ : ℚ) (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6017_0_0v (by simp) n6017_0_0t3
private theorem n6017_0_0j5 : SpanFeatureComponent (atomOwner ⟨6017,by decide⟩) 129 (⟨147059419,226492416,by decide,by decide⟩ : ℚ) (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6017_0_0v (by simp) n6017_0_0t5
private theorem n6017_0_0j6 : SpanFeatureComponent (atomOwner ⟨6017,by decide⟩) 129 (⟨147059419,226492416,by decide,by decide⟩ : ℚ) (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6017_0_0v (fun _ => activeSpan129) n6017_0_0t6
private theorem n6017_0_0j7 : SpanFeatureComponent (atomOwner ⟨6017,by decide⟩) 129 (⟨147059419,226492416,by decide,by decide⟩ : ℚ) (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6017_0_0v (by simp) n6017_0_0t7
private theorem n6017_0_0j8 : SpanFeatureComponent (atomOwner ⟨6017,by decide⟩) 129 (⟨147059419,226492416,by decide,by decide⟩ : ℚ) (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6017_0_0v (by simp) n6017_0_0t8
private theorem n6017_0_0j9 : SpanFeatureComponent (atomOwner ⟨6017,by decide⟩) 129 (⟨147059419,226492416,by decide,by decide⟩ : ℚ) (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6017_0_0v (by simp) n6017_0_0t9
private theorem n6017_0_0j4 : SpanFeatureComponent (atomOwner ⟨6017,by decide⟩) 129 (⟨147059419,226492416,by decide,by decide⟩ : ℚ) (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6017_valid endpointValue6018_valid endpointPass6017_4
private theorem n6017_0_0j10 : SpanFeatureComponent (atomOwner ⟨6017,by decide⟩) 129 (⟨147059419,226492416,by decide,by decide⟩ : ℚ) (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6017_valid endpointValue6018_valid endpointPass6017_10
theorem atomReplay6017 : Numerics.SpanFeatureBounds (atomOwner ⟨6017,by decide⟩) (atomSpan ⟨6017,by decide⟩) (atomLeft ⟨6017,by decide⟩) (atomRight ⟨6017,by decide⟩) := by
  have hs : atomSpan ⟨6017,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6017,by decide⟩ = (⟨147059419,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6017,by decide⟩ = (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6017_0_0j0
  · exact n6017_0_0j1
  · exact n6017_0_0j2
  · exact n6017_0_0j3
  · exact n6017_0_0j4
  · exact n6017_0_0j5
  · exact n6017_0_0j6
  · exact n6017_0_0j7
  · exact n6017_0_0j8
  · exact n6017_0_0j9
  · exact n6017_0_0j10
private theorem n6018_0_0j0 : SpanFeatureComponent (atomOwner ⟨6018,by decide⟩) 129 (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) (⟨3404227,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6018_0_0v (by simp) n6018_0_0t0
private theorem n6018_0_0j1 : SpanFeatureComponent (atomOwner ⟨6018,by decide⟩) 129 (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) (⟨3404227,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6018_0_0v (by simp) n6018_0_0t1
private theorem n6018_0_0j2 : SpanFeatureComponent (atomOwner ⟨6018,by decide⟩) 129 (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) (⟨3404227,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6018_0_0v (by simp) n6018_0_0t2
private theorem n6018_0_0j3 : SpanFeatureComponent (atomOwner ⟨6018,by decide⟩) 129 (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) (⟨3404227,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6018_0_0v (by simp) n6018_0_0t3
private theorem n6018_0_0j5 : SpanFeatureComponent (atomOwner ⟨6018,by decide⟩) 129 (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) (⟨3404227,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6018_0_0v (by simp) n6018_0_0t5
private theorem n6018_0_0j6 : SpanFeatureComponent (atomOwner ⟨6018,by decide⟩) 129 (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) (⟨3404227,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6018_0_0v (fun _ => activeSpan129) n6018_0_0t6
private theorem n6018_0_0j7 : SpanFeatureComponent (atomOwner ⟨6018,by decide⟩) 129 (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) (⟨3404227,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6018_0_0v (by simp) n6018_0_0t7
private theorem n6018_0_0j8 : SpanFeatureComponent (atomOwner ⟨6018,by decide⟩) 129 (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) (⟨3404227,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6018_0_0v (by simp) n6018_0_0t8
private theorem n6018_0_0j9 : SpanFeatureComponent (atomOwner ⟨6018,by decide⟩) 129 (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) (⟨3404227,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6018_0_0v (by simp) n6018_0_0t9
private theorem n6018_0_0j4 : SpanFeatureComponent (atomOwner ⟨6018,by decide⟩) 129 (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) (⟨3404227,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6018_valid endpointValue6019_valid endpointPass6018_4
private theorem n6018_0_0j10 : SpanFeatureComponent (atomOwner ⟨6018,by decide⟩) 129 (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) (⟨3404227,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6018_valid endpointValue6019_valid endpointPass6018_10
theorem atomReplay6018 : Numerics.SpanFeatureBounds (atomOwner ⟨6018,by decide⟩) (atomSpan ⟨6018,by decide⟩) (atomLeft ⟨6018,by decide⟩) (atomRight ⟨6018,by decide⟩) := by
  have hs : atomSpan ⟨6018,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6018,by decide⟩ = (⟨29412203149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6018,by decide⟩ = (⟨3404227,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6018_0_0j0
  · exact n6018_0_0j1
  · exact n6018_0_0j2
  · exact n6018_0_0j3
  · exact n6018_0_0j4
  · exact n6018_0_0j5
  · exact n6018_0_0j6
  · exact n6018_0_0j7
  · exact n6018_0_0j8
  · exact n6018_0_0j9
  · exact n6018_0_0j10
private theorem n6019_0_0j0 : SpanFeatureComponent (atomOwner ⟨6019,by decide⟩) 129 (⟨3404227,5242880,by decide,by decide⟩ : ℚ) (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6019_0_0v (by simp) n6019_0_0t0
private theorem n6019_0_0j1 : SpanFeatureComponent (atomOwner ⟨6019,by decide⟩) 129 (⟨3404227,5242880,by decide,by decide⟩ : ℚ) (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6019_0_0v (by simp) n6019_0_0t1
private theorem n6019_0_0j2 : SpanFeatureComponent (atomOwner ⟨6019,by decide⟩) 129 (⟨3404227,5242880,by decide,by decide⟩ : ℚ) (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6019_0_0v (by simp) n6019_0_0t2
private theorem n6019_0_0j3 : SpanFeatureComponent (atomOwner ⟨6019,by decide⟩) 129 (⟨3404227,5242880,by decide,by decide⟩ : ℚ) (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6019_0_0v (by simp) n6019_0_0t3
private theorem n6019_0_0j5 : SpanFeatureComponent (atomOwner ⟨6019,by decide⟩) 129 (⟨3404227,5242880,by decide,by decide⟩ : ℚ) (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6019_0_0v (by simp) n6019_0_0t5
private theorem n6019_0_0j6 : SpanFeatureComponent (atomOwner ⟨6019,by decide⟩) 129 (⟨3404227,5242880,by decide,by decide⟩ : ℚ) (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6019_0_0v (fun _ => activeSpan129) n6019_0_0t6
private theorem n6019_0_0j7 : SpanFeatureComponent (atomOwner ⟨6019,by decide⟩) 129 (⟨3404227,5242880,by decide,by decide⟩ : ℚ) (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6019_0_0v (by simp) n6019_0_0t7
private theorem n6019_0_0j8 : SpanFeatureComponent (atomOwner ⟨6019,by decide⟩) 129 (⟨3404227,5242880,by decide,by decide⟩ : ℚ) (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6019_0_0v (by simp) n6019_0_0t8
private theorem n6019_0_0j9 : SpanFeatureComponent (atomOwner ⟨6019,by decide⟩) 129 (⟨3404227,5242880,by decide,by decide⟩ : ℚ) (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6019_0_0v (by simp) n6019_0_0t9
private theorem n6019_0_0j4 : SpanFeatureComponent (atomOwner ⟨6019,by decide⟩) 129 (⟨3404227,5242880,by decide,by decide⟩ : ℚ) (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6019_valid endpointValue6020_valid endpointPass6019_4
private theorem n6019_0_0j10 : SpanFeatureComponent (atomOwner ⟨6019,by decide⟩) 129 (⟨3404227,5242880,by decide,by decide⟩ : ℚ) (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6019_valid endpointValue6020_valid endpointPass6019_10
theorem atomReplay6019 : Numerics.SpanFeatureBounds (atomOwner ⟨6019,by decide⟩) (atomSpan ⟨6019,by decide⟩) (atomLeft ⟨6019,by decide⟩) (atomRight ⟨6019,by decide⟩) := by
  have hs : atomSpan ⟨6019,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6019,by decide⟩ = (⟨3404227,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6019,by decide⟩ = (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6019_0_0j0
  · exact n6019_0_0j1
  · exact n6019_0_0j2
  · exact n6019_0_0j3
  · exact n6019_0_0j4
  · exact n6019_0_0j5
  · exact n6019_0_0j6
  · exact n6019_0_0j7
  · exact n6019_0_0j8
  · exact n6019_0_0j9
  · exact n6019_0_0j10
private theorem n6020_0_0j0 : SpanFeatureComponent (atomOwner ⟨6020,by decide⟩) 129 (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6020_0_0v (by simp) n6020_0_0t0
private theorem n6020_0_0j1 : SpanFeatureComponent (atomOwner ⟨6020,by decide⟩) 129 (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6020_0_0v (by simp) n6020_0_0t1
private theorem n6020_0_0j2 : SpanFeatureComponent (atomOwner ⟨6020,by decide⟩) 129 (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6020_0_0v (by simp) n6020_0_0t2
private theorem n6020_0_0j3 : SpanFeatureComponent (atomOwner ⟨6020,by decide⟩) 129 (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6020_0_0v (by simp) n6020_0_0t3
private theorem n6020_0_0j5 : SpanFeatureComponent (atomOwner ⟨6020,by decide⟩) 129 (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6020_0_0v (by simp) n6020_0_0t5
private theorem n6020_0_0j6 : SpanFeatureComponent (atomOwner ⟨6020,by decide⟩) 129 (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6020_0_0v (fun _ => activeSpan129) n6020_0_0t6
private theorem n6020_0_0j7 : SpanFeatureComponent (atomOwner ⟨6020,by decide⟩) 129 (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6020_0_0v (by simp) n6020_0_0t7
private theorem n6020_0_0j8 : SpanFeatureComponent (atomOwner ⟨6020,by decide⟩) 129 (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6020_0_0v (by simp) n6020_0_0t8
private theorem n6020_0_0j9 : SpanFeatureComponent (atomOwner ⟨6020,by decide⟩) 129 (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6020_0_0v (by simp) n6020_0_0t9
private theorem n6020_0_0j4 : SpanFeatureComponent (atomOwner ⟨6020,by decide⟩) 129 (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6020_valid endpointValue6021_valid endpointPass6020_4
private theorem n6020_0_0j10 : SpanFeatureComponent (atomOwner ⟨6020,by decide⟩) 129 (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6020_valid endpointValue6021_valid endpointPass6020_10
theorem atomReplay6020 : Numerics.SpanFeatureBounds (atomOwner ⟨6020,by decide⟩) (atomSpan ⟨6020,by decide⟩) (atomLeft ⟨6020,by decide⟩) (atomRight ⟨6020,by decide⟩) := by
  have hs : atomSpan ⟨6020,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6020,by decide⟩ = (⟨29412838187,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6020,by decide⟩ = (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6020_0_0j0
  · exact n6020_0_0j1
  · exact n6020_0_0j2
  · exact n6020_0_0j3
  · exact n6020_0_0j4
  · exact n6020_0_0j5
  · exact n6020_0_0j6
  · exact n6020_0_0j7
  · exact n6020_0_0j8
  · exact n6020_0_0j9
  · exact n6020_0_0j10
private theorem n6021_0_0j0 : SpanFeatureComponent (atomOwner ⟨6021,by decide⟩) 129 (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) (⟨217877543,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6021_0_0v (by simp) n6021_0_0t0
private theorem n6021_0_0j1 : SpanFeatureComponent (atomOwner ⟨6021,by decide⟩) 129 (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) (⟨217877543,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6021_0_0v (by simp) n6021_0_0t1
private theorem n6021_0_0j2 : SpanFeatureComponent (atomOwner ⟨6021,by decide⟩) 129 (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) (⟨217877543,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6021_0_0v (by simp) n6021_0_0t2
private theorem n6021_0_0j3 : SpanFeatureComponent (atomOwner ⟨6021,by decide⟩) 129 (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) (⟨217877543,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6021_0_0v (by simp) n6021_0_0t3
private theorem n6021_0_0j5 : SpanFeatureComponent (atomOwner ⟨6021,by decide⟩) 129 (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) (⟨217877543,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6021_0_0v (by simp) n6021_0_0t5
private theorem n6021_0_0j6 : SpanFeatureComponent (atomOwner ⟨6021,by decide⟩) 129 (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) (⟨217877543,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6021_0_0v (fun _ => activeSpan129) n6021_0_0t6
private theorem n6021_0_0j7 : SpanFeatureComponent (atomOwner ⟨6021,by decide⟩) 129 (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) (⟨217877543,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6021_0_0v (by simp) n6021_0_0t7
private theorem n6021_0_0j8 : SpanFeatureComponent (atomOwner ⟨6021,by decide⟩) 129 (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) (⟨217877543,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6021_0_0v (by simp) n6021_0_0t8
private theorem n6021_0_0j9 : SpanFeatureComponent (atomOwner ⟨6021,by decide⟩) 129 (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) (⟨217877543,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6021_0_0v (by simp) n6021_0_0t9
private theorem n6021_0_0j4 : SpanFeatureComponent (atomOwner ⟨6021,by decide⟩) 129 (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) (⟨217877543,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6021_valid endpointValue6022_valid endpointPass6021_4
private theorem n6021_0_0j10 : SpanFeatureComponent (atomOwner ⟨6021,by decide⟩) 129 (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) (⟨217877543,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6021_valid endpointValue6022_valid endpointPass6021_10
theorem atomReplay6021 : Numerics.SpanFeatureBounds (atomOwner ⟨6021,by decide⟩) (atomSpan ⟨6021,by decide⟩) (atomLeft ⟨6021,by decide⟩) (atomRight ⟨6021,by decide⟩) := by
  have hs : atomSpan ⟨6021,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6021,by decide⟩ = (⟨3676644233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6021,by decide⟩ = (⟨217877543,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6021_0_0j0
  · exact n6021_0_0j1
  · exact n6021_0_0j2
  · exact n6021_0_0j3
  · exact n6021_0_0j4
  · exact n6021_0_0j5
  · exact n6021_0_0j6
  · exact n6021_0_0j7
  · exact n6021_0_0j8
  · exact n6021_0_0j9
  · exact n6021_0_0j10
private theorem n6022_0_0j0 : SpanFeatureComponent (atomOwner ⟨6022,by decide⟩) 129 (⟨217877543,335544320,by decide,by decide⟩ : ℚ) (⟨7181099,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6022_0_0v (by simp) n6022_0_0t0
private theorem n6022_0_0j1 : SpanFeatureComponent (atomOwner ⟨6022,by decide⟩) 129 (⟨217877543,335544320,by decide,by decide⟩ : ℚ) (⟨7181099,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6022_0_0v (by simp) n6022_0_0t1
private theorem n6022_0_0j2 : SpanFeatureComponent (atomOwner ⟨6022,by decide⟩) 129 (⟨217877543,335544320,by decide,by decide⟩ : ℚ) (⟨7181099,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6022_0_0v (by simp) n6022_0_0t2
private theorem n6022_0_0j3 : SpanFeatureComponent (atomOwner ⟨6022,by decide⟩) 129 (⟨217877543,335544320,by decide,by decide⟩ : ℚ) (⟨7181099,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6022_0_0v (by simp) n6022_0_0t3
private theorem n6022_0_0j5 : SpanFeatureComponent (atomOwner ⟨6022,by decide⟩) 129 (⟨217877543,335544320,by decide,by decide⟩ : ℚ) (⟨7181099,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6022_0_0v (by simp) n6022_0_0t5
private theorem n6022_0_0j6 : SpanFeatureComponent (atomOwner ⟨6022,by decide⟩) 129 (⟨217877543,335544320,by decide,by decide⟩ : ℚ) (⟨7181099,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6022_0_0v (fun _ => activeSpan129) n6022_0_0t6
private theorem n6022_0_0j7 : SpanFeatureComponent (atomOwner ⟨6022,by decide⟩) 129 (⟨217877543,335544320,by decide,by decide⟩ : ℚ) (⟨7181099,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6022_0_0v (by simp) n6022_0_0t7
private theorem n6022_0_0j8 : SpanFeatureComponent (atomOwner ⟨6022,by decide⟩) 129 (⟨217877543,335544320,by decide,by decide⟩ : ℚ) (⟨7181099,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6022_0_0v (by simp) n6022_0_0t8
private theorem n6022_0_0j9 : SpanFeatureComponent (atomOwner ⟨6022,by decide⟩) 129 (⟨217877543,335544320,by decide,by decide⟩ : ℚ) (⟨7181099,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6022_0_0v (by simp) n6022_0_0t9
private theorem n6022_0_0j4 : SpanFeatureComponent (atomOwner ⟨6022,by decide⟩) 129 (⟨217877543,335544320,by decide,by decide⟩ : ℚ) (⟨7181099,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6022_valid endpointValue6023_valid endpointPass6022_4
private theorem n6022_0_0j10 : SpanFeatureComponent (atomOwner ⟨6022,by decide⟩) 129 (⟨217877543,335544320,by decide,by decide⟩ : ℚ) (⟨7181099,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6022_valid endpointValue6023_valid endpointPass6022_10
theorem atomReplay6022 : Numerics.SpanFeatureBounds (atomOwner ⟨6022,by decide⟩) (atomSpan ⟨6022,by decide⟩) (atomLeft ⟨6022,by decide⟩) (atomRight ⟨6022,by decide⟩) := by
  have hs : atomSpan ⟨6022,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6022,by decide⟩ = (⟨217877543,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6022,by decide⟩ = (⟨7181099,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6022_0_0j0
  · exact n6022_0_0j1
  · exact n6022_0_0j2
  · exact n6022_0_0j3
  · exact n6022_0_0j4
  · exact n6022_0_0j5
  · exact n6022_0_0j6
  · exact n6022_0_0j7
  · exact n6022_0_0j8
  · exact n6022_0_0j9
  · exact n6022_0_0j10
private theorem n6023_0_0j0 : SpanFeatureComponent (atomOwner ⟨6023,by decide⟩) 129 (⟨7181099,11059200,by decide,by decide⟩ : ℚ) (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6023_0_0v (by simp) n6023_0_0t0
private theorem n6023_0_0j1 : SpanFeatureComponent (atomOwner ⟨6023,by decide⟩) 129 (⟨7181099,11059200,by decide,by decide⟩ : ℚ) (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6023_0_0v (by simp) n6023_0_0t1
private theorem n6023_0_0j2 : SpanFeatureComponent (atomOwner ⟨6023,by decide⟩) 129 (⟨7181099,11059200,by decide,by decide⟩ : ℚ) (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6023_0_0v (by simp) n6023_0_0t2
private theorem n6023_0_0j3 : SpanFeatureComponent (atomOwner ⟨6023,by decide⟩) 129 (⟨7181099,11059200,by decide,by decide⟩ : ℚ) (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6023_0_0v (by simp) n6023_0_0t3
private theorem n6023_0_0j5 : SpanFeatureComponent (atomOwner ⟨6023,by decide⟩) 129 (⟨7181099,11059200,by decide,by decide⟩ : ℚ) (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6023_0_0v (by simp) n6023_0_0t5
private theorem n6023_0_0j6 : SpanFeatureComponent (atomOwner ⟨6023,by decide⟩) 129 (⟨7181099,11059200,by decide,by decide⟩ : ℚ) (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6023_0_0v (fun _ => activeSpan129) n6023_0_0t6
private theorem n6023_0_0j7 : SpanFeatureComponent (atomOwner ⟨6023,by decide⟩) 129 (⟨7181099,11059200,by decide,by decide⟩ : ℚ) (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6023_0_0v (by simp) n6023_0_0t7
private theorem n6023_0_0j8 : SpanFeatureComponent (atomOwner ⟨6023,by decide⟩) 129 (⟨7181099,11059200,by decide,by decide⟩ : ℚ) (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6023_0_0v (by simp) n6023_0_0t8
private theorem n6023_0_0j9 : SpanFeatureComponent (atomOwner ⟨6023,by decide⟩) 129 (⟨7181099,11059200,by decide,by decide⟩ : ℚ) (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6023_0_0v (by simp) n6023_0_0t9
private theorem n6023_0_0j4 : SpanFeatureComponent (atomOwner ⟨6023,by decide⟩) 129 (⟨7181099,11059200,by decide,by decide⟩ : ℚ) (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6023_valid endpointValue6024_valid endpointPass6023_4
private theorem n6023_0_0j10 : SpanFeatureComponent (atomOwner ⟨6023,by decide⟩) 129 (⟨7181099,11059200,by decide,by decide⟩ : ℚ) (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6023_valid endpointValue6024_valid endpointPass6023_10
theorem atomReplay6023 : Numerics.SpanFeatureBounds (atomOwner ⟨6023,by decide⟩) (atomSpan ⟨6023,by decide⟩) (atomLeft ⟨6023,by decide⟩) (atomRight ⟨6023,by decide⟩) := by
  have hs : atomSpan ⟨6023,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6023,by decide⟩ = (⟨7181099,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6023,by decide⟩ = (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6023_0_0j0
  · exact n6023_0_0j1
  · exact n6023_0_0j2
  · exact n6023_0_0j3
  · exact n6023_0_0j4
  · exact n6023_0_0j5
  · exact n6023_0_0j6
  · exact n6023_0_0j7
  · exact n6023_0_0j8
  · exact n6023_0_0j9
  · exact n6023_0_0j10
private theorem n6024_0_0j0 : SpanFeatureComponent (atomOwner ⟨6024,by decide⟩) 129 (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) (⟨136177797,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6024_0_0v (by simp) n6024_0_0t0
private theorem n6024_0_0j1 : SpanFeatureComponent (atomOwner ⟨6024,by decide⟩) 129 (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) (⟨136177797,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6024_0_0v (by simp) n6024_0_0t1
private theorem n6024_0_0j2 : SpanFeatureComponent (atomOwner ⟨6024,by decide⟩) 129 (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) (⟨136177797,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6024_0_0v (by simp) n6024_0_0t2
private theorem n6024_0_0j3 : SpanFeatureComponent (atomOwner ⟨6024,by decide⟩) 129 (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) (⟨136177797,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6024_0_0v (by simp) n6024_0_0t3
private theorem n6024_0_0j5 : SpanFeatureComponent (atomOwner ⟨6024,by decide⟩) 129 (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) (⟨136177797,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6024_0_0v (by simp) n6024_0_0t5
private theorem n6024_0_0j6 : SpanFeatureComponent (atomOwner ⟨6024,by decide⟩) 129 (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) (⟨136177797,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6024_0_0v (fun _ => activeSpan129) n6024_0_0t6
private theorem n6024_0_0j7 : SpanFeatureComponent (atomOwner ⟨6024,by decide⟩) 129 (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) (⟨136177797,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6024_0_0v (by simp) n6024_0_0t7
private theorem n6024_0_0j8 : SpanFeatureComponent (atomOwner ⟨6024,by decide⟩) 129 (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) (⟨136177797,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6024_0_0v (by simp) n6024_0_0t8
private theorem n6024_0_0j9 : SpanFeatureComponent (atomOwner ⟨6024,by decide⟩) 129 (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) (⟨136177797,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6024_0_0v (by simp) n6024_0_0t9
private theorem n6024_0_0j4 : SpanFeatureComponent (atomOwner ⟨6024,by decide⟩) 129 (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) (⟨136177797,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6024_valid endpointValue6025_valid endpointPass6024_4
private theorem n6024_0_0j10 : SpanFeatureComponent (atomOwner ⟨6024,by decide⟩) 129 (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) (⟨136177797,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6024_valid endpointValue6025_valid endpointPass6024_10
theorem atomReplay6024 : Numerics.SpanFeatureBounds (atomOwner ⟨6024,by decide⟩) (atomSpan ⟨6024,by decide⟩) (atomLeft ⟨6024,by decide⟩) (atomRight ⟨6024,by decide⟩) := by
  have hs : atomSpan ⟨6024,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6024,by decide⟩ = (⟨5882818691,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6024,by decide⟩ = (⟨136177797,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6024_0_0j0
  · exact n6024_0_0j1
  · exact n6024_0_0j2
  · exact n6024_0_0j3
  · exact n6024_0_0j4
  · exact n6024_0_0j5
  · exact n6024_0_0j6
  · exact n6024_0_0j7
  · exact n6024_0_0j8
  · exact n6024_0_0j9
  · exact n6024_0_0j10
private theorem n6025_0_0j0 : SpanFeatureComponent (atomOwner ⟨6025,by decide⟩) 129 (⟨136177797,209715200,by decide,by decide⟩ : ℚ) (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6025_0_0v (by simp) n6025_0_0t0
private theorem n6025_0_0j1 : SpanFeatureComponent (atomOwner ⟨6025,by decide⟩) 129 (⟨136177797,209715200,by decide,by decide⟩ : ℚ) (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6025_0_0v (by simp) n6025_0_0t1
private theorem n6025_0_0j2 : SpanFeatureComponent (atomOwner ⟨6025,by decide⟩) 129 (⟨136177797,209715200,by decide,by decide⟩ : ℚ) (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6025_0_0v (by simp) n6025_0_0t2
private theorem n6025_0_0j3 : SpanFeatureComponent (atomOwner ⟨6025,by decide⟩) 129 (⟨136177797,209715200,by decide,by decide⟩ : ℚ) (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6025_0_0v (by simp) n6025_0_0t3
private theorem n6025_0_0j5 : SpanFeatureComponent (atomOwner ⟨6025,by decide⟩) 129 (⟨136177797,209715200,by decide,by decide⟩ : ℚ) (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6025_0_0v (by simp) n6025_0_0t5
private theorem n6025_0_0j6 : SpanFeatureComponent (atomOwner ⟨6025,by decide⟩) 129 (⟨136177797,209715200,by decide,by decide⟩ : ℚ) (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6025_0_0v (fun _ => activeSpan129) n6025_0_0t6
private theorem n6025_0_0j7 : SpanFeatureComponent (atomOwner ⟨6025,by decide⟩) 129 (⟨136177797,209715200,by decide,by decide⟩ : ℚ) (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6025_0_0v (by simp) n6025_0_0t7
private theorem n6025_0_0j8 : SpanFeatureComponent (atomOwner ⟨6025,by decide⟩) 129 (⟨136177797,209715200,by decide,by decide⟩ : ℚ) (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6025_0_0v (by simp) n6025_0_0t8
private theorem n6025_0_0j9 : SpanFeatureComponent (atomOwner ⟨6025,by decide⟩) 129 (⟨136177797,209715200,by decide,by decide⟩ : ℚ) (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6025_0_0v (by simp) n6025_0_0t9
private theorem n6025_0_0j4 : SpanFeatureComponent (atomOwner ⟨6025,by decide⟩) 129 (⟨136177797,209715200,by decide,by decide⟩ : ℚ) (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6025_valid endpointValue6026_valid endpointPass6025_4
private theorem n6025_0_0j10 : SpanFeatureComponent (atomOwner ⟨6025,by decide⟩) 129 (⟨136177797,209715200,by decide,by decide⟩ : ℚ) (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6025_valid endpointValue6026_valid endpointPass6025_10
theorem atomReplay6025 : Numerics.SpanFeatureBounds (atomOwner ⟨6025,by decide⟩) (atomSpan ⟨6025,by decide⟩) (atomLeft ⟨6025,by decide⟩) (atomRight ⟨6025,by decide⟩) := by
  have hs : atomSpan ⟨6025,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6025,by decide⟩ = (⟨136177797,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6025,by decide⟩ = (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6025_0_0j0
  · exact n6025_0_0j1
  · exact n6025_0_0j2
  · exact n6025_0_0j3
  · exact n6025_0_0j4
  · exact n6025_0_0j5
  · exact n6025_0_0j6
  · exact n6025_0_0j7
  · exact n6025_0_0j8
  · exact n6025_0_0j9
  · exact n6025_0_0j10
private theorem n6026_0_0j0 : SpanFeatureComponent (atomOwner ⟨6026,by decide⟩) 129 (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) (⟨91921943,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6026_0_0v (by simp) n6026_0_0t0
private theorem n6026_0_0j1 : SpanFeatureComponent (atomOwner ⟨6026,by decide⟩) 129 (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) (⟨91921943,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6026_0_0v (by simp) n6026_0_0t1
private theorem n6026_0_0j2 : SpanFeatureComponent (atomOwner ⟨6026,by decide⟩) 129 (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) (⟨91921943,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6026_0_0v (by simp) n6026_0_0t2
private theorem n6026_0_0j3 : SpanFeatureComponent (atomOwner ⟨6026,by decide⟩) 129 (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) (⟨91921943,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6026_0_0v (by simp) n6026_0_0t3
private theorem n6026_0_0j5 : SpanFeatureComponent (atomOwner ⟨6026,by decide⟩) 129 (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) (⟨91921943,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6026_0_0v (by simp) n6026_0_0t5
private theorem n6026_0_0j6 : SpanFeatureComponent (atomOwner ⟨6026,by decide⟩) 129 (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) (⟨91921943,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6026_0_0v (fun _ => activeSpan129) n6026_0_0t6
private theorem n6026_0_0j7 : SpanFeatureComponent (atomOwner ⟨6026,by decide⟩) 129 (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) (⟨91921943,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6026_0_0v (by simp) n6026_0_0t7
private theorem n6026_0_0j8 : SpanFeatureComponent (atomOwner ⟨6026,by decide⟩) 129 (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) (⟨91921943,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6026_0_0v (by simp) n6026_0_0t8
private theorem n6026_0_0j9 : SpanFeatureComponent (atomOwner ⟨6026,by decide⟩) 129 (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) (⟨91921943,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6026_0_0v (by simp) n6026_0_0t9
private theorem n6026_0_0j4 : SpanFeatureComponent (atomOwner ⟨6026,by decide⟩) 129 (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) (⟨91921943,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6026_valid endpointValue6027_valid endpointPass6026_4
private theorem n6026_0_0j10 : SpanFeatureComponent (atomOwner ⟨6026,by decide⟩) 129 (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) (⟨91921943,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6026_valid endpointValue6027_valid endpointPass6026_10
theorem atomReplay6026 : Numerics.SpanFeatureBounds (atomOwner ⟨6026,by decide⟩) (atomSpan ⟨6026,by decide⟩) (atomLeft ⟨6026,by decide⟩) (atomRight ⟨6026,by decide⟩) := by
  have hs : atomSpan ⟨6026,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6026,by decide⟩ = (⟨29414713589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6026,by decide⟩ = (⟨91921943,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6026_0_0j0
  · exact n6026_0_0j1
  · exact n6026_0_0j2
  · exact n6026_0_0j3
  · exact n6026_0_0j4
  · exact n6026_0_0j5
  · exact n6026_0_0j6
  · exact n6026_0_0j7
  · exact n6026_0_0j8
  · exact n6026_0_0j9
  · exact n6026_0_0j10
private theorem n6027_0_0j0 : SpanFeatureComponent (atomOwner ⟨6027,by decide⟩) 129 (⟨91921943,141557760,by decide,by decide⟩ : ℚ) (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6027_0_0v (by simp) n6027_0_0t0
private theorem n6027_0_0j1 : SpanFeatureComponent (atomOwner ⟨6027,by decide⟩) 129 (⟨91921943,141557760,by decide,by decide⟩ : ℚ) (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6027_0_0v (by simp) n6027_0_0t1
private theorem n6027_0_0j2 : SpanFeatureComponent (atomOwner ⟨6027,by decide⟩) 129 (⟨91921943,141557760,by decide,by decide⟩ : ℚ) (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6027_0_0v (by simp) n6027_0_0t2
private theorem n6027_0_0j3 : SpanFeatureComponent (atomOwner ⟨6027,by decide⟩) 129 (⟨91921943,141557760,by decide,by decide⟩ : ℚ) (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6027_0_0v (by simp) n6027_0_0t3
private theorem n6027_0_0j5 : SpanFeatureComponent (atomOwner ⟨6027,by decide⟩) 129 (⟨91921943,141557760,by decide,by decide⟩ : ℚ) (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6027_0_0v (by simp) n6027_0_0t5
private theorem n6027_0_0j6 : SpanFeatureComponent (atomOwner ⟨6027,by decide⟩) 129 (⟨91921943,141557760,by decide,by decide⟩ : ℚ) (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6027_0_0v (fun _ => activeSpan129) n6027_0_0t6
private theorem n6027_0_0j7 : SpanFeatureComponent (atomOwner ⟨6027,by decide⟩) 129 (⟨91921943,141557760,by decide,by decide⟩ : ℚ) (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6027_0_0v (by simp) n6027_0_0t7
private theorem n6027_0_0j8 : SpanFeatureComponent (atomOwner ⟨6027,by decide⟩) 129 (⟨91921943,141557760,by decide,by decide⟩ : ℚ) (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6027_0_0v (by simp) n6027_0_0t8
private theorem n6027_0_0j9 : SpanFeatureComponent (atomOwner ⟨6027,by decide⟩) 129 (⟨91921943,141557760,by decide,by decide⟩ : ℚ) (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6027_0_0v (by simp) n6027_0_0t9
private theorem n6027_0_0j4 : SpanFeatureComponent (atomOwner ⟨6027,by decide⟩) 129 (⟨91921943,141557760,by decide,by decide⟩ : ℚ) (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6027_valid endpointValue6028_valid endpointPass6027_4
private theorem n6027_0_0j10 : SpanFeatureComponent (atomOwner ⟨6027,by decide⟩) 129 (⟨91921943,141557760,by decide,by decide⟩ : ℚ) (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6027_valid endpointValue6028_valid endpointPass6027_10
theorem atomReplay6027 : Numerics.SpanFeatureBounds (atomOwner ⟨6027,by decide⟩) (atomSpan ⟨6027,by decide⟩) (atomLeft ⟨6027,by decide⟩) (atomRight ⟨6027,by decide⟩) := by
  have hs : atomSpan ⟨6027,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6027,by decide⟩ = (⟨91921943,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6027,by decide⟩ = (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6027_0_0j0
  · exact n6027_0_0j1
  · exact n6027_0_0j2
  · exact n6027_0_0j3
  · exact n6027_0_0j4
  · exact n6027_0_0j5
  · exact n6027_0_0j6
  · exact n6027_0_0j7
  · exact n6027_0_0j8
  · exact n6027_0_0j9
  · exact n6027_0_0j10
private theorem n6028_0_0j0 : SpanFeatureComponent (atomOwner ⟨6028,by decide⟩) 129 (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6028_0_0v (by simp) n6028_0_0t0
private theorem n6028_0_0j1 : SpanFeatureComponent (atomOwner ⟨6028,by decide⟩) 129 (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6028_0_0v (by simp) n6028_0_0t1
private theorem n6028_0_0j2 : SpanFeatureComponent (atomOwner ⟨6028,by decide⟩) 129 (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6028_0_0v (by simp) n6028_0_0t2
private theorem n6028_0_0j3 : SpanFeatureComponent (atomOwner ⟨6028,by decide⟩) 129 (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6028_0_0v (by simp) n6028_0_0t3
private theorem n6028_0_0j5 : SpanFeatureComponent (atomOwner ⟨6028,by decide⟩) 129 (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6028_0_0v (by simp) n6028_0_0t5
private theorem n6028_0_0j6 : SpanFeatureComponent (atomOwner ⟨6028,by decide⟩) 129 (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6028_0_0v (fun _ => activeSpan129) n6028_0_0t6
private theorem n6028_0_0j7 : SpanFeatureComponent (atomOwner ⟨6028,by decide⟩) 129 (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6028_0_0v (by simp) n6028_0_0t7
private theorem n6028_0_0j8 : SpanFeatureComponent (atomOwner ⟨6028,by decide⟩) 129 (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6028_0_0v (by simp) n6028_0_0t8
private theorem n6028_0_0j9 : SpanFeatureComponent (atomOwner ⟨6028,by decide⟩) 129 (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6028_0_0v (by simp) n6028_0_0t9
private theorem n6028_0_0j4 : SpanFeatureComponent (atomOwner ⟨6028,by decide⟩) 129 (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6028_valid endpointValue6029_valid endpointPass6028_4
private theorem n6028_0_0j10 : SpanFeatureComponent (atomOwner ⟨6028,by decide⟩) 129 (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6028_valid endpointValue6029_valid endpointPass6028_10
theorem atomReplay6028 : Numerics.SpanFeatureBounds (atomOwner ⟨6028,by decide⟩) (atomSpan ⟨6028,by decide⟩) (atomLeft ⟨6028,by decide⟩) (atomRight ⟨6028,by decide⟩) := by
  have hs : atomSpan ⟨6028,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6028,by decide⟩ = (⟨1089456617,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6028,by decide⟩ = (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6028_0_0j0
  · exact n6028_0_0j1
  · exact n6028_0_0j2
  · exact n6028_0_0j3
  · exact n6028_0_0j4
  · exact n6028_0_0j5
  · exact n6028_0_0j6
  · exact n6028_0_0j7
  · exact n6028_0_0j8
  · exact n6028_0_0j9
  · exact n6028_0_0j10
private theorem n6029_0_0j0 : SpanFeatureComponent (atomOwner ⟨6029,by decide⟩) 129 (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6029_0_0v (by simp) n6029_0_0t0
private theorem n6029_0_0j1 : SpanFeatureComponent (atomOwner ⟨6029,by decide⟩) 129 (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6029_0_0v (by simp) n6029_0_0t1
private theorem n6029_0_0j2 : SpanFeatureComponent (atomOwner ⟨6029,by decide⟩) 129 (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6029_0_0v (by simp) n6029_0_0t2
private theorem n6029_0_0j3 : SpanFeatureComponent (atomOwner ⟨6029,by decide⟩) 129 (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6029_0_0v (by simp) n6029_0_0t3
private theorem n6029_0_0j5 : SpanFeatureComponent (atomOwner ⟨6029,by decide⟩) 129 (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6029_0_0v (by simp) n6029_0_0t5
private theorem n6029_0_0j6 : SpanFeatureComponent (atomOwner ⟨6029,by decide⟩) 129 (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6029_0_0v (fun _ => activeSpan129) n6029_0_0t6
private theorem n6029_0_0j7 : SpanFeatureComponent (atomOwner ⟨6029,by decide⟩) 129 (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6029_0_0v (by simp) n6029_0_0t7
private theorem n6029_0_0j8 : SpanFeatureComponent (atomOwner ⟨6029,by decide⟩) 129 (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6029_0_0v (by simp) n6029_0_0t8
private theorem n6029_0_0j9 : SpanFeatureComponent (atomOwner ⟨6029,by decide⟩) 129 (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6029_0_0v (by simp) n6029_0_0t9
private theorem n6029_0_0j4 : SpanFeatureComponent (atomOwner ⟨6029,by decide⟩) 129 (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6029_valid endpointValue6030_valid endpointPass6029_4
private theorem n6029_0_0j10 : SpanFeatureComponent (atomOwner ⟨6029,by decide⟩) 129 (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6029_valid endpointValue6030_valid endpointPass6029_10
theorem atomReplay6029 : Numerics.SpanFeatureBounds (atomOwner ⟨6029,by decide⟩) (atomSpan ⟨6029,by decide⟩) (atomLeft ⟨6029,by decide⟩) (atomRight ⟨6029,by decide⟩) := by
  have hs : atomSpan ⟨6029,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6029,by decide⟩ = (⟨735390857,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6029,by decide⟩ = (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6029_0_0j0
  · exact n6029_0_0j1
  · exact n6029_0_0j2
  · exact n6029_0_0j3
  · exact n6029_0_0j4
  · exact n6029_0_0j5
  · exact n6029_0_0j6
  · exact n6029_0_0j7
  · exact n6029_0_0j8
  · exact n6029_0_0j9
  · exact n6029_0_0j10
private theorem n6030_0_0j0 : SpanFeatureComponent (atomOwner ⟨6030,by decide⟩) 129 (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) (⟨2127911,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6030_0_0v (by simp) n6030_0_0t0
private theorem n6030_0_0j1 : SpanFeatureComponent (atomOwner ⟨6030,by decide⟩) 129 (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) (⟨2127911,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6030_0_0v (by simp) n6030_0_0t1
private theorem n6030_0_0j2 : SpanFeatureComponent (atomOwner ⟨6030,by decide⟩) 129 (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) (⟨2127911,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6030_0_0v (by simp) n6030_0_0t2
private theorem n6030_0_0j3 : SpanFeatureComponent (atomOwner ⟨6030,by decide⟩) 129 (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) (⟨2127911,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6030_0_0v (by simp) n6030_0_0t3
private theorem n6030_0_0j5 : SpanFeatureComponent (atomOwner ⟨6030,by decide⟩) 129 (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) (⟨2127911,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6030_0_0v (by simp) n6030_0_0t5
private theorem n6030_0_0j6 : SpanFeatureComponent (atomOwner ⟨6030,by decide⟩) 129 (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) (⟨2127911,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6030_0_0v (fun _ => activeSpan129) n6030_0_0t6
private theorem n6030_0_0j7 : SpanFeatureComponent (atomOwner ⟨6030,by decide⟩) 129 (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) (⟨2127911,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6030_0_0v (by simp) n6030_0_0t7
private theorem n6030_0_0j8 : SpanFeatureComponent (atomOwner ⟨6030,by decide⟩) 129 (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) (⟨2127911,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6030_0_0v (by simp) n6030_0_0t8
private theorem n6030_0_0j9 : SpanFeatureComponent (atomOwner ⟨6030,by decide⟩) 129 (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) (⟨2127911,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6030_0_0v (by simp) n6030_0_0t9
private theorem n6030_0_0j4 : SpanFeatureComponent (atomOwner ⟨6030,by decide⟩) 129 (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) (⟨2127911,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6030_valid endpointValue6031_valid endpointPass6030_4
private theorem n6030_0_0j10 : SpanFeatureComponent (atomOwner ⟨6030,by decide⟩) 129 (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) (⟨2127911,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6030_valid endpointValue6031_valid endpointPass6030_10
theorem atomReplay6030 : Numerics.SpanFeatureBounds (atomOwner ⟨6030,by decide⟩) (atomSpan ⟨6030,by decide⟩) (atomLeft ⟨6030,by decide⟩) (atomRight ⟨6030,by decide⟩) := by
  have hs : atomSpan ⟨6030,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6030,by decide⟩ = (⟨29415938617,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6030,by decide⟩ = (⟨2127911,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6030_0_0j0
  · exact n6030_0_0j1
  · exact n6030_0_0j2
  · exact n6030_0_0j3
  · exact n6030_0_0j4
  · exact n6030_0_0j5
  · exact n6030_0_0j6
  · exact n6030_0_0j7
  · exact n6030_0_0j8
  · exact n6030_0_0j9
  · exact n6030_0_0j10
private theorem n6031_0_0j0 : SpanFeatureComponent (atomOwner ⟨6031,by decide⟩) 129 (⟨2127911,3276800,by decide,by decide⟩ : ℚ) (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6031_0_0v (by simp) n6031_0_0t0
private theorem n6031_0_0j1 : SpanFeatureComponent (atomOwner ⟨6031,by decide⟩) 129 (⟨2127911,3276800,by decide,by decide⟩ : ℚ) (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6031_0_0v (by simp) n6031_0_0t1
private theorem n6031_0_0j2 : SpanFeatureComponent (atomOwner ⟨6031,by decide⟩) 129 (⟨2127911,3276800,by decide,by decide⟩ : ℚ) (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6031_0_0v (by simp) n6031_0_0t2
private theorem n6031_0_0j3 : SpanFeatureComponent (atomOwner ⟨6031,by decide⟩) 129 (⟨2127911,3276800,by decide,by decide⟩ : ℚ) (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6031_0_0v (by simp) n6031_0_0t3
private theorem n6031_0_0j5 : SpanFeatureComponent (atomOwner ⟨6031,by decide⟩) 129 (⟨2127911,3276800,by decide,by decide⟩ : ℚ) (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6031_0_0v (by simp) n6031_0_0t5
private theorem n6031_0_0j6 : SpanFeatureComponent (atomOwner ⟨6031,by decide⟩) 129 (⟨2127911,3276800,by decide,by decide⟩ : ℚ) (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6031_0_0v (fun _ => activeSpan129) n6031_0_0t6
private theorem n6031_0_0j7 : SpanFeatureComponent (atomOwner ⟨6031,by decide⟩) 129 (⟨2127911,3276800,by decide,by decide⟩ : ℚ) (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6031_0_0v (by simp) n6031_0_0t7
private theorem n6031_0_0j8 : SpanFeatureComponent (atomOwner ⟨6031,by decide⟩) 129 (⟨2127911,3276800,by decide,by decide⟩ : ℚ) (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6031_0_0v (by simp) n6031_0_0t8
private theorem n6031_0_0j9 : SpanFeatureComponent (atomOwner ⟨6031,by decide⟩) 129 (⟨2127911,3276800,by decide,by decide⟩ : ℚ) (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6031_0_0v (by simp) n6031_0_0t9
private theorem n6031_0_0j4 : SpanFeatureComponent (atomOwner ⟨6031,by decide⟩) 129 (⟨2127911,3276800,by decide,by decide⟩ : ℚ) (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6031_valid endpointValue6032_valid endpointPass6031_4
private theorem n6031_0_0j10 : SpanFeatureComponent (atomOwner ⟨6031,by decide⟩) 129 (⟨2127911,3276800,by decide,by decide⟩ : ℚ) (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6031_valid endpointValue6032_valid endpointPass6031_10
theorem atomReplay6031 : Numerics.SpanFeatureBounds (atomOwner ⟨6031,by decide⟩) (atomSpan ⟨6031,by decide⟩) (atomLeft ⟨6031,by decide⟩) (atomRight ⟨6031,by decide⟩) := by
  have hs : atomSpan ⟨6031,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6031,by decide⟩ = (⟨2127911,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6031,by decide⟩ = (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6031_0_0j0
  · exact n6031_0_0j1
  · exact n6031_0_0j2
  · exact n6031_0_0j3
  · exact n6031_0_0j4
  · exact n6031_0_0j5
  · exact n6031_0_0j6
  · exact n6031_0_0j7
  · exact n6031_0_0j8
  · exact n6031_0_0j9
  · exact n6031_0_0j10
private theorem n6032_0_0j0 : SpanFeatureComponent (atomOwner ⟨6032,by decide⟩) 129 (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6032_0_0v (by simp) n6032_0_0t0
private theorem n6032_0_0j1 : SpanFeatureComponent (atomOwner ⟨6032,by decide⟩) 129 (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6032_0_0v (by simp) n6032_0_0t1
private theorem n6032_0_0j2 : SpanFeatureComponent (atomOwner ⟨6032,by decide⟩) 129 (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6032_0_0v (by simp) n6032_0_0t2
private theorem n6032_0_0j3 : SpanFeatureComponent (atomOwner ⟨6032,by decide⟩) 129 (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6032_0_0v (by simp) n6032_0_0t3
private theorem n6032_0_0j5 : SpanFeatureComponent (atomOwner ⟨6032,by decide⟩) 129 (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6032_0_0v (by simp) n6032_0_0t5
private theorem n6032_0_0j6 : SpanFeatureComponent (atomOwner ⟨6032,by decide⟩) 129 (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6032_0_0v (fun _ => activeSpan129) n6032_0_0t6
private theorem n6032_0_0j7 : SpanFeatureComponent (atomOwner ⟨6032,by decide⟩) 129 (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6032_0_0v (by simp) n6032_0_0t7
private theorem n6032_0_0j8 : SpanFeatureComponent (atomOwner ⟨6032,by decide⟩) 129 (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6032_0_0v (by simp) n6032_0_0t8
private theorem n6032_0_0j9 : SpanFeatureComponent (atomOwner ⟨6032,by decide⟩) 129 (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6032_0_0v (by simp) n6032_0_0t9
private theorem n6032_0_0j4 : SpanFeatureComponent (atomOwner ⟨6032,by decide⟩) 129 (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6032_valid endpointValue6033_valid endpointPass6032_4
private theorem n6032_0_0j10 : SpanFeatureComponent (atomOwner ⟨6032,by decide⟩) 129 (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6032_valid endpointValue6033_valid endpointPass6032_10
theorem atomReplay6032 : Numerics.SpanFeatureBounds (atomOwner ⟨6032,by decide⟩) (atomSpan ⟨6032,by decide⟩) (atomLeft ⟨6032,by decide⟩) (atomRight ⟨6032,by decide⟩) := by
  have hs : atomSpan ⟨6032,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6032,by decide⟩ = (⟨5883308683,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6032,by decide⟩ = (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6032_0_0j0
  · exact n6032_0_0j1
  · exact n6032_0_0j2
  · exact n6032_0_0j3
  · exact n6032_0_0j4
  · exact n6032_0_0j5
  · exact n6032_0_0j6
  · exact n6032_0_0j7
  · exact n6032_0_0j8
  · exact n6032_0_0j9
  · exact n6032_0_0j10
private theorem n6033_0_0j0 : SpanFeatureComponent (atomOwner ⟨6033,by decide⟩) 129 (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) (⟨217904763,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6033_0_0v (by simp) n6033_0_0t0
private theorem n6033_0_0j1 : SpanFeatureComponent (atomOwner ⟨6033,by decide⟩) 129 (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) (⟨217904763,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6033_0_0v (by simp) n6033_0_0t1
private theorem n6033_0_0j2 : SpanFeatureComponent (atomOwner ⟨6033,by decide⟩) 129 (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) (⟨217904763,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6033_0_0v (by simp) n6033_0_0t2
private theorem n6033_0_0j3 : SpanFeatureComponent (atomOwner ⟨6033,by decide⟩) 129 (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) (⟨217904763,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6033_0_0v (by simp) n6033_0_0t3
private theorem n6033_0_0j5 : SpanFeatureComponent (atomOwner ⟨6033,by decide⟩) 129 (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) (⟨217904763,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6033_0_0v (by simp) n6033_0_0t5
private theorem n6033_0_0j6 : SpanFeatureComponent (atomOwner ⟨6033,by decide⟩) 129 (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) (⟨217904763,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6033_0_0v (fun _ => activeSpan129) n6033_0_0t6
private theorem n6033_0_0j7 : SpanFeatureComponent (atomOwner ⟨6033,by decide⟩) 129 (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) (⟨217904763,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6033_0_0v (by simp) n6033_0_0t7
private theorem n6033_0_0j8 : SpanFeatureComponent (atomOwner ⟨6033,by decide⟩) 129 (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) (⟨217904763,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6033_0_0v (by simp) n6033_0_0t8
private theorem n6033_0_0j9 : SpanFeatureComponent (atomOwner ⟨6033,by decide⟩) 129 (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) (⟨217904763,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6033_0_0v (by simp) n6033_0_0t9
private theorem n6033_0_0j4 : SpanFeatureComponent (atomOwner ⟨6033,by decide⟩) 129 (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) (⟨217904763,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6033_valid endpointValue6034_valid endpointPass6033_4
private theorem n6033_0_0j10 : SpanFeatureComponent (atomOwner ⟨6033,by decide⟩) 129 (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) (⟨217904763,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6033_valid endpointValue6034_valid endpointPass6033_10
theorem atomReplay6033 : Numerics.SpanFeatureBounds (atomOwner ⟨6033,by decide⟩) (atomSpan ⟨6033,by decide⟩) (atomLeft ⟨6033,by decide⟩) (atomRight ⟨6033,by decide⟩) := by
  have hs : atomSpan ⟨6033,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6033,by decide⟩ = (⟨3677105483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6033,by decide⟩ = (⟨217904763,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6033_0_0j0
  · exact n6033_0_0j1
  · exact n6033_0_0j2
  · exact n6033_0_0j3
  · exact n6033_0_0j4
  · exact n6033_0_0j5
  · exact n6033_0_0j6
  · exact n6033_0_0j7
  · exact n6033_0_0j8
  · exact n6033_0_0j9
  · exact n6033_0_0j10
private theorem n6034_0_0j0 : SpanFeatureComponent (atomOwner ⟨6034,by decide⟩) 129 (⟨217904763,335544320,by decide,by decide⟩ : ℚ) (⟨459647513,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6034_0_0v (by simp) n6034_0_0t0
private theorem n6034_0_0j1 : SpanFeatureComponent (atomOwner ⟨6034,by decide⟩) 129 (⟨217904763,335544320,by decide,by decide⟩ : ℚ) (⟨459647513,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6034_0_0v (by simp) n6034_0_0t1
private theorem n6034_0_0j2 : SpanFeatureComponent (atomOwner ⟨6034,by decide⟩) 129 (⟨217904763,335544320,by decide,by decide⟩ : ℚ) (⟨459647513,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6034_0_0v (by simp) n6034_0_0t2
private theorem n6034_0_0j3 : SpanFeatureComponent (atomOwner ⟨6034,by decide⟩) 129 (⟨217904763,335544320,by decide,by decide⟩ : ℚ) (⟨459647513,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6034_0_0v (by simp) n6034_0_0t3
private theorem n6034_0_0j5 : SpanFeatureComponent (atomOwner ⟨6034,by decide⟩) 129 (⟨217904763,335544320,by decide,by decide⟩ : ℚ) (⟨459647513,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6034_0_0v (by simp) n6034_0_0t5
private theorem n6034_0_0j6 : SpanFeatureComponent (atomOwner ⟨6034,by decide⟩) 129 (⟨217904763,335544320,by decide,by decide⟩ : ℚ) (⟨459647513,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6034_0_0v (fun _ => activeSpan129) n6034_0_0t6
private theorem n6034_0_0j7 : SpanFeatureComponent (atomOwner ⟨6034,by decide⟩) 129 (⟨217904763,335544320,by decide,by decide⟩ : ℚ) (⟨459647513,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6034_0_0v (by simp) n6034_0_0t7
private theorem n6034_0_0j8 : SpanFeatureComponent (atomOwner ⟨6034,by decide⟩) 129 (⟨217904763,335544320,by decide,by decide⟩ : ℚ) (⟨459647513,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6034_0_0v (by simp) n6034_0_0t8
private theorem n6034_0_0j9 : SpanFeatureComponent (atomOwner ⟨6034,by decide⟩) 129 (⟨217904763,335544320,by decide,by decide⟩ : ℚ) (⟨459647513,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6034_0_0v (by simp) n6034_0_0t9
private theorem n6034_0_0j4 : SpanFeatureComponent (atomOwner ⟨6034,by decide⟩) 129 (⟨217904763,335544320,by decide,by decide⟩ : ℚ) (⟨459647513,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6034_valid endpointValue6035_valid endpointPass6034_4
private theorem n6034_0_0j10 : SpanFeatureComponent (atomOwner ⟨6034,by decide⟩) 129 (⟨217904763,335544320,by decide,by decide⟩ : ℚ) (⟨459647513,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6034_valid endpointValue6035_valid endpointPass6034_10
theorem atomReplay6034 : Numerics.SpanFeatureBounds (atomOwner ⟨6034,by decide⟩) (atomSpan ⟨6034,by decide⟩) (atomLeft ⟨6034,by decide⟩) (atomRight ⟨6034,by decide⟩) := by
  have hs : atomSpan ⟨6034,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6034,by decide⟩ = (⟨217904763,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6034,by decide⟩ = (⟨459647513,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6034_0_0j0
  · exact n6034_0_0j1
  · exact n6034_0_0j2
  · exact n6034_0_0j3
  · exact n6034_0_0j4
  · exact n6034_0_0j5
  · exact n6034_0_0j6
  · exact n6034_0_0j7
  · exact n6034_0_0j8
  · exact n6034_0_0j9
  · exact n6034_0_0j10
private theorem n6035_0_0j0 : SpanFeatureComponent (atomOwner ⟨6035,by decide⟩) 129 (⟨459647513,707788800,by decide,by decide⟩ : ℚ) (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6035_0_0v (by simp) n6035_0_0t0
private theorem n6035_0_0j1 : SpanFeatureComponent (atomOwner ⟨6035,by decide⟩) 129 (⟨459647513,707788800,by decide,by decide⟩ : ℚ) (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6035_0_0v (by simp) n6035_0_0t1
private theorem n6035_0_0j2 : SpanFeatureComponent (atomOwner ⟨6035,by decide⟩) 129 (⟨459647513,707788800,by decide,by decide⟩ : ℚ) (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6035_0_0v (by simp) n6035_0_0t2
private theorem n6035_0_0j3 : SpanFeatureComponent (atomOwner ⟨6035,by decide⟩) 129 (⟨459647513,707788800,by decide,by decide⟩ : ℚ) (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6035_0_0v (by simp) n6035_0_0t3
private theorem n6035_0_0j5 : SpanFeatureComponent (atomOwner ⟨6035,by decide⟩) 129 (⟨459647513,707788800,by decide,by decide⟩ : ℚ) (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6035_0_0v (by simp) n6035_0_0t5
private theorem n6035_0_0j6 : SpanFeatureComponent (atomOwner ⟨6035,by decide⟩) 129 (⟨459647513,707788800,by decide,by decide⟩ : ℚ) (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6035_0_0v (fun _ => activeSpan129) n6035_0_0t6
private theorem n6035_0_0j7 : SpanFeatureComponent (atomOwner ⟨6035,by decide⟩) 129 (⟨459647513,707788800,by decide,by decide⟩ : ℚ) (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6035_0_0v (by simp) n6035_0_0t7
private theorem n6035_0_0j8 : SpanFeatureComponent (atomOwner ⟨6035,by decide⟩) 129 (⟨459647513,707788800,by decide,by decide⟩ : ℚ) (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6035_0_0v (by simp) n6035_0_0t8
private theorem n6035_0_0j9 : SpanFeatureComponent (atomOwner ⟨6035,by decide⟩) 129 (⟨459647513,707788800,by decide,by decide⟩ : ℚ) (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6035_0_0v (by simp) n6035_0_0t9
private theorem n6035_0_0j4 : SpanFeatureComponent (atomOwner ⟨6035,by decide⟩) 129 (⟨459647513,707788800,by decide,by decide⟩ : ℚ) (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6035_valid endpointValue6036_valid endpointPass6035_4
private theorem n6035_0_0j10 : SpanFeatureComponent (atomOwner ⟨6035,by decide⟩) 129 (⟨459647513,707788800,by decide,by decide⟩ : ℚ) (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6035_valid endpointValue6036_valid endpointPass6035_10
theorem atomReplay6035 : Numerics.SpanFeatureBounds (atomOwner ⟨6035,by decide⟩) (atomSpan ⟨6035,by decide⟩) (atomLeft ⟨6035,by decide⟩) (atomRight ⟨6035,by decide⟩) := by
  have hs : atomSpan ⟨6035,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6035,by decide⟩ = (⟨459647513,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6035,by decide⟩ = (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6035_0_0j0
  · exact n6035_0_0j1
  · exact n6035_0_0j2
  · exact n6035_0_0j3
  · exact n6035_0_0j4
  · exact n6035_0_0j5
  · exact n6035_0_0j6
  · exact n6035_0_0j7
  · exact n6035_0_0j8
  · exact n6035_0_0j9
  · exact n6035_0_0j10
private theorem n6036_0_0j0 : SpanFeatureComponent (atomOwner ⟨6036,by decide⟩) 129 (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) (⟨27238919,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6036_0_0v (by simp) n6036_0_0t0
private theorem n6036_0_0j1 : SpanFeatureComponent (atomOwner ⟨6036,by decide⟩) 129 (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) (⟨27238919,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6036_0_0v (by simp) n6036_0_0t1
private theorem n6036_0_0j2 : SpanFeatureComponent (atomOwner ⟨6036,by decide⟩) 129 (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) (⟨27238919,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6036_0_0v (by simp) n6036_0_0t2
private theorem n6036_0_0j3 : SpanFeatureComponent (atomOwner ⟨6036,by decide⟩) 129 (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) (⟨27238919,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6036_0_0v (by simp) n6036_0_0t3
private theorem n6036_0_0j5 : SpanFeatureComponent (atomOwner ⟨6036,by decide⟩) 129 (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) (⟨27238919,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6036_0_0v (by simp) n6036_0_0t5
private theorem n6036_0_0j6 : SpanFeatureComponent (atomOwner ⟨6036,by decide⟩) 129 (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) (⟨27238919,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6036_0_0v (fun _ => activeSpan129) n6036_0_0t6
private theorem n6036_0_0j7 : SpanFeatureComponent (atomOwner ⟨6036,by decide⟩) 129 (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) (⟨27238919,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6036_0_0v (by simp) n6036_0_0t7
private theorem n6036_0_0j8 : SpanFeatureComponent (atomOwner ⟨6036,by decide⟩) 129 (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) (⟨27238919,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6036_0_0v (by simp) n6036_0_0t8
private theorem n6036_0_0j9 : SpanFeatureComponent (atomOwner ⟨6036,by decide⟩) 129 (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) (⟨27238919,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6036_0_0v (by simp) n6036_0_0t9
private theorem n6036_0_0j4 : SpanFeatureComponent (atomOwner ⟨6036,by decide⟩) 129 (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) (⟨27238919,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6036_valid endpointValue6037_valid endpointPass6036_4
private theorem n6036_0_0j10 : SpanFeatureComponent (atomOwner ⟨6036,by decide⟩) 129 (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) (⟨27238919,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6036_valid endpointValue6037_valid endpointPass6036_10
theorem atomReplay6036 : Numerics.SpanFeatureBounds (atomOwner ⟨6036,by decide⟩) (atomSpan ⟨6036,by decide⟩) (atomLeft ⟨6036,by decide⟩) (atomRight ⟨6036,by decide⟩) := by
  have hs : atomSpan ⟨6036,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6036,by decide⟩ = (⟨29417737339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6036,by decide⟩ = (⟨27238919,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6036_0_0j0
  · exact n6036_0_0j1
  · exact n6036_0_0j2
  · exact n6036_0_0j3
  · exact n6036_0_0j4
  · exact n6036_0_0j5
  · exact n6036_0_0j6
  · exact n6036_0_0j7
  · exact n6036_0_0j8
  · exact n6036_0_0j9
  · exact n6036_0_0j10
private theorem n6037_0_0j0 : SpanFeatureComponent (atomOwner ⟨6037,by decide⟩) 129 (⟨27238919,41943040,by decide,by decide⟩ : ℚ) (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6037_0_0v (by simp) n6037_0_0t0
private theorem n6037_0_0j1 : SpanFeatureComponent (atomOwner ⟨6037,by decide⟩) 129 (⟨27238919,41943040,by decide,by decide⟩ : ℚ) (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6037_0_0v (by simp) n6037_0_0t1
private theorem n6037_0_0j2 : SpanFeatureComponent (atomOwner ⟨6037,by decide⟩) 129 (⟨27238919,41943040,by decide,by decide⟩ : ℚ) (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6037_0_0v (by simp) n6037_0_0t2
private theorem n6037_0_0j3 : SpanFeatureComponent (atomOwner ⟨6037,by decide⟩) 129 (⟨27238919,41943040,by decide,by decide⟩ : ℚ) (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6037_0_0v (by simp) n6037_0_0t3
private theorem n6037_0_0j5 : SpanFeatureComponent (atomOwner ⟨6037,by decide⟩) 129 (⟨27238919,41943040,by decide,by decide⟩ : ℚ) (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6037_0_0v (by simp) n6037_0_0t5
private theorem n6037_0_0j6 : SpanFeatureComponent (atomOwner ⟨6037,by decide⟩) 129 (⟨27238919,41943040,by decide,by decide⟩ : ℚ) (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6037_0_0v (fun _ => activeSpan129) n6037_0_0t6
private theorem n6037_0_0j7 : SpanFeatureComponent (atomOwner ⟨6037,by decide⟩) 129 (⟨27238919,41943040,by decide,by decide⟩ : ℚ) (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6037_0_0v (by simp) n6037_0_0t7
private theorem n6037_0_0j8 : SpanFeatureComponent (atomOwner ⟨6037,by decide⟩) 129 (⟨27238919,41943040,by decide,by decide⟩ : ℚ) (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6037_0_0v (by simp) n6037_0_0t8
private theorem n6037_0_0j9 : SpanFeatureComponent (atomOwner ⟨6037,by decide⟩) 129 (⟨27238919,41943040,by decide,by decide⟩ : ℚ) (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6037_0_0v (by simp) n6037_0_0t9
private theorem n6037_0_0j4 : SpanFeatureComponent (atomOwner ⟨6037,by decide⟩) 129 (⟨27238919,41943040,by decide,by decide⟩ : ℚ) (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6037_valid endpointValue6038_valid endpointPass6037_4
private theorem n6037_0_0j10 : SpanFeatureComponent (atomOwner ⟨6037,by decide⟩) 129 (⟨27238919,41943040,by decide,by decide⟩ : ℚ) (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6037_valid endpointValue6038_valid endpointPass6037_10
theorem atomReplay6037 : Numerics.SpanFeatureBounds (atomOwner ⟨6037,by decide⟩) (atomSpan ⟨6037,by decide⟩) (atomLeft ⟨6037,by decide⟩) (atomRight ⟨6037,by decide⟩) := by
  have hs : atomSpan ⟨6037,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6037,by decide⟩ = (⟨27238919,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6037,by decide⟩ = (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6037_0_0j0
  · exact n6037_0_0j1
  · exact n6037_0_0j2
  · exact n6037_0_0j3
  · exact n6037_0_0j4
  · exact n6037_0_0j5
  · exact n6037_0_0j6
  · exact n6037_0_0j7
  · exact n6037_0_0j8
  · exact n6037_0_0j9
  · exact n6037_0_0j10
private theorem n6038_0_0j0 : SpanFeatureComponent (atomOwner ⟨6038,by decide⟩) 129 (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) (⟨179557,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6038_0_0v (by simp) n6038_0_0t0
private theorem n6038_0_0j1 : SpanFeatureComponent (atomOwner ⟨6038,by decide⟩) 129 (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) (⟨179557,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6038_0_0v (by simp) n6038_0_0t1
private theorem n6038_0_0j2 : SpanFeatureComponent (atomOwner ⟨6038,by decide⟩) 129 (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) (⟨179557,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6038_0_0v (by simp) n6038_0_0t2
private theorem n6038_0_0j3 : SpanFeatureComponent (atomOwner ⟨6038,by decide⟩) 129 (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) (⟨179557,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6038_0_0v (by simp) n6038_0_0t3
private theorem n6038_0_0j5 : SpanFeatureComponent (atomOwner ⟨6038,by decide⟩) 129 (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) (⟨179557,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6038_0_0v (by simp) n6038_0_0t5
private theorem n6038_0_0j6 : SpanFeatureComponent (atomOwner ⟨6038,by decide⟩) 129 (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) (⟨179557,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6038_0_0v (fun _ => activeSpan129) n6038_0_0t6
private theorem n6038_0_0j7 : SpanFeatureComponent (atomOwner ⟨6038,by decide⟩) 129 (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) (⟨179557,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6038_0_0v (by simp) n6038_0_0t7
private theorem n6038_0_0j8 : SpanFeatureComponent (atomOwner ⟨6038,by decide⟩) 129 (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) (⟨179557,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6038_0_0v (by simp) n6038_0_0t8
private theorem n6038_0_0j9 : SpanFeatureComponent (atomOwner ⟨6038,by decide⟩) 129 (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) (⟨179557,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6038_0_0v (by simp) n6038_0_0t9
private theorem n6038_0_0j4 : SpanFeatureComponent (atomOwner ⟨6038,by decide⟩) 129 (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) (⟨179557,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6038_valid endpointValue6039_valid endpointPass6038_4
private theorem n6038_0_0j10 : SpanFeatureComponent (atomOwner ⟨6038,by decide⟩) 129 (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) (⟨179557,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6038_valid endpointValue6039_valid endpointPass6038_10
theorem atomReplay6038 : Numerics.SpanFeatureBounds (atomOwner ⟨6038,by decide⟩) (atomSpan ⟨6038,by decide⟩) (atomLeft ⟨6038,by decide⟩) (atomRight ⟨6038,by decide⟩) := by
  have hs : atomSpan ⟨6038,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6038,by decide⟩ = (⟨29418326369,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6038,by decide⟩ = (⟨179557,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6038_0_0j0
  · exact n6038_0_0j1
  · exact n6038_0_0j2
  · exact n6038_0_0j3
  · exact n6038_0_0j4
  · exact n6038_0_0j5
  · exact n6038_0_0j6
  · exact n6038_0_0j7
  · exact n6038_0_0j8
  · exact n6038_0_0j9
  · exact n6038_0_0j10
private theorem n6039_0_0j0 : SpanFeatureComponent (atomOwner ⟨6039,by decide⟩) 129 (⟨179557,276480,by decide,by decide⟩ : ℚ) (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6039_0_0v (by simp) n6039_0_0t0
private theorem n6039_0_0j1 : SpanFeatureComponent (atomOwner ⟨6039,by decide⟩) 129 (⟨179557,276480,by decide,by decide⟩ : ℚ) (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6039_0_0v (by simp) n6039_0_0t1
private theorem n6039_0_0j2 : SpanFeatureComponent (atomOwner ⟨6039,by decide⟩) 129 (⟨179557,276480,by decide,by decide⟩ : ℚ) (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6039_0_0v (by simp) n6039_0_0t2
private theorem n6039_0_0j3 : SpanFeatureComponent (atomOwner ⟨6039,by decide⟩) 129 (⟨179557,276480,by decide,by decide⟩ : ℚ) (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6039_0_0v (by simp) n6039_0_0t3
private theorem n6039_0_0j5 : SpanFeatureComponent (atomOwner ⟨6039,by decide⟩) 129 (⟨179557,276480,by decide,by decide⟩ : ℚ) (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6039_0_0v (by simp) n6039_0_0t5
private theorem n6039_0_0j6 : SpanFeatureComponent (atomOwner ⟨6039,by decide⟩) 129 (⟨179557,276480,by decide,by decide⟩ : ℚ) (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6039_0_0v (fun _ => activeSpan129) n6039_0_0t6
private theorem n6039_0_0j7 : SpanFeatureComponent (atomOwner ⟨6039,by decide⟩) 129 (⟨179557,276480,by decide,by decide⟩ : ℚ) (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6039_0_0v (by simp) n6039_0_0t7
private theorem n6039_0_0j8 : SpanFeatureComponent (atomOwner ⟨6039,by decide⟩) 129 (⟨179557,276480,by decide,by decide⟩ : ℚ) (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6039_0_0v (by simp) n6039_0_0t8
private theorem n6039_0_0j9 : SpanFeatureComponent (atomOwner ⟨6039,by decide⟩) 129 (⟨179557,276480,by decide,by decide⟩ : ℚ) (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6039_0_0v (by simp) n6039_0_0t9
private theorem n6039_0_0j4 : SpanFeatureComponent (atomOwner ⟨6039,by decide⟩) 129 (⟨179557,276480,by decide,by decide⟩ : ℚ) (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6039_valid endpointValue6040_valid endpointPass6039_4
private theorem n6039_0_0j10 : SpanFeatureComponent (atomOwner ⟨6039,by decide⟩) 129 (⟨179557,276480,by decide,by decide⟩ : ℚ) (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6039_valid endpointValue6040_valid endpointPass6039_10
theorem atomReplay6039 : Numerics.SpanFeatureBounds (atomOwner ⟨6039,by decide⟩) (atomSpan ⟨6039,by decide⟩) (atomLeft ⟨6039,by decide⟩) (atomRight ⟨6039,by decide⟩) := by
  have hs : atomSpan ⟨6039,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6039,by decide⟩ = (⟨179557,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6039,by decide⟩ = (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6039_0_0j0
  · exact n6039_0_0j1
  · exact n6039_0_0j2
  · exact n6039_0_0j3
  · exact n6039_0_0j4
  · exact n6039_0_0j5
  · exact n6039_0_0j6
  · exact n6039_0_0j7
  · exact n6039_0_0j8
  · exact n6039_0_0j9
  · exact n6039_0_0j10
private theorem n6040_0_0j0 : SpanFeatureComponent (atomOwner ⟨6040,by decide⟩) 129 (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6040_0_0v (by simp) n6040_0_0t0
private theorem n6040_0_0j1 : SpanFeatureComponent (atomOwner ⟨6040,by decide⟩) 129 (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6040_0_0v (by simp) n6040_0_0t1
private theorem n6040_0_0j2 : SpanFeatureComponent (atomOwner ⟨6040,by decide⟩) 129 (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6040_0_0v (by simp) n6040_0_0t2
private theorem n6040_0_0j3 : SpanFeatureComponent (atomOwner ⟨6040,by decide⟩) 129 (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6040_0_0v (by simp) n6040_0_0t3
private theorem n6040_0_0j5 : SpanFeatureComponent (atomOwner ⟨6040,by decide⟩) 129 (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6040_0_0v (by simp) n6040_0_0t5
private theorem n6040_0_0j6 : SpanFeatureComponent (atomOwner ⟨6040,by decide⟩) 129 (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6040_0_0v (fun _ => activeSpan129) n6040_0_0t6
private theorem n6040_0_0j7 : SpanFeatureComponent (atomOwner ⟨6040,by decide⟩) 129 (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6040_0_0v (by simp) n6040_0_0t7
private theorem n6040_0_0j8 : SpanFeatureComponent (atomOwner ⟨6040,by decide⟩) 129 (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6040_0_0v (by simp) n6040_0_0t8
private theorem n6040_0_0j9 : SpanFeatureComponent (atomOwner ⟨6040,by decide⟩) 129 (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6040_0_0v (by simp) n6040_0_0t9
private theorem n6040_0_0j4 : SpanFeatureComponent (atomOwner ⟨6040,by decide⟩) 129 (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6040_valid endpointValue6041_valid endpointPass6040_4
private theorem n6040_0_0j10 : SpanFeatureComponent (atomOwner ⟨6040,by decide⟩) 129 (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6040_valid endpointValue6041_valid endpointPass6040_10
theorem atomReplay6040 : Numerics.SpanFeatureBounds (atomOwner ⟨6040,by decide⟩) (atomSpan ⟨6040,by decide⟩) (atomLeft ⟨6040,by decide⟩) (atomRight ⟨6040,by decide⟩) := by
  have hs : atomSpan ⟨6040,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6040,by decide⟩ = (⟨1089589261,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6040,by decide⟩ = (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6040_0_0j0
  · exact n6040_0_0j1
  · exact n6040_0_0j2
  · exact n6040_0_0j3
  · exact n6040_0_0j4
  · exact n6040_0_0j5
  · exact n6040_0_0j6
  · exact n6040_0_0j7
  · exact n6040_0_0j8
  · exact n6040_0_0j9
  · exact n6040_0_0j10
private theorem n6041_0_0j0 : SpanFeatureComponent (atomOwner ⟨6041,by decide⟩) 129 (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6041_0_0v (by simp) n6041_0_0t0
private theorem n6041_0_0j1 : SpanFeatureComponent (atomOwner ⟨6041,by decide⟩) 129 (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6041_0_0v (by simp) n6041_0_0t1
private theorem n6041_0_0j2 : SpanFeatureComponent (atomOwner ⟨6041,by decide⟩) 129 (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6041_0_0v (by simp) n6041_0_0t2
private theorem n6041_0_0j3 : SpanFeatureComponent (atomOwner ⟨6041,by decide⟩) 129 (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6041_0_0v (by simp) n6041_0_0t3
private theorem n6041_0_0j5 : SpanFeatureComponent (atomOwner ⟨6041,by decide⟩) 129 (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6041_0_0v (by simp) n6041_0_0t5
private theorem n6041_0_0j6 : SpanFeatureComponent (atomOwner ⟨6041,by decide⟩) 129 (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6041_0_0v (fun _ => activeSpan129) n6041_0_0t6
private theorem n6041_0_0j7 : SpanFeatureComponent (atomOwner ⟨6041,by decide⟩) 129 (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6041_0_0v (by simp) n6041_0_0t7
private theorem n6041_0_0j8 : SpanFeatureComponent (atomOwner ⟨6041,by decide⟩) 129 (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6041_0_0v (by simp) n6041_0_0t8
private theorem n6041_0_0j9 : SpanFeatureComponent (atomOwner ⟨6041,by decide⟩) 129 (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6041_0_0v (by simp) n6041_0_0t9
private theorem n6041_0_0j4 : SpanFeatureComponent (atomOwner ⟨6041,by decide⟩) 129 (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6041_valid endpointValue6042_valid endpointPass6041_4
private theorem n6041_0_0j10 : SpanFeatureComponent (atomOwner ⟨6041,by decide⟩) 129 (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6041_valid endpointValue6042_valid endpointPass6041_10
theorem atomReplay6041 : Numerics.SpanFeatureBounds (atomOwner ⟨6041,by decide⟩) (atomSpan ⟨6041,by decide⟩) (atomLeft ⟨6041,by decide⟩) (atomRight ⟨6041,by decide⟩) := by
  have hs : atomSpan ⟨6041,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6041,by decide⟩ = (⟨3677399983,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6041,by decide⟩ = (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6041_0_0j0
  · exact n6041_0_0j1
  · exact n6041_0_0j2
  · exact n6041_0_0j3
  · exact n6041_0_0j4
  · exact n6041_0_0j5
  · exact n6041_0_0j6
  · exact n6041_0_0j7
  · exact n6041_0_0j8
  · exact n6041_0_0j9
  · exact n6041_0_0j10
private theorem n6042_0_0j0 : SpanFeatureComponent (atomOwner ⟨6042,by decide⟩) 129 (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) (⟨17025333,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6042_0_0v (by simp) n6042_0_0t0
private theorem n6042_0_0j1 : SpanFeatureComponent (atomOwner ⟨6042,by decide⟩) 129 (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) (⟨17025333,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6042_0_0v (by simp) n6042_0_0t1
private theorem n6042_0_0j2 : SpanFeatureComponent (atomOwner ⟨6042,by decide⟩) 129 (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) (⟨17025333,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6042_0_0v (by simp) n6042_0_0t2
private theorem n6042_0_0j3 : SpanFeatureComponent (atomOwner ⟨6042,by decide⟩) 129 (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) (⟨17025333,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6042_0_0v (by simp) n6042_0_0t3
private theorem n6042_0_0j5 : SpanFeatureComponent (atomOwner ⟨6042,by decide⟩) 129 (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) (⟨17025333,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6042_0_0v (by simp) n6042_0_0t5
private theorem n6042_0_0j6 : SpanFeatureComponent (atomOwner ⟨6042,by decide⟩) 129 (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) (⟨17025333,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6042_0_0v (fun _ => activeSpan129) n6042_0_0t6
private theorem n6042_0_0j7 : SpanFeatureComponent (atomOwner ⟨6042,by decide⟩) 129 (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) (⟨17025333,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6042_0_0v (by simp) n6042_0_0t7
private theorem n6042_0_0j8 : SpanFeatureComponent (atomOwner ⟨6042,by decide⟩) 129 (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) (⟨17025333,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6042_0_0v (by simp) n6042_0_0t8
private theorem n6042_0_0j9 : SpanFeatureComponent (atomOwner ⟨6042,by decide⟩) 129 (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) (⟨17025333,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6042_0_0v (by simp) n6042_0_0t9
private theorem n6042_0_0j4 : SpanFeatureComponent (atomOwner ⟨6042,by decide⟩) 129 (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) (⟨17025333,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6042_valid endpointValue6043_valid endpointPass6042_4
private theorem n6042_0_0j10 : SpanFeatureComponent (atomOwner ⟨6042,by decide⟩) 129 (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) (⟨17025333,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6042_valid endpointValue6043_valid endpointPass6042_10
theorem atomReplay6042 : Numerics.SpanFeatureBounds (atomOwner ⟨6042,by decide⟩) (atomSpan ⟨6042,by decide⟩) (atomLeft ⟨6042,by decide⟩) (atomRight ⟨6042,by decide⟩) := by
  have hs : atomSpan ⟨6042,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6042,by decide⟩ = (⟨1176779533,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6042,by decide⟩ = (⟨17025333,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6042_0_0j0
  · exact n6042_0_0j1
  · exact n6042_0_0j2
  · exact n6042_0_0j3
  · exact n6042_0_0j4
  · exact n6042_0_0j5
  · exact n6042_0_0j6
  · exact n6042_0_0j7
  · exact n6042_0_0j8
  · exact n6042_0_0j9
  · exact n6042_0_0j10
private theorem n6043_0_0j0 : SpanFeatureComponent (atomOwner ⟨6043,by decide⟩) 129 (⟨17025333,26214400,by decide,by decide⟩ : ℚ) (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6043_0_0v (by simp) n6043_0_0t0
private theorem n6043_0_0j1 : SpanFeatureComponent (atomOwner ⟨6043,by decide⟩) 129 (⟨17025333,26214400,by decide,by decide⟩ : ℚ) (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6043_0_0v (by simp) n6043_0_0t1
private theorem n6043_0_0j2 : SpanFeatureComponent (atomOwner ⟨6043,by decide⟩) 129 (⟨17025333,26214400,by decide,by decide⟩ : ℚ) (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6043_0_0v (by simp) n6043_0_0t2
private theorem n6043_0_0j3 : SpanFeatureComponent (atomOwner ⟨6043,by decide⟩) 129 (⟨17025333,26214400,by decide,by decide⟩ : ℚ) (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6043_0_0v (by simp) n6043_0_0t3
private theorem n6043_0_0j5 : SpanFeatureComponent (atomOwner ⟨6043,by decide⟩) 129 (⟨17025333,26214400,by decide,by decide⟩ : ℚ) (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6043_0_0v (by simp) n6043_0_0t5
private theorem n6043_0_0j6 : SpanFeatureComponent (atomOwner ⟨6043,by decide⟩) 129 (⟨17025333,26214400,by decide,by decide⟩ : ℚ) (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6043_0_0v (fun _ => activeSpan129) n6043_0_0t6
private theorem n6043_0_0j7 : SpanFeatureComponent (atomOwner ⟨6043,by decide⟩) 129 (⟨17025333,26214400,by decide,by decide⟩ : ℚ) (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6043_0_0v (by simp) n6043_0_0t7
private theorem n6043_0_0j8 : SpanFeatureComponent (atomOwner ⟨6043,by decide⟩) 129 (⟨17025333,26214400,by decide,by decide⟩ : ℚ) (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6043_0_0v (by simp) n6043_0_0t8
private theorem n6043_0_0j9 : SpanFeatureComponent (atomOwner ⟨6043,by decide⟩) 129 (⟨17025333,26214400,by decide,by decide⟩ : ℚ) (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6043_0_0v (by simp) n6043_0_0t9
private theorem n6043_0_0j4 : SpanFeatureComponent (atomOwner ⟨6043,by decide⟩) 129 (⟨17025333,26214400,by decide,by decide⟩ : ℚ) (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6043_valid endpointValue6044_valid endpointPass6043_4
private theorem n6043_0_0j10 : SpanFeatureComponent (atomOwner ⟨6043,by decide⟩) 129 (⟨17025333,26214400,by decide,by decide⟩ : ℚ) (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6043_valid endpointValue6044_valid endpointPass6043_10
theorem atomReplay6043 : Numerics.SpanFeatureBounds (atomOwner ⟨6043,by decide⟩) (atomSpan ⟨6043,by decide⟩) (atomLeft ⟨6043,by decide⟩) (atomRight ⟨6043,by decide⟩) := by
  have hs : atomSpan ⟨6043,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6043,by decide⟩ = (⟨17025333,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6043,by decide⟩ = (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6043_0_0j0
  · exact n6043_0_0j1
  · exact n6043_0_0j2
  · exact n6043_0_0j3
  · exact n6043_0_0j4
  · exact n6043_0_0j5
  · exact n6043_0_0j6
  · exact n6043_0_0j7
  · exact n6043_0_0j8
  · exact n6043_0_0j9
  · exact n6043_0_0j10
private theorem n6044_0_0j0 : SpanFeatureComponent (atomOwner ⟨6044,by decide⟩) 129 (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6044_0_0v (by simp) n6044_0_0t0
private theorem n6044_0_0j1 : SpanFeatureComponent (atomOwner ⟨6044,by decide⟩) 129 (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6044_0_0v (by simp) n6044_0_0t1
private theorem n6044_0_0j2 : SpanFeatureComponent (atomOwner ⟨6044,by decide⟩) 129 (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6044_0_0v (by simp) n6044_0_0t2
private theorem n6044_0_0j3 : SpanFeatureComponent (atomOwner ⟨6044,by decide⟩) 129 (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6044_0_0v (by simp) n6044_0_0t3
private theorem n6044_0_0j5 : SpanFeatureComponent (atomOwner ⟨6044,by decide⟩) 129 (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6044_0_0v (by simp) n6044_0_0t5
private theorem n6044_0_0j6 : SpanFeatureComponent (atomOwner ⟨6044,by decide⟩) 129 (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6044_0_0v (fun _ => activeSpan129) n6044_0_0t6
private theorem n6044_0_0j7 : SpanFeatureComponent (atomOwner ⟨6044,by decide⟩) 129 (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6044_0_0v (by simp) n6044_0_0t7
private theorem n6044_0_0j8 : SpanFeatureComponent (atomOwner ⟨6044,by decide⟩) 129 (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6044_0_0v (by simp) n6044_0_0t8
private theorem n6044_0_0j9 : SpanFeatureComponent (atomOwner ⟨6044,by decide⟩) 129 (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6044_0_0v (by simp) n6044_0_0t9
private theorem n6044_0_0j4 : SpanFeatureComponent (atomOwner ⟨6044,by decide⟩) 129 (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6044_valid endpointValue6045_valid endpointPass6044_4
private theorem n6044_0_0j10 : SpanFeatureComponent (atomOwner ⟨6044,by decide⟩) 129 (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6044_valid endpointValue6045_valid endpointPass6044_10
theorem atomReplay6044 : Numerics.SpanFeatureBounds (atomOwner ⟨6044,by decide⟩) (atomSpan ⟨6044,by decide⟩) (atomLeft ⟨6044,by decide⟩) (atomRight ⟨6044,by decide⟩) := by
  have hs : atomSpan ⟨6044,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6044,by decide⟩ = (⟨5884012231,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6044,by decide⟩ = (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6044_0_0j0
  · exact n6044_0_0j1
  · exact n6044_0_0j2
  · exact n6044_0_0j3
  · exact n6044_0_0j4
  · exact n6044_0_0j5
  · exact n6044_0_0j6
  · exact n6044_0_0j7
  · exact n6044_0_0j8
  · exact n6044_0_0j9
  · exact n6044_0_0j10
private theorem n6045_0_0j0 : SpanFeatureComponent (atomOwner ⟨6045,by decide⟩) 129 (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6045_0_0v (by simp) n6045_0_0t0
private theorem n6045_0_0j1 : SpanFeatureComponent (atomOwner ⟨6045,by decide⟩) 129 (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6045_0_0v (by simp) n6045_0_0t1
private theorem n6045_0_0j2 : SpanFeatureComponent (atomOwner ⟨6045,by decide⟩) 129 (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6045_0_0v (by simp) n6045_0_0t2
private theorem n6045_0_0j3 : SpanFeatureComponent (atomOwner ⟨6045,by decide⟩) 129 (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6045_0_0v (by simp) n6045_0_0t3
private theorem n6045_0_0j5 : SpanFeatureComponent (atomOwner ⟨6045,by decide⟩) 129 (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6045_0_0v (by simp) n6045_0_0t5
private theorem n6045_0_0j6 : SpanFeatureComponent (atomOwner ⟨6045,by decide⟩) 129 (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6045_0_0v (fun _ => activeSpan129) n6045_0_0t6
private theorem n6045_0_0j7 : SpanFeatureComponent (atomOwner ⟨6045,by decide⟩) 129 (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6045_0_0v (by simp) n6045_0_0t7
private theorem n6045_0_0j8 : SpanFeatureComponent (atomOwner ⟨6045,by decide⟩) 129 (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6045_0_0v (by simp) n6045_0_0t8
private theorem n6045_0_0j9 : SpanFeatureComponent (atomOwner ⟨6045,by decide⟩) 129 (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6045_0_0v (by simp) n6045_0_0t9
private theorem n6045_0_0j4 : SpanFeatureComponent (atomOwner ⟨6045,by decide⟩) 129 (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6045_valid endpointValue6046_valid endpointPass6045_4
private theorem n6045_0_0j10 : SpanFeatureComponent (atomOwner ⟨6045,by decide⟩) 129 (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6045_valid endpointValue6046_valid endpointPass6045_10
theorem atomReplay6045 : Numerics.SpanFeatureBounds (atomOwner ⟨6045,by decide⟩) (atomSpan ⟨6045,by decide⟩) (atomLeft ⟨6045,by decide⟩) (atomRight ⟨6045,by decide⟩) := by
  have hs : atomSpan ⟨6045,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6045,by decide⟩ = (⟨3677543189,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6045,by decide⟩ = (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6045_0_0j0
  · exact n6045_0_0j1
  · exact n6045_0_0j2
  · exact n6045_0_0j3
  · exact n6045_0_0j4
  · exact n6045_0_0j5
  · exact n6045_0_0j6
  · exact n6045_0_0j7
  · exact n6045_0_0j8
  · exact n6045_0_0j9
  · exact n6045_0_0j10
private theorem n6046_0_0j0 : SpanFeatureComponent (atomOwner ⟨6046,by decide⟩) 129 (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) (⟨11492543,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6046_0_0v (by simp) n6046_0_0t0
private theorem n6046_0_0j1 : SpanFeatureComponent (atomOwner ⟨6046,by decide⟩) 129 (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) (⟨11492543,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6046_0_0v (by simp) n6046_0_0t1
private theorem n6046_0_0j2 : SpanFeatureComponent (atomOwner ⟨6046,by decide⟩) 129 (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) (⟨11492543,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6046_0_0v (by simp) n6046_0_0t2
private theorem n6046_0_0j3 : SpanFeatureComponent (atomOwner ⟨6046,by decide⟩) 129 (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) (⟨11492543,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6046_0_0v (by simp) n6046_0_0t3
private theorem n6046_0_0j5 : SpanFeatureComponent (atomOwner ⟨6046,by decide⟩) 129 (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) (⟨11492543,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6046_0_0v (by simp) n6046_0_0t5
private theorem n6046_0_0j6 : SpanFeatureComponent (atomOwner ⟨6046,by decide⟩) 129 (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) (⟨11492543,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6046_0_0v (fun _ => activeSpan129) n6046_0_0t6
private theorem n6046_0_0j7 : SpanFeatureComponent (atomOwner ⟨6046,by decide⟩) 129 (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) (⟨11492543,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6046_0_0v (by simp) n6046_0_0t7
private theorem n6046_0_0j8 : SpanFeatureComponent (atomOwner ⟨6046,by decide⟩) 129 (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) (⟨11492543,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6046_0_0v (by simp) n6046_0_0t8
private theorem n6046_0_0j9 : SpanFeatureComponent (atomOwner ⟨6046,by decide⟩) 129 (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) (⟨11492543,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6046_0_0v (by simp) n6046_0_0t9
private theorem n6046_0_0j4 : SpanFeatureComponent (atomOwner ⟨6046,by decide⟩) 129 (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) (⟨11492543,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6046_valid endpointValue6047_valid endpointPass6046_4
private theorem n6046_0_0j10 : SpanFeatureComponent (atomOwner ⟨6046,by decide⟩) 129 (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) (⟨11492543,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6046_valid endpointValue6047_valid endpointPass6046_10
theorem atomReplay6046 : Numerics.SpanFeatureBounds (atomOwner ⟨6046,by decide⟩) (atomSpan ⟨6046,by decide⟩) (atomLeft ⟨6046,by decide⟩) (atomRight ⟨6046,by decide⟩) := by
  have hs : atomSpan ⟨6046,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6046,by decide⟩ = (⟨1089652907,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6046,by decide⟩ = (⟨11492543,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6046_0_0j0
  · exact n6046_0_0j1
  · exact n6046_0_0j2
  · exact n6046_0_0j3
  · exact n6046_0_0j4
  · exact n6046_0_0j5
  · exact n6046_0_0j6
  · exact n6046_0_0j7
  · exact n6046_0_0j8
  · exact n6046_0_0j9
  · exact n6046_0_0j10
private theorem n6047_0_0j0 : SpanFeatureComponent (atomOwner ⟨6047,by decide⟩) 129 (⟨11492543,17694720,by decide,by decide⟩ : ℚ) (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6047_0_0v (by simp) n6047_0_0t0
private theorem n6047_0_0j1 : SpanFeatureComponent (atomOwner ⟨6047,by decide⟩) 129 (⟨11492543,17694720,by decide,by decide⟩ : ℚ) (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6047_0_0v (by simp) n6047_0_0t1
private theorem n6047_0_0j2 : SpanFeatureComponent (atomOwner ⟨6047,by decide⟩) 129 (⟨11492543,17694720,by decide,by decide⟩ : ℚ) (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6047_0_0v (by simp) n6047_0_0t2
private theorem n6047_0_0j3 : SpanFeatureComponent (atomOwner ⟨6047,by decide⟩) 129 (⟨11492543,17694720,by decide,by decide⟩ : ℚ) (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6047_0_0v (by simp) n6047_0_0t3
private theorem n6047_0_0j5 : SpanFeatureComponent (atomOwner ⟨6047,by decide⟩) 129 (⟨11492543,17694720,by decide,by decide⟩ : ℚ) (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6047_0_0v (by simp) n6047_0_0t5
private theorem n6047_0_0j6 : SpanFeatureComponent (atomOwner ⟨6047,by decide⟩) 129 (⟨11492543,17694720,by decide,by decide⟩ : ℚ) (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6047_0_0v (fun _ => activeSpan129) n6047_0_0t6
private theorem n6047_0_0j7 : SpanFeatureComponent (atomOwner ⟨6047,by decide⟩) 129 (⟨11492543,17694720,by decide,by decide⟩ : ℚ) (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6047_0_0v (by simp) n6047_0_0t7
private theorem n6047_0_0j8 : SpanFeatureComponent (atomOwner ⟨6047,by decide⟩) 129 (⟨11492543,17694720,by decide,by decide⟩ : ℚ) (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6047_0_0v (by simp) n6047_0_0t8
private theorem n6047_0_0j9 : SpanFeatureComponent (atomOwner ⟨6047,by decide⟩) 129 (⟨11492543,17694720,by decide,by decide⟩ : ℚ) (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6047_0_0v (by simp) n6047_0_0t9
private theorem n6047_0_0j4 : SpanFeatureComponent (atomOwner ⟨6047,by decide⟩) 129 (⟨11492543,17694720,by decide,by decide⟩ : ℚ) (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6047_valid endpointValue6048_valid endpointPass6047_4
private theorem n6047_0_0j10 : SpanFeatureComponent (atomOwner ⟨6047,by decide⟩) 129 (⟨11492543,17694720,by decide,by decide⟩ : ℚ) (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6047_valid endpointValue6048_valid endpointPass6047_10
theorem atomReplay6047 : Numerics.SpanFeatureBounds (atomOwner ⟨6047,by decide⟩) (atomSpan ⟨6047,by decide⟩) (atomLeft ⟨6047,by decide⟩) (atomRight ⟨6047,by decide⟩) := by
  have hs : atomSpan ⟨6047,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6047,by decide⟩ = (⟨11492543,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6047,by decide⟩ = (⟨29421190279,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6047_0_0j0
  · exact n6047_0_0j1
  · exact n6047_0_0j2
  · exact n6047_0_0j3
  · exact n6047_0_0j4
  · exact n6047_0_0j5
  · exact n6047_0_0j6
  · exact n6047_0_0j7
  · exact n6047_0_0j8
  · exact n6047_0_0j9
  · exact n6047_0_0j10

theorem replayPart188 : CoversIndices AtomReplayed 6016 6048 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6016 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6016
  · intro h
    exact atomReplay6017
  · intro h
    exact atomReplay6018
  · intro h
    exact atomReplay6019
  · intro h
    exact atomReplay6020
  · intro h
    exact atomReplay6021
  · intro h
    exact atomReplay6022
  · intro h
    exact atomReplay6023
  · intro h
    exact atomReplay6024
  · intro h
    exact atomReplay6025
  · intro h
    exact atomReplay6026
  · intro h
    exact atomReplay6027
  · intro h
    exact atomReplay6028
  · intro h
    exact atomReplay6029
  · intro h
    exact atomReplay6030
  · intro h
    exact atomReplay6031
  · intro h
    exact atomReplay6032
  · intro h
    exact atomReplay6033
  · intro h
    exact atomReplay6034
  · intro h
    exact atomReplay6035
  · intro h
    exact atomReplay6036
  · intro h
    exact atomReplay6037
  · intro h
    exact atomReplay6038
  · intro h
    exact atomReplay6039
  · intro h
    exact atomReplay6040
  · intro h
    exact atomReplay6041
  · intro h
    exact atomReplay6042
  · intro h
    exact atomReplay6043
  · intro h
    exact atomReplay6044
  · intro h
    exact atomReplay6045
  · intro h
    exact atomReplay6046
  · intro h
    exact atomReplay6047
end Frankl.CertificateFeature
