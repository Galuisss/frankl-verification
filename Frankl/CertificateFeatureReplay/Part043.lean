import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part043
import Frankl.CertificateFeatureReplay.Part041
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part015
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part046
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1376_0_0j0 : SpanFeatureComponent (atomOwner ⟨1376,by decide⟩) 120 (⟨6671683,11059200,by decide,by decide⟩ : ℚ) (⟨6179,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1376_0_0v (by simp) n1376_0_0t0
private theorem n1376_0_0j1 : SpanFeatureComponent (atomOwner ⟨1376,by decide⟩) 120 (⟨6671683,11059200,by decide,by decide⟩ : ℚ) (⟨6179,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1376_0_0v (by simp) n1376_0_0t1
private theorem n1376_0_0j2 : SpanFeatureComponent (atomOwner ⟨1376,by decide⟩) 120 (⟨6671683,11059200,by decide,by decide⟩ : ℚ) (⟨6179,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1376_0_0v (by simp) n1376_0_0t2
private theorem n1376_0_0j3 : SpanFeatureComponent (atomOwner ⟨1376,by decide⟩) 120 (⟨6671683,11059200,by decide,by decide⟩ : ℚ) (⟨6179,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1376_0_0v (by simp) n1376_0_0t3
private theorem n1376_0_0j5 : SpanFeatureComponent (atomOwner ⟨1376,by decide⟩) 120 (⟨6671683,11059200,by decide,by decide⟩ : ℚ) (⟨6179,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1376_0_0v (by simp) n1376_0_0t5
private theorem n1376_0_0j6 : SpanFeatureComponent (atomOwner ⟨1376,by decide⟩) 120 (⟨6671683,11059200,by decide,by decide⟩ : ℚ) (⟨6179,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1376_0_0v (fun _ => activeSpan120) n1376_0_0t6
private theorem n1376_0_0j7 : SpanFeatureComponent (atomOwner ⟨1376,by decide⟩) 120 (⟨6671683,11059200,by decide,by decide⟩ : ℚ) (⟨6179,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1376_0_0v (by simp) n1376_0_0t7
private theorem n1376_0_0j8 : SpanFeatureComponent (atomOwner ⟨1376,by decide⟩) 120 (⟨6671683,11059200,by decide,by decide⟩ : ℚ) (⟨6179,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1376_0_0v (by simp) n1376_0_0t8
private theorem n1376_0_0j9 : SpanFeatureComponent (atomOwner ⟨1376,by decide⟩) 120 (⟨6671683,11059200,by decide,by decide⟩ : ℚ) (⟨6179,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1376_0_0v (by simp) n1376_0_0t9
private theorem n1376_0_0j4 : SpanFeatureComponent (atomOwner ⟨1376,by decide⟩) 120 (⟨6671683,11059200,by decide,by decide⟩ : ℚ) (⟨6179,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1376_valid endpointValue1377_valid endpointPass1376_4
private theorem n1376_0_0j10 : SpanFeatureComponent (atomOwner ⟨1376,by decide⟩) 120 (⟨6671683,11059200,by decide,by decide⟩ : ℚ) (⟨6179,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1376_valid endpointValue1377_valid endpointPass1376_10
theorem atomReplay1376 : Numerics.SpanFeatureBounds (atomOwner ⟨1376,by decide⟩) (atomSpan ⟨1376,by decide⟩) (atomLeft ⟨1376,by decide⟩) (atomRight ⟨1376,by decide⟩) := by
  have hs : atomSpan ⟨1376,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1376,by decide⟩ = (⟨6671683,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1376,by decide⟩ = (⟨6179,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1376_0_0j0
  · exact n1376_0_0j1
  · exact n1376_0_0j2
  · exact n1376_0_0j3
  · exact n1376_0_0j4
  · exact n1376_0_0j5
  · exact n1376_0_0j6
  · exact n1376_0_0j7
  · exact n1376_0_0j8
  · exact n1376_0_0j9
  · exact n1376_0_0j10
private theorem n1377_0_0j0 : SpanFeatureComponent (atomOwner ⟨1377,by decide⟩) 120 (⟨6179,10240,by decide,by decide⟩ : ℚ) (⟨6674921,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1377_0_0v (by simp) n1377_0_0t0
private theorem n1377_0_0j1 : SpanFeatureComponent (atomOwner ⟨1377,by decide⟩) 120 (⟨6179,10240,by decide,by decide⟩ : ℚ) (⟨6674921,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1377_0_0v (by simp) n1377_0_0t1
private theorem n1377_0_0j2 : SpanFeatureComponent (atomOwner ⟨1377,by decide⟩) 120 (⟨6179,10240,by decide,by decide⟩ : ℚ) (⟨6674921,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1377_0_0v (by simp) n1377_0_0t2
private theorem n1377_0_0j3 : SpanFeatureComponent (atomOwner ⟨1377,by decide⟩) 120 (⟨6179,10240,by decide,by decide⟩ : ℚ) (⟨6674921,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1377_0_0v (by simp) n1377_0_0t3
private theorem n1377_0_0j5 : SpanFeatureComponent (atomOwner ⟨1377,by decide⟩) 120 (⟨6179,10240,by decide,by decide⟩ : ℚ) (⟨6674921,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1377_0_0v (by simp) n1377_0_0t5
private theorem n1377_0_0j6 : SpanFeatureComponent (atomOwner ⟨1377,by decide⟩) 120 (⟨6179,10240,by decide,by decide⟩ : ℚ) (⟨6674921,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1377_0_0v (fun _ => activeSpan120) n1377_0_0t6
private theorem n1377_0_0j7 : SpanFeatureComponent (atomOwner ⟨1377,by decide⟩) 120 (⟨6179,10240,by decide,by decide⟩ : ℚ) (⟨6674921,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1377_0_0v (by simp) n1377_0_0t7
private theorem n1377_0_0j8 : SpanFeatureComponent (atomOwner ⟨1377,by decide⟩) 120 (⟨6179,10240,by decide,by decide⟩ : ℚ) (⟨6674921,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1377_0_0v (by simp) n1377_0_0t8
private theorem n1377_0_0j9 : SpanFeatureComponent (atomOwner ⟨1377,by decide⟩) 120 (⟨6179,10240,by decide,by decide⟩ : ℚ) (⟨6674921,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1377_0_0v (by simp) n1377_0_0t9
private theorem n1377_0_0j4 : SpanFeatureComponent (atomOwner ⟨1377,by decide⟩) 120 (⟨6179,10240,by decide,by decide⟩ : ℚ) (⟨6674921,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1377_valid endpointValue1378_valid endpointPass1377_4
private theorem n1377_0_0j10 : SpanFeatureComponent (atomOwner ⟨1377,by decide⟩) 120 (⟨6179,10240,by decide,by decide⟩ : ℚ) (⟨6674921,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1377_valid endpointValue1378_valid endpointPass1377_10
theorem atomReplay1377 : Numerics.SpanFeatureBounds (atomOwner ⟨1377,by decide⟩) (atomSpan ⟨1377,by decide⟩) (atomLeft ⟨1377,by decide⟩) (atomRight ⟨1377,by decide⟩) := by
  have hs : atomSpan ⟨1377,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1377,by decide⟩ = (⟨6179,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1377,by decide⟩ = (⟨6674921,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1377_0_0j0
  · exact n1377_0_0j1
  · exact n1377_0_0j2
  · exact n1377_0_0j3
  · exact n1377_0_0j4
  · exact n1377_0_0j5
  · exact n1377_0_0j6
  · exact n1377_0_0j7
  · exact n1377_0_0j8
  · exact n1377_0_0j9
  · exact n1377_0_0j10
private theorem n1378_0_0j0 : SpanFeatureComponent (atomOwner ⟨1378,by decide⟩) 120 (⟨6674921,11059200,by decide,by decide⟩ : ℚ) (⟨163,270,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1378_0_0v (by simp) n1378_0_0t0
private theorem n1378_0_0j1 : SpanFeatureComponent (atomOwner ⟨1378,by decide⟩) 120 (⟨6674921,11059200,by decide,by decide⟩ : ℚ) (⟨163,270,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1378_0_0v (by simp) n1378_0_0t1
private theorem n1378_0_0j2 : SpanFeatureComponent (atomOwner ⟨1378,by decide⟩) 120 (⟨6674921,11059200,by decide,by decide⟩ : ℚ) (⟨163,270,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1378_0_0v (by simp) n1378_0_0t2
private theorem n1378_0_0j3 : SpanFeatureComponent (atomOwner ⟨1378,by decide⟩) 120 (⟨6674921,11059200,by decide,by decide⟩ : ℚ) (⟨163,270,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1378_0_0v (by simp) n1378_0_0t3
private theorem n1378_0_0j5 : SpanFeatureComponent (atomOwner ⟨1378,by decide⟩) 120 (⟨6674921,11059200,by decide,by decide⟩ : ℚ) (⟨163,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1378_0_0v (by simp) n1378_0_0t5
private theorem n1378_0_0j6 : SpanFeatureComponent (atomOwner ⟨1378,by decide⟩) 120 (⟨6674921,11059200,by decide,by decide⟩ : ℚ) (⟨163,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1378_0_0v (fun _ => activeSpan120) n1378_0_0t6
private theorem n1378_0_0j7 : SpanFeatureComponent (atomOwner ⟨1378,by decide⟩) 120 (⟨6674921,11059200,by decide,by decide⟩ : ℚ) (⟨163,270,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1378_0_0v (by simp) n1378_0_0t7
private theorem n1378_0_0j8 : SpanFeatureComponent (atomOwner ⟨1378,by decide⟩) 120 (⟨6674921,11059200,by decide,by decide⟩ : ℚ) (⟨163,270,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1378_0_0v (by simp) n1378_0_0t8
private theorem n1378_0_0j9 : SpanFeatureComponent (atomOwner ⟨1378,by decide⟩) 120 (⟨6674921,11059200,by decide,by decide⟩ : ℚ) (⟨163,270,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1378_0_0v (by simp) n1378_0_0t9
private theorem n1378_0_0j4 : SpanFeatureComponent (atomOwner ⟨1378,by decide⟩) 120 (⟨6674921,11059200,by decide,by decide⟩ : ℚ) (⟨163,270,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1378_valid endpointValue1379_valid endpointPass1378_4
private theorem n1378_0_0j10 : SpanFeatureComponent (atomOwner ⟨1378,by decide⟩) 120 (⟨6674921,11059200,by decide,by decide⟩ : ℚ) (⟨163,270,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1378_valid endpointValue1379_valid endpointPass1378_10
theorem atomReplay1378 : Numerics.SpanFeatureBounds (atomOwner ⟨1378,by decide⟩) (atomSpan ⟨1378,by decide⟩) (atomLeft ⟨1378,by decide⟩) (atomRight ⟨1378,by decide⟩) := by
  have hs : atomSpan ⟨1378,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1378,by decide⟩ = (⟨6674921,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1378,by decide⟩ = (⟨163,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1378_0_0j0
  · exact n1378_0_0j1
  · exact n1378_0_0j2
  · exact n1378_0_0j3
  · exact n1378_0_0j4
  · exact n1378_0_0j5
  · exact n1378_0_0j6
  · exact n1378_0_0j7
  · exact n1378_0_0j8
  · exact n1378_0_0j9
  · exact n1378_0_0j10
private theorem n1379_0_0j0 : SpanFeatureComponent (atomOwner ⟨1379,by decide⟩) 120 (⟨163,270,by decide,by decide⟩ : ℚ) (⟨247333,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1379_0_0v (by simp) n1379_0_0t0
private theorem n1379_0_0j1 : SpanFeatureComponent (atomOwner ⟨1379,by decide⟩) 120 (⟨163,270,by decide,by decide⟩ : ℚ) (⟨247333,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1379_0_0v (by simp) n1379_0_0t1
private theorem n1379_0_0j2 : SpanFeatureComponent (atomOwner ⟨1379,by decide⟩) 120 (⟨163,270,by decide,by decide⟩ : ℚ) (⟨247333,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1379_0_0v (by simp) n1379_0_0t2
private theorem n1379_0_0j3 : SpanFeatureComponent (atomOwner ⟨1379,by decide⟩) 120 (⟨163,270,by decide,by decide⟩ : ℚ) (⟨247333,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1379_0_0v (by simp) n1379_0_0t3
private theorem n1379_0_0j5 : SpanFeatureComponent (atomOwner ⟨1379,by decide⟩) 120 (⟨163,270,by decide,by decide⟩ : ℚ) (⟨247333,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1379_0_0v (by simp) n1379_0_0t5
private theorem n1379_0_0j6 : SpanFeatureComponent (atomOwner ⟨1379,by decide⟩) 120 (⟨163,270,by decide,by decide⟩ : ℚ) (⟨247333,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1379_0_0v (fun _ => activeSpan120) n1379_0_0t6
private theorem n1379_0_0j7 : SpanFeatureComponent (atomOwner ⟨1379,by decide⟩) 120 (⟨163,270,by decide,by decide⟩ : ℚ) (⟨247333,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1379_0_0v (by simp) n1379_0_0t7
private theorem n1379_0_0j8 : SpanFeatureComponent (atomOwner ⟨1379,by decide⟩) 120 (⟨163,270,by decide,by decide⟩ : ℚ) (⟨247333,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1379_0_0v (by simp) n1379_0_0t8
private theorem n1379_0_0j9 : SpanFeatureComponent (atomOwner ⟨1379,by decide⟩) 120 (⟨163,270,by decide,by decide⟩ : ℚ) (⟨247333,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1379_0_0v (by simp) n1379_0_0t9
private theorem n1379_0_0j4 : SpanFeatureComponent (atomOwner ⟨1379,by decide⟩) 120 (⟨163,270,by decide,by decide⟩ : ℚ) (⟨247333,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1379_valid endpointValue1380_valid endpointPass1379_4
private theorem n1379_0_0j10 : SpanFeatureComponent (atomOwner ⟨1379,by decide⟩) 120 (⟨163,270,by decide,by decide⟩ : ℚ) (⟨247333,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1379_valid endpointValue1380_valid endpointPass1379_10
theorem atomReplay1379 : Numerics.SpanFeatureBounds (atomOwner ⟨1379,by decide⟩) (atomSpan ⟨1379,by decide⟩) (atomLeft ⟨1379,by decide⟩) (atomRight ⟨1379,by decide⟩) := by
  have hs : atomSpan ⟨1379,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1379,by decide⟩ = (⟨163,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1379,by decide⟩ = (⟨247333,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1379_0_0j0
  · exact n1379_0_0j1
  · exact n1379_0_0j2
  · exact n1379_0_0j3
  · exact n1379_0_0j4
  · exact n1379_0_0j5
  · exact n1379_0_0j6
  · exact n1379_0_0j7
  · exact n1379_0_0j8
  · exact n1379_0_0j9
  · exact n1379_0_0j10
private theorem n1380_0_0j0 : SpanFeatureComponent (atomOwner ⟨1380,by decide⟩) 120 (⟨247333,409600,by decide,by decide⟩ : ℚ) (⟨834931,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1380_0_0v (by simp) n1380_0_0t0
private theorem n1380_0_0j1 : SpanFeatureComponent (atomOwner ⟨1380,by decide⟩) 120 (⟨247333,409600,by decide,by decide⟩ : ℚ) (⟨834931,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1380_0_0v (by simp) n1380_0_0t1
private theorem n1380_0_0j2 : SpanFeatureComponent (atomOwner ⟨1380,by decide⟩) 120 (⟨247333,409600,by decide,by decide⟩ : ℚ) (⟨834931,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1380_0_0v (by simp) n1380_0_0t2
private theorem n1380_0_0j3 : SpanFeatureComponent (atomOwner ⟨1380,by decide⟩) 120 (⟨247333,409600,by decide,by decide⟩ : ℚ) (⟨834931,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1380_0_0v (by simp) n1380_0_0t3
private theorem n1380_0_0j5 : SpanFeatureComponent (atomOwner ⟨1380,by decide⟩) 120 (⟨247333,409600,by decide,by decide⟩ : ℚ) (⟨834931,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1380_0_0v (by simp) n1380_0_0t5
private theorem n1380_0_0j6 : SpanFeatureComponent (atomOwner ⟨1380,by decide⟩) 120 (⟨247333,409600,by decide,by decide⟩ : ℚ) (⟨834931,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1380_0_0v (fun _ => activeSpan120) n1380_0_0t6
private theorem n1380_0_0j7 : SpanFeatureComponent (atomOwner ⟨1380,by decide⟩) 120 (⟨247333,409600,by decide,by decide⟩ : ℚ) (⟨834931,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1380_0_0v (by simp) n1380_0_0t7
private theorem n1380_0_0j8 : SpanFeatureComponent (atomOwner ⟨1380,by decide⟩) 120 (⟨247333,409600,by decide,by decide⟩ : ℚ) (⟨834931,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1380_0_0v (by simp) n1380_0_0t8
private theorem n1380_0_0j9 : SpanFeatureComponent (atomOwner ⟨1380,by decide⟩) 120 (⟨247333,409600,by decide,by decide⟩ : ℚ) (⟨834931,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1380_0_0v (by simp) n1380_0_0t9
private theorem n1380_0_0j4 : SpanFeatureComponent (atomOwner ⟨1380,by decide⟩) 120 (⟨247333,409600,by decide,by decide⟩ : ℚ) (⟨834931,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1380_valid endpointValue1381_valid endpointPass1380_4
private theorem n1380_0_0j10 : SpanFeatureComponent (atomOwner ⟨1380,by decide⟩) 120 (⟨247333,409600,by decide,by decide⟩ : ℚ) (⟨834931,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1380_valid endpointValue1381_valid endpointPass1380_10
theorem atomReplay1380 : Numerics.SpanFeatureBounds (atomOwner ⟨1380,by decide⟩) (atomSpan ⟨1380,by decide⟩) (atomLeft ⟨1380,by decide⟩) (atomRight ⟨1380,by decide⟩) := by
  have hs : atomSpan ⟨1380,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1380,by decide⟩ = (⟨247333,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1380,by decide⟩ = (⟨834931,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1380_0_0j0
  · exact n1380_0_0j1
  · exact n1380_0_0j2
  · exact n1380_0_0j3
  · exact n1380_0_0j4
  · exact n1380_0_0j5
  · exact n1380_0_0j6
  · exact n1380_0_0j7
  · exact n1380_0_0j8
  · exact n1380_0_0j9
  · exact n1380_0_0j10
private theorem n1381_0_0j0 : SpanFeatureComponent (atomOwner ⟨1381,by decide⟩) 120 (⟨834931,1382400,by decide,by decide⟩ : ℚ) (⟨1336169,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1381_0_0v (by simp) n1381_0_0t0
private theorem n1381_0_0j1 : SpanFeatureComponent (atomOwner ⟨1381,by decide⟩) 120 (⟨834931,1382400,by decide,by decide⟩ : ℚ) (⟨1336169,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1381_0_0v (by simp) n1381_0_0t1
private theorem n1381_0_0j2 : SpanFeatureComponent (atomOwner ⟨1381,by decide⟩) 120 (⟨834931,1382400,by decide,by decide⟩ : ℚ) (⟨1336169,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1381_0_0v (by simp) n1381_0_0t2
private theorem n1381_0_0j3 : SpanFeatureComponent (atomOwner ⟨1381,by decide⟩) 120 (⟨834931,1382400,by decide,by decide⟩ : ℚ) (⟨1336169,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1381_0_0v (by simp) n1381_0_0t3
private theorem n1381_0_0j5 : SpanFeatureComponent (atomOwner ⟨1381,by decide⟩) 120 (⟨834931,1382400,by decide,by decide⟩ : ℚ) (⟨1336169,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1381_0_0v (by simp) n1381_0_0t5
private theorem n1381_0_0j6 : SpanFeatureComponent (atomOwner ⟨1381,by decide⟩) 120 (⟨834931,1382400,by decide,by decide⟩ : ℚ) (⟨1336169,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1381_0_0v (fun _ => activeSpan120) n1381_0_0t6
private theorem n1381_0_0j7 : SpanFeatureComponent (atomOwner ⟨1381,by decide⟩) 120 (⟨834931,1382400,by decide,by decide⟩ : ℚ) (⟨1336169,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1381_0_0v (by simp) n1381_0_0t7
private theorem n1381_0_0j8 : SpanFeatureComponent (atomOwner ⟨1381,by decide⟩) 120 (⟨834931,1382400,by decide,by decide⟩ : ℚ) (⟨1336169,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1381_0_0v (by simp) n1381_0_0t8
private theorem n1381_0_0j9 : SpanFeatureComponent (atomOwner ⟨1381,by decide⟩) 120 (⟨834931,1382400,by decide,by decide⟩ : ℚ) (⟨1336169,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1381_0_0v (by simp) n1381_0_0t9
private theorem n1381_0_0j4 : SpanFeatureComponent (atomOwner ⟨1381,by decide⟩) 120 (⟨834931,1382400,by decide,by decide⟩ : ℚ) (⟨1336169,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1381_valid endpointValue1382_valid endpointPass1381_4
private theorem n1381_0_0j10 : SpanFeatureComponent (atomOwner ⟨1381,by decide⟩) 120 (⟨834931,1382400,by decide,by decide⟩ : ℚ) (⟨1336169,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1381_valid endpointValue1382_valid endpointPass1381_10
theorem atomReplay1381 : Numerics.SpanFeatureBounds (atomOwner ⟨1381,by decide⟩) (atomSpan ⟨1381,by decide⟩) (atomLeft ⟨1381,by decide⟩) (atomRight ⟨1381,by decide⟩) := by
  have hs : atomSpan ⟨1381,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1381,by decide⟩ = (⟨834931,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1381,by decide⟩ = (⟨1336169,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1381_0_0j0
  · exact n1381_0_0j1
  · exact n1381_0_0j2
  · exact n1381_0_0j3
  · exact n1381_0_0j4
  · exact n1381_0_0j5
  · exact n1381_0_0j6
  · exact n1381_0_0j7
  · exact n1381_0_0j8
  · exact n1381_0_0j9
  · exact n1381_0_0j10
private theorem n1382_0_0j0 : SpanFeatureComponent (atomOwner ⟨1382,by decide⟩) 120 (⟨1336169,2211840,by decide,by decide⟩ : ℚ) (⟨3867,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1382_0_0v (by simp) n1382_0_0t0
private theorem n1382_0_0j1 : SpanFeatureComponent (atomOwner ⟨1382,by decide⟩) 120 (⟨1336169,2211840,by decide,by decide⟩ : ℚ) (⟨3867,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1382_0_0v (by simp) n1382_0_0t1
private theorem n1382_0_0j2 : SpanFeatureComponent (atomOwner ⟨1382,by decide⟩) 120 (⟨1336169,2211840,by decide,by decide⟩ : ℚ) (⟨3867,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1382_0_0v (by simp) n1382_0_0t2
private theorem n1382_0_0j3 : SpanFeatureComponent (atomOwner ⟨1382,by decide⟩) 120 (⟨1336169,2211840,by decide,by decide⟩ : ℚ) (⟨3867,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1382_0_0v (by simp) n1382_0_0t3
private theorem n1382_0_0j5 : SpanFeatureComponent (atomOwner ⟨1382,by decide⟩) 120 (⟨1336169,2211840,by decide,by decide⟩ : ℚ) (⟨3867,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1382_0_0v (by simp) n1382_0_0t5
private theorem n1382_0_0j6 : SpanFeatureComponent (atomOwner ⟨1382,by decide⟩) 120 (⟨1336169,2211840,by decide,by decide⟩ : ℚ) (⟨3867,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1382_0_0v (fun _ => activeSpan120) n1382_0_0t6
private theorem n1382_0_0j7 : SpanFeatureComponent (atomOwner ⟨1382,by decide⟩) 120 (⟨1336169,2211840,by decide,by decide⟩ : ℚ) (⟨3867,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1382_0_0v (by simp) n1382_0_0t7
private theorem n1382_0_0j8 : SpanFeatureComponent (atomOwner ⟨1382,by decide⟩) 120 (⟨1336169,2211840,by decide,by decide⟩ : ℚ) (⟨3867,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1382_0_0v (by simp) n1382_0_0t8
private theorem n1382_0_0j9 : SpanFeatureComponent (atomOwner ⟨1382,by decide⟩) 120 (⟨1336169,2211840,by decide,by decide⟩ : ℚ) (⟨3867,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1382_0_0v (by simp) n1382_0_0t9
private theorem n1382_0_0j4 : SpanFeatureComponent (atomOwner ⟨1382,by decide⟩) 120 (⟨1336169,2211840,by decide,by decide⟩ : ℚ) (⟨3867,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1382_valid endpointValue1383_valid endpointPass1382_4
private theorem n1382_0_0j10 : SpanFeatureComponent (atomOwner ⟨1382,by decide⟩) 120 (⟨1336169,2211840,by decide,by decide⟩ : ℚ) (⟨3867,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1382_valid endpointValue1383_valid endpointPass1382_10
theorem atomReplay1382 : Numerics.SpanFeatureBounds (atomOwner ⟨1382,by decide⟩) (atomSpan ⟨1382,by decide⟩) (atomLeft ⟨1382,by decide⟩) (atomRight ⟨1382,by decide⟩) := by
  have hs : atomSpan ⟨1382,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1382,by decide⟩ = (⟨1336169,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1382,by decide⟩ = (⟨3867,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1382_0_0j0
  · exact n1382_0_0j1
  · exact n1382_0_0j2
  · exact n1382_0_0j3
  · exact n1382_0_0j4
  · exact n1382_0_0j5
  · exact n1382_0_0j6
  · exact n1382_0_0j7
  · exact n1382_0_0j8
  · exact n1382_0_0j9
  · exact n1382_0_0j10
private theorem n1383_0_0j0 : SpanFeatureComponent (atomOwner ⟨1383,by decide⟩) 120 (⟨3867,6400,by decide,by decide⟩ : ℚ) (⟨1336687,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1383_0_0v (by simp) n1383_0_0t0
private theorem n1383_0_0j1 : SpanFeatureComponent (atomOwner ⟨1383,by decide⟩) 120 (⟨3867,6400,by decide,by decide⟩ : ℚ) (⟨1336687,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1383_0_0v (by simp) n1383_0_0t1
private theorem n1383_0_0j2 : SpanFeatureComponent (atomOwner ⟨1383,by decide⟩) 120 (⟨3867,6400,by decide,by decide⟩ : ℚ) (⟨1336687,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1383_0_0v (by simp) n1383_0_0t2
private theorem n1383_0_0j3 : SpanFeatureComponent (atomOwner ⟨1383,by decide⟩) 120 (⟨3867,6400,by decide,by decide⟩ : ℚ) (⟨1336687,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1383_0_0v (by simp) n1383_0_0t3
private theorem n1383_0_0j5 : SpanFeatureComponent (atomOwner ⟨1383,by decide⟩) 120 (⟨3867,6400,by decide,by decide⟩ : ℚ) (⟨1336687,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1383_0_0v (by simp) n1383_0_0t5
private theorem n1383_0_0j6 : SpanFeatureComponent (atomOwner ⟨1383,by decide⟩) 120 (⟨3867,6400,by decide,by decide⟩ : ℚ) (⟨1336687,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1383_0_0v (fun _ => activeSpan120) n1383_0_0t6
private theorem n1383_0_0j7 : SpanFeatureComponent (atomOwner ⟨1383,by decide⟩) 120 (⟨3867,6400,by decide,by decide⟩ : ℚ) (⟨1336687,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1383_0_0v (by simp) n1383_0_0t7
private theorem n1383_0_0j8 : SpanFeatureComponent (atomOwner ⟨1383,by decide⟩) 120 (⟨3867,6400,by decide,by decide⟩ : ℚ) (⟨1336687,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1383_0_0v (by simp) n1383_0_0t8
private theorem n1383_0_0j9 : SpanFeatureComponent (atomOwner ⟨1383,by decide⟩) 120 (⟨3867,6400,by decide,by decide⟩ : ℚ) (⟨1336687,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1383_0_0v (by simp) n1383_0_0t9
private theorem n1383_0_0j4 : SpanFeatureComponent (atomOwner ⟨1383,by decide⟩) 120 (⟨3867,6400,by decide,by decide⟩ : ℚ) (⟨1336687,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1383_valid endpointValue1384_valid endpointPass1383_4
private theorem n1383_0_0j10 : SpanFeatureComponent (atomOwner ⟨1383,by decide⟩) 120 (⟨3867,6400,by decide,by decide⟩ : ℚ) (⟨1336687,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1383_valid endpointValue1384_valid endpointPass1383_10
theorem atomReplay1383 : Numerics.SpanFeatureBounds (atomOwner ⟨1383,by decide⟩) (atomSpan ⟨1383,by decide⟩) (atomLeft ⟨1383,by decide⟩) (atomRight ⟨1383,by decide⟩) := by
  have hs : atomSpan ⟨1383,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1383,by decide⟩ = (⟨3867,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1383,by decide⟩ = (⟨1336687,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1383_0_0j0
  · exact n1383_0_0j1
  · exact n1383_0_0j2
  · exact n1383_0_0j3
  · exact n1383_0_0j4
  · exact n1383_0_0j5
  · exact n1383_0_0j6
  · exact n1383_0_0j7
  · exact n1383_0_0j8
  · exact n1383_0_0j9
  · exact n1383_0_0j10
private theorem n1384_0_0j0 : SpanFeatureComponent (atomOwner ⟨1384,by decide⟩) 120 (⟨1336687,2211840,by decide,by decide⟩ : ℚ) (⟨835577,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1384_0_0v (by simp) n1384_0_0t0
private theorem n1384_0_0j1 : SpanFeatureComponent (atomOwner ⟨1384,by decide⟩) 120 (⟨1336687,2211840,by decide,by decide⟩ : ℚ) (⟨835577,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1384_0_0v (by simp) n1384_0_0t1
private theorem n1384_0_0j2 : SpanFeatureComponent (atomOwner ⟨1384,by decide⟩) 120 (⟨1336687,2211840,by decide,by decide⟩ : ℚ) (⟨835577,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1384_0_0v (by simp) n1384_0_0t2
private theorem n1384_0_0j3 : SpanFeatureComponent (atomOwner ⟨1384,by decide⟩) 120 (⟨1336687,2211840,by decide,by decide⟩ : ℚ) (⟨835577,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1384_0_0v (by simp) n1384_0_0t3
private theorem n1384_0_0j5 : SpanFeatureComponent (atomOwner ⟨1384,by decide⟩) 120 (⟨1336687,2211840,by decide,by decide⟩ : ℚ) (⟨835577,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1384_0_0v (by simp) n1384_0_0t5
private theorem n1384_0_0j6 : SpanFeatureComponent (atomOwner ⟨1384,by decide⟩) 120 (⟨1336687,2211840,by decide,by decide⟩ : ℚ) (⟨835577,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1384_0_0v (fun _ => activeSpan120) n1384_0_0t6
private theorem n1384_0_0j7 : SpanFeatureComponent (atomOwner ⟨1384,by decide⟩) 120 (⟨1336687,2211840,by decide,by decide⟩ : ℚ) (⟨835577,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1384_0_0v (by simp) n1384_0_0t7
private theorem n1384_0_0j8 : SpanFeatureComponent (atomOwner ⟨1384,by decide⟩) 120 (⟨1336687,2211840,by decide,by decide⟩ : ℚ) (⟨835577,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1384_0_0v (by simp) n1384_0_0t8
private theorem n1384_0_0j9 : SpanFeatureComponent (atomOwner ⟨1384,by decide⟩) 120 (⟨1336687,2211840,by decide,by decide⟩ : ℚ) (⟨835577,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1384_0_0v (by simp) n1384_0_0t9
private theorem n1384_0_0j4 : SpanFeatureComponent (atomOwner ⟨1384,by decide⟩) 120 (⟨1336687,2211840,by decide,by decide⟩ : ℚ) (⟨835577,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1384_valid endpointValue1385_valid endpointPass1384_4
private theorem n1384_0_0j10 : SpanFeatureComponent (atomOwner ⟨1384,by decide⟩) 120 (⟨1336687,2211840,by decide,by decide⟩ : ℚ) (⟨835577,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1384_valid endpointValue1385_valid endpointPass1384_10
theorem atomReplay1384 : Numerics.SpanFeatureBounds (atomOwner ⟨1384,by decide⟩) (atomSpan ⟨1384,by decide⟩) (atomLeft ⟨1384,by decide⟩) (atomRight ⟨1384,by decide⟩) := by
  have hs : atomSpan ⟨1384,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1384,by decide⟩ = (⟨1336687,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1384,by decide⟩ = (⟨835577,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1384_0_0j0
  · exact n1384_0_0j1
  · exact n1384_0_0j2
  · exact n1384_0_0j3
  · exact n1384_0_0j4
  · exact n1384_0_0j5
  · exact n1384_0_0j6
  · exact n1384_0_0j7
  · exact n1384_0_0j8
  · exact n1384_0_0j9
  · exact n1384_0_0j10
private theorem n1385_0_0j0 : SpanFeatureComponent (atomOwner ⟨1385,by decide⟩) 120 (⟨835577,1382400,by decide,by decide⟩ : ℚ) (⟨653,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1385_0_0v (by simp) n1385_0_0t0
private theorem n1385_0_0j1 : SpanFeatureComponent (atomOwner ⟨1385,by decide⟩) 120 (⟨835577,1382400,by decide,by decide⟩ : ℚ) (⟨653,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1385_0_0v (by simp) n1385_0_0t1
private theorem n1385_0_0j2 : SpanFeatureComponent (atomOwner ⟨1385,by decide⟩) 120 (⟨835577,1382400,by decide,by decide⟩ : ℚ) (⟨653,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1385_0_0v (by simp) n1385_0_0t2
private theorem n1385_0_0j3 : SpanFeatureComponent (atomOwner ⟨1385,by decide⟩) 120 (⟨835577,1382400,by decide,by decide⟩ : ℚ) (⟨653,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1385_0_0v (by simp) n1385_0_0t3
private theorem n1385_0_0j5 : SpanFeatureComponent (atomOwner ⟨1385,by decide⟩) 120 (⟨835577,1382400,by decide,by decide⟩ : ℚ) (⟨653,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1385_0_0v (by simp) n1385_0_0t5
private theorem n1385_0_0j6 : SpanFeatureComponent (atomOwner ⟨1385,by decide⟩) 120 (⟨835577,1382400,by decide,by decide⟩ : ℚ) (⟨653,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1385_0_0v (fun _ => activeSpan120) n1385_0_0t6
private theorem n1385_0_0j7 : SpanFeatureComponent (atomOwner ⟨1385,by decide⟩) 120 (⟨835577,1382400,by decide,by decide⟩ : ℚ) (⟨653,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1385_0_0v (by simp) n1385_0_0t7
private theorem n1385_0_0j8 : SpanFeatureComponent (atomOwner ⟨1385,by decide⟩) 120 (⟨835577,1382400,by decide,by decide⟩ : ℚ) (⟨653,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1385_0_0v (by simp) n1385_0_0t8
private theorem n1385_0_0j9 : SpanFeatureComponent (atomOwner ⟨1385,by decide⟩) 120 (⟨835577,1382400,by decide,by decide⟩ : ℚ) (⟨653,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1385_0_0v (by simp) n1385_0_0t9
private theorem n1385_0_0j4 : SpanFeatureComponent (atomOwner ⟨1385,by decide⟩) 120 (⟨835577,1382400,by decide,by decide⟩ : ℚ) (⟨653,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1385_valid endpointValue1386_valid endpointPass1385_4
private theorem n1385_0_0j10 : SpanFeatureComponent (atomOwner ⟨1385,by decide⟩) 120 (⟨835577,1382400,by decide,by decide⟩ : ℚ) (⟨653,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1385_valid endpointValue1386_valid endpointPass1385_10
theorem atomReplay1385 : Numerics.SpanFeatureBounds (atomOwner ⟨1385,by decide⟩) (atomSpan ⟨1385,by decide⟩) (atomLeft ⟨1385,by decide⟩) (atomRight ⟨1385,by decide⟩) := by
  have hs : atomSpan ⟨1385,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1385,by decide⟩ = (⟨835577,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1385,by decide⟩ = (⟨653,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1385_0_0j0
  · exact n1385_0_0j1
  · exact n1385_0_0j2
  · exact n1385_0_0j3
  · exact n1385_0_0j4
  · exact n1385_0_0j5
  · exact n1385_0_0j6
  · exact n1385_0_0j7
  · exact n1385_0_0j8
  · exact n1385_0_0j9
  · exact n1385_0_0j10
private theorem n1386_0_0j0 : SpanFeatureComponent (atomOwner ⟨1386,by decide⟩) 120 (⟨653,1080,by decide,by decide⟩ : ℚ) (⟨6193,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1386_0_0v (by simp) n1386_0_0t0
private theorem n1386_0_0j1 : SpanFeatureComponent (atomOwner ⟨1386,by decide⟩) 120 (⟨653,1080,by decide,by decide⟩ : ℚ) (⟨6193,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1386_0_0v (by simp) n1386_0_0t1
private theorem n1386_0_0j2 : SpanFeatureComponent (atomOwner ⟨1386,by decide⟩) 120 (⟨653,1080,by decide,by decide⟩ : ℚ) (⟨6193,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1386_0_0v (by simp) n1386_0_0t2
private theorem n1386_0_0j3 : SpanFeatureComponent (atomOwner ⟨1386,by decide⟩) 120 (⟨653,1080,by decide,by decide⟩ : ℚ) (⟨6193,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1386_0_0v (by simp) n1386_0_0t3
private theorem n1386_0_0j5 : SpanFeatureComponent (atomOwner ⟨1386,by decide⟩) 120 (⟨653,1080,by decide,by decide⟩ : ℚ) (⟨6193,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1386_0_0v (by simp) n1386_0_0t5
private theorem n1386_0_0j6 : SpanFeatureComponent (atomOwner ⟨1386,by decide⟩) 120 (⟨653,1080,by decide,by decide⟩ : ℚ) (⟨6193,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1386_0_0v (fun _ => activeSpan120) n1386_0_0t6
private theorem n1386_0_0j7 : SpanFeatureComponent (atomOwner ⟨1386,by decide⟩) 120 (⟨653,1080,by decide,by decide⟩ : ℚ) (⟨6193,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1386_0_0v (by simp) n1386_0_0t7
private theorem n1386_0_0j8 : SpanFeatureComponent (atomOwner ⟨1386,by decide⟩) 120 (⟨653,1080,by decide,by decide⟩ : ℚ) (⟨6193,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1386_0_0v (by simp) n1386_0_0t8
private theorem n1386_0_0j9 : SpanFeatureComponent (atomOwner ⟨1386,by decide⟩) 120 (⟨653,1080,by decide,by decide⟩ : ℚ) (⟨6193,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1386_0_0v (by simp) n1386_0_0t9
private theorem n1386_0_0j4 : SpanFeatureComponent (atomOwner ⟨1386,by decide⟩) 120 (⟨653,1080,by decide,by decide⟩ : ℚ) (⟨6193,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1386_valid endpointValue1387_valid endpointPass1386_4
private theorem n1386_0_0j10 : SpanFeatureComponent (atomOwner ⟨1386,by decide⟩) 120 (⟨653,1080,by decide,by decide⟩ : ℚ) (⟨6193,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1386_valid endpointValue1387_valid endpointPass1386_10
theorem atomReplay1386 : Numerics.SpanFeatureBounds (atomOwner ⟨1386,by decide⟩) (atomSpan ⟨1386,by decide⟩) (atomLeft ⟨1386,by decide⟩) (atomRight ⟨1386,by decide⟩) := by
  have hs : atomSpan ⟨1386,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1386,by decide⟩ = (⟨653,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1386,by decide⟩ = (⟨6193,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1386_0_0j0
  · exact n1386_0_0j1
  · exact n1386_0_0j2
  · exact n1386_0_0j3
  · exact n1386_0_0j4
  · exact n1386_0_0j5
  · exact n1386_0_0j6
  · exact n1386_0_0j7
  · exact n1386_0_0j8
  · exact n1386_0_0j9
  · exact n1386_0_0j10
private theorem n1387_0_0j0 : SpanFeatureComponent (atomOwner ⟨1387,by decide⟩) 120 (⟨6193,10240,by decide,by decide⟩ : ℚ) (⟨104527,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1387_0_0v (by simp) n1387_0_0t0
private theorem n1387_0_0j1 : SpanFeatureComponent (atomOwner ⟨1387,by decide⟩) 120 (⟨6193,10240,by decide,by decide⟩ : ℚ) (⟨104527,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1387_0_0v (by simp) n1387_0_0t1
private theorem n1387_0_0j2 : SpanFeatureComponent (atomOwner ⟨1387,by decide⟩) 120 (⟨6193,10240,by decide,by decide⟩ : ℚ) (⟨104527,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1387_0_0v (by simp) n1387_0_0t2
private theorem n1387_0_0j3 : SpanFeatureComponent (atomOwner ⟨1387,by decide⟩) 120 (⟨6193,10240,by decide,by decide⟩ : ℚ) (⟨104527,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1387_0_0v (by simp) n1387_0_0t3
private theorem n1387_0_0j5 : SpanFeatureComponent (atomOwner ⟨1387,by decide⟩) 120 (⟨6193,10240,by decide,by decide⟩ : ℚ) (⟨104527,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1387_0_0v (by simp) n1387_0_0t5
private theorem n1387_0_0j6 : SpanFeatureComponent (atomOwner ⟨1387,by decide⟩) 120 (⟨6193,10240,by decide,by decide⟩ : ℚ) (⟨104527,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1387_0_0v (fun _ => activeSpan120) n1387_0_0t6
private theorem n1387_0_0j7 : SpanFeatureComponent (atomOwner ⟨1387,by decide⟩) 120 (⟨6193,10240,by decide,by decide⟩ : ℚ) (⟨104527,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1387_0_0v (by simp) n1387_0_0t7
private theorem n1387_0_0j8 : SpanFeatureComponent (atomOwner ⟨1387,by decide⟩) 120 (⟨6193,10240,by decide,by decide⟩ : ℚ) (⟨104527,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1387_0_0v (by simp) n1387_0_0t8
private theorem n1387_0_0j9 : SpanFeatureComponent (atomOwner ⟨1387,by decide⟩) 120 (⟨6193,10240,by decide,by decide⟩ : ℚ) (⟨104527,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1387_0_0v (by simp) n1387_0_0t9
private theorem n1387_0_0j4 : SpanFeatureComponent (atomOwner ⟨1387,by decide⟩) 120 (⟨6193,10240,by decide,by decide⟩ : ℚ) (⟨104527,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1387_valid endpointValue1388_valid endpointPass1387_4
private theorem n1387_0_0j10 : SpanFeatureComponent (atomOwner ⟨1387,by decide⟩) 120 (⟨6193,10240,by decide,by decide⟩ : ℚ) (⟨104527,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1387_valid endpointValue1388_valid endpointPass1387_10
theorem atomReplay1387 : Numerics.SpanFeatureBounds (atomOwner ⟨1387,by decide⟩) (atomSpan ⟨1387,by decide⟩) (atomLeft ⟨1387,by decide⟩) (atomRight ⟨1387,by decide⟩) := by
  have hs : atomSpan ⟨1387,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1387,by decide⟩ = (⟨6193,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1387,by decide⟩ = (⟨104527,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1387_0_0j0
  · exact n1387_0_0j1
  · exact n1387_0_0j2
  · exact n1387_0_0j3
  · exact n1387_0_0j4
  · exact n1387_0_0j5
  · exact n1387_0_0j6
  · exact n1387_0_0j7
  · exact n1387_0_0j8
  · exact n1387_0_0j9
  · exact n1387_0_0j10
private theorem n1388_0_0j0 : SpanFeatureComponent (atomOwner ⟨1388,by decide⟩) 120 (⟨104527,172800,by decide,by decide⟩ : ℚ) (⟨121,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1388_0_0v (by simp) n1388_0_0t0
private theorem n1388_0_0j1 : SpanFeatureComponent (atomOwner ⟨1388,by decide⟩) 120 (⟨104527,172800,by decide,by decide⟩ : ℚ) (⟨121,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1388_0_0v (by simp) n1388_0_0t1
private theorem n1388_0_0j2 : SpanFeatureComponent (atomOwner ⟨1388,by decide⟩) 120 (⟨104527,172800,by decide,by decide⟩ : ℚ) (⟨121,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1388_0_0v (by simp) n1388_0_0t2
private theorem n1388_0_0j3 : SpanFeatureComponent (atomOwner ⟨1388,by decide⟩) 120 (⟨104527,172800,by decide,by decide⟩ : ℚ) (⟨121,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1388_0_0v (by simp) n1388_0_0t3
private theorem n1388_0_0j5 : SpanFeatureComponent (atomOwner ⟨1388,by decide⟩) 120 (⟨104527,172800,by decide,by decide⟩ : ℚ) (⟨121,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1388_0_0v (by simp) n1388_0_0t5
private theorem n1388_0_0j6 : SpanFeatureComponent (atomOwner ⟨1388,by decide⟩) 120 (⟨104527,172800,by decide,by decide⟩ : ℚ) (⟨121,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1388_0_0v (fun _ => activeSpan120) n1388_0_0t6
private theorem n1388_0_0j7 : SpanFeatureComponent (atomOwner ⟨1388,by decide⟩) 120 (⟨104527,172800,by decide,by decide⟩ : ℚ) (⟨121,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1388_0_0v (by simp) n1388_0_0t7
private theorem n1388_0_0j8 : SpanFeatureComponent (atomOwner ⟨1388,by decide⟩) 120 (⟨104527,172800,by decide,by decide⟩ : ℚ) (⟨121,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1388_0_0v (by simp) n1388_0_0t8
private theorem n1388_0_0j9 : SpanFeatureComponent (atomOwner ⟨1388,by decide⟩) 120 (⟨104527,172800,by decide,by decide⟩ : ℚ) (⟨121,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1388_0_0v (by simp) n1388_0_0t9
private theorem n1388_0_0j4 : SpanFeatureComponent (atomOwner ⟨1388,by decide⟩) 120 (⟨104527,172800,by decide,by decide⟩ : ℚ) (⟨121,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1388_valid endpointValue1389_valid endpointPass1388_4
private theorem n1388_0_0j10 : SpanFeatureComponent (atomOwner ⟨1388,by decide⟩) 120 (⟨104527,172800,by decide,by decide⟩ : ℚ) (⟨121,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1388_valid endpointValue1389_valid endpointPass1388_10
theorem atomReplay1388 : Numerics.SpanFeatureBounds (atomOwner ⟨1388,by decide⟩) (atomSpan ⟨1388,by decide⟩) (atomLeft ⟨1388,by decide⟩) (atomRight ⟨1388,by decide⟩) := by
  have hs : atomSpan ⟨1388,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1388,by decide⟩ = (⟨104527,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1388,by decide⟩ = (⟨121,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1388_0_0j0
  · exact n1388_0_0j1
  · exact n1388_0_0j2
  · exact n1388_0_0j3
  · exact n1388_0_0j4
  · exact n1388_0_0j5
  · exact n1388_0_0j6
  · exact n1388_0_0j7
  · exact n1388_0_0j8
  · exact n1388_0_0j9
  · exact n1388_0_0j10
private theorem n1389_0_0j0 : SpanFeatureComponent (atomOwner ⟨1389,by decide⟩) 121 (⟨121,200,by decide,by decide⟩ : ℚ) (⟨104561,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1389_0_0v (by simp) n1389_0_0t0
private theorem n1389_0_0j1 : SpanFeatureComponent (atomOwner ⟨1389,by decide⟩) 121 (⟨121,200,by decide,by decide⟩ : ℚ) (⟨104561,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1389_0_0v (by simp) n1389_0_0t1
private theorem n1389_0_0j2 : SpanFeatureComponent (atomOwner ⟨1389,by decide⟩) 121 (⟨121,200,by decide,by decide⟩ : ℚ) (⟨104561,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1389_0_0v (by simp) n1389_0_0t2
private theorem n1389_0_0j3 : SpanFeatureComponent (atomOwner ⟨1389,by decide⟩) 121 (⟨121,200,by decide,by decide⟩ : ℚ) (⟨104561,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1389_0_0v (by simp) n1389_0_0t3
private theorem n1389_0_0j5 : SpanFeatureComponent (atomOwner ⟨1389,by decide⟩) 121 (⟨121,200,by decide,by decide⟩ : ℚ) (⟨104561,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1389_0_0v (by simp) n1389_0_0t5
private theorem n1389_0_0j6 : SpanFeatureComponent (atomOwner ⟨1389,by decide⟩) 121 (⟨121,200,by decide,by decide⟩ : ℚ) (⟨104561,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1389_0_0v (fun _ => activeSpan121) n1389_0_0t6
private theorem n1389_0_0j7 : SpanFeatureComponent (atomOwner ⟨1389,by decide⟩) 121 (⟨121,200,by decide,by decide⟩ : ℚ) (⟨104561,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1389_0_0v (by simp) n1389_0_0t7
private theorem n1389_0_0j8 : SpanFeatureComponent (atomOwner ⟨1389,by decide⟩) 121 (⟨121,200,by decide,by decide⟩ : ℚ) (⟨104561,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1389_0_0v (by simp) n1389_0_0t8
private theorem n1389_0_0j9 : SpanFeatureComponent (atomOwner ⟨1389,by decide⟩) 121 (⟨121,200,by decide,by decide⟩ : ℚ) (⟨104561,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1389_0_0v (by simp) n1389_0_0t9
private theorem n1389_0_0j4 : SpanFeatureComponent (atomOwner ⟨1389,by decide⟩) 121 (⟨121,200,by decide,by decide⟩ : ℚ) (⟨104561,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1389_valid endpointValue1390_valid endpointPass1389_4
private theorem n1389_0_0j10 : SpanFeatureComponent (atomOwner ⟨1389,by decide⟩) 121 (⟨121,200,by decide,by decide⟩ : ℚ) (⟨104561,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1389_valid endpointValue1390_valid endpointPass1389_10
theorem atomReplay1389 : Numerics.SpanFeatureBounds (atomOwner ⟨1389,by decide⟩) (atomSpan ⟨1389,by decide⟩) (atomLeft ⟨1389,by decide⟩) (atomRight ⟨1389,by decide⟩) := by
  have hs : atomSpan ⟨1389,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1389,by decide⟩ = (⟨121,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1389,by decide⟩ = (⟨104561,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1389_0_0j0
  · exact n1389_0_0j1
  · exact n1389_0_0j2
  · exact n1389_0_0j3
  · exact n1389_0_0j4
  · exact n1389_0_0j5
  · exact n1389_0_0j6
  · exact n1389_0_0j7
  · exact n1389_0_0j8
  · exact n1389_0_0j9
  · exact n1389_0_0j10
private theorem n1390_0_0j0 : SpanFeatureComponent (atomOwner ⟨1390,by decide⟩) 121 (⟨104561,172800,by decide,by decide⟩ : ℚ) (⟨30987,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1390_0_0v (by simp) n1390_0_0t0
private theorem n1390_0_0j1 : SpanFeatureComponent (atomOwner ⟨1390,by decide⟩) 121 (⟨104561,172800,by decide,by decide⟩ : ℚ) (⟨30987,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1390_0_0v (by simp) n1390_0_0t1
private theorem n1390_0_0j2 : SpanFeatureComponent (atomOwner ⟨1390,by decide⟩) 121 (⟨104561,172800,by decide,by decide⟩ : ℚ) (⟨30987,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1390_0_0v (by simp) n1390_0_0t2
private theorem n1390_0_0j3 : SpanFeatureComponent (atomOwner ⟨1390,by decide⟩) 121 (⟨104561,172800,by decide,by decide⟩ : ℚ) (⟨30987,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1390_0_0v (by simp) n1390_0_0t3
private theorem n1390_0_0j5 : SpanFeatureComponent (atomOwner ⟨1390,by decide⟩) 121 (⟨104561,172800,by decide,by decide⟩ : ℚ) (⟨30987,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1390_0_0v (by simp) n1390_0_0t5
private theorem n1390_0_0j6 : SpanFeatureComponent (atomOwner ⟨1390,by decide⟩) 121 (⟨104561,172800,by decide,by decide⟩ : ℚ) (⟨30987,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1390_0_0v (fun _ => activeSpan121) n1390_0_0t6
private theorem n1390_0_0j7 : SpanFeatureComponent (atomOwner ⟨1390,by decide⟩) 121 (⟨104561,172800,by decide,by decide⟩ : ℚ) (⟨30987,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1390_0_0v (by simp) n1390_0_0t7
private theorem n1390_0_0j8 : SpanFeatureComponent (atomOwner ⟨1390,by decide⟩) 121 (⟨104561,172800,by decide,by decide⟩ : ℚ) (⟨30987,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1390_0_0v (by simp) n1390_0_0t8
private theorem n1390_0_0j9 : SpanFeatureComponent (atomOwner ⟨1390,by decide⟩) 121 (⟨104561,172800,by decide,by decide⟩ : ℚ) (⟨30987,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1390_0_0v (by simp) n1390_0_0t9
private theorem n1390_0_0j4 : SpanFeatureComponent (atomOwner ⟨1390,by decide⟩) 121 (⟨104561,172800,by decide,by decide⟩ : ℚ) (⟨30987,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1390_valid endpointValue1391_valid endpointPass1390_4
private theorem n1390_0_0j10 : SpanFeatureComponent (atomOwner ⟨1390,by decide⟩) 121 (⟨104561,172800,by decide,by decide⟩ : ℚ) (⟨30987,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1390_valid endpointValue1391_valid endpointPass1390_10
theorem atomReplay1390 : Numerics.SpanFeatureBounds (atomOwner ⟨1390,by decide⟩) (atomSpan ⟨1390,by decide⟩) (atomLeft ⟨1390,by decide⟩) (atomRight ⟨1390,by decide⟩) := by
  have hs : atomSpan ⟨1390,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1390,by decide⟩ = (⟨104561,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1390,by decide⟩ = (⟨30987,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1390_0_0j0
  · exact n1390_0_0j1
  · exact n1390_0_0j2
  · exact n1390_0_0j3
  · exact n1390_0_0j4
  · exact n1390_0_0j5
  · exact n1390_0_0j6
  · exact n1390_0_0j7
  · exact n1390_0_0j8
  · exact n1390_0_0j9
  · exact n1390_0_0j10
private theorem n1391_0_0j0 : SpanFeatureComponent (atomOwner ⟨1391,by decide⟩) 121 (⟨30987,51200,by decide,by decide⟩ : ℚ) (⟨3269,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1391_0_0v (by simp) n1391_0_0t0
private theorem n1391_0_0j1 : SpanFeatureComponent (atomOwner ⟨1391,by decide⟩) 121 (⟨30987,51200,by decide,by decide⟩ : ℚ) (⟨3269,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1391_0_0v (by simp) n1391_0_0t1
private theorem n1391_0_0j2 : SpanFeatureComponent (atomOwner ⟨1391,by decide⟩) 121 (⟨30987,51200,by decide,by decide⟩ : ℚ) (⟨3269,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1391_0_0v (by simp) n1391_0_0t2
private theorem n1391_0_0j3 : SpanFeatureComponent (atomOwner ⟨1391,by decide⟩) 121 (⟨30987,51200,by decide,by decide⟩ : ℚ) (⟨3269,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1391_0_0v (by simp) n1391_0_0t3
private theorem n1391_0_0j5 : SpanFeatureComponent (atomOwner ⟨1391,by decide⟩) 121 (⟨30987,51200,by decide,by decide⟩ : ℚ) (⟨3269,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1391_0_0v (by simp) n1391_0_0t5
private theorem n1391_0_0j6 : SpanFeatureComponent (atomOwner ⟨1391,by decide⟩) 121 (⟨30987,51200,by decide,by decide⟩ : ℚ) (⟨3269,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1391_0_0v (fun _ => activeSpan121) n1391_0_0t6
private theorem n1391_0_0j7 : SpanFeatureComponent (atomOwner ⟨1391,by decide⟩) 121 (⟨30987,51200,by decide,by decide⟩ : ℚ) (⟨3269,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1391_0_0v (by simp) n1391_0_0t7
private theorem n1391_0_0j8 : SpanFeatureComponent (atomOwner ⟨1391,by decide⟩) 121 (⟨30987,51200,by decide,by decide⟩ : ℚ) (⟨3269,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1391_0_0v (by simp) n1391_0_0t8
private theorem n1391_0_0j9 : SpanFeatureComponent (atomOwner ⟨1391,by decide⟩) 121 (⟨30987,51200,by decide,by decide⟩ : ℚ) (⟨3269,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1391_0_0v (by simp) n1391_0_0t9
private theorem n1391_0_0j4 : SpanFeatureComponent (atomOwner ⟨1391,by decide⟩) 121 (⟨30987,51200,by decide,by decide⟩ : ℚ) (⟨3269,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1391_valid endpointValue1392_valid endpointPass1391_4
private theorem n1391_0_0j10 : SpanFeatureComponent (atomOwner ⟨1391,by decide⟩) 121 (⟨30987,51200,by decide,by decide⟩ : ℚ) (⟨3269,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1391_valid endpointValue1392_valid endpointPass1391_10
theorem atomReplay1391 : Numerics.SpanFeatureBounds (atomOwner ⟨1391,by decide⟩) (atomSpan ⟨1391,by decide⟩) (atomLeft ⟨1391,by decide⟩) (atomRight ⟨1391,by decide⟩) := by
  have hs : atomSpan ⟨1391,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1391,by decide⟩ = (⟨30987,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1391,by decide⟩ = (⟨3269,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1391_0_0j0
  · exact n1391_0_0j1
  · exact n1391_0_0j2
  · exact n1391_0_0j3
  · exact n1391_0_0j4
  · exact n1391_0_0j5
  · exact n1391_0_0j6
  · exact n1391_0_0j7
  · exact n1391_0_0j8
  · exact n1391_0_0j9
  · exact n1391_0_0j10
private theorem n1392_0_0j0 : SpanFeatureComponent (atomOwner ⟨1392,by decide⟩) 121 (⟨3269,5400,by decide,by decide⟩ : ℚ) (⟨247997,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1392_0_0v (by simp) n1392_0_0t0
private theorem n1392_0_0j1 : SpanFeatureComponent (atomOwner ⟨1392,by decide⟩) 121 (⟨3269,5400,by decide,by decide⟩ : ℚ) (⟨247997,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1392_0_0v (by simp) n1392_0_0t1
private theorem n1392_0_0j2 : SpanFeatureComponent (atomOwner ⟨1392,by decide⟩) 121 (⟨3269,5400,by decide,by decide⟩ : ℚ) (⟨247997,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1392_0_0v (by simp) n1392_0_0t2
private theorem n1392_0_0j3 : SpanFeatureComponent (atomOwner ⟨1392,by decide⟩) 121 (⟨3269,5400,by decide,by decide⟩ : ℚ) (⟨247997,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1392_0_0v (by simp) n1392_0_0t3
private theorem n1392_0_0j5 : SpanFeatureComponent (atomOwner ⟨1392,by decide⟩) 121 (⟨3269,5400,by decide,by decide⟩ : ℚ) (⟨247997,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1392_0_0v (by simp) n1392_0_0t5
private theorem n1392_0_0j6 : SpanFeatureComponent (atomOwner ⟨1392,by decide⟩) 121 (⟨3269,5400,by decide,by decide⟩ : ℚ) (⟨247997,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1392_0_0v (fun _ => activeSpan121) n1392_0_0t6
private theorem n1392_0_0j7 : SpanFeatureComponent (atomOwner ⟨1392,by decide⟩) 121 (⟨3269,5400,by decide,by decide⟩ : ℚ) (⟨247997,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1392_0_0v (by simp) n1392_0_0t7
private theorem n1392_0_0j8 : SpanFeatureComponent (atomOwner ⟨1392,by decide⟩) 121 (⟨3269,5400,by decide,by decide⟩ : ℚ) (⟨247997,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1392_0_0v (by simp) n1392_0_0t8
private theorem n1392_0_0j9 : SpanFeatureComponent (atomOwner ⟨1392,by decide⟩) 121 (⟨3269,5400,by decide,by decide⟩ : ℚ) (⟨247997,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1392_0_0v (by simp) n1392_0_0t9
private theorem n1392_0_0j4 : SpanFeatureComponent (atomOwner ⟨1392,by decide⟩) 121 (⟨3269,5400,by decide,by decide⟩ : ℚ) (⟨247997,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1392_valid endpointValue1393_valid endpointPass1392_4
private theorem n1392_0_0j10 : SpanFeatureComponent (atomOwner ⟨1392,by decide⟩) 121 (⟨3269,5400,by decide,by decide⟩ : ℚ) (⟨247997,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1392_valid endpointValue1393_valid endpointPass1392_10
theorem atomReplay1392 : Numerics.SpanFeatureBounds (atomOwner ⟨1392,by decide⟩) (atomSpan ⟨1392,by decide⟩) (atomLeft ⟨1392,by decide⟩) (atomRight ⟨1392,by decide⟩) := by
  have hs : atomSpan ⟨1392,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1392,by decide⟩ = (⟨3269,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1392,by decide⟩ = (⟨247997,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1392_0_0j0
  · exact n1392_0_0j1
  · exact n1392_0_0j2
  · exact n1392_0_0j3
  · exact n1392_0_0j4
  · exact n1392_0_0j5
  · exact n1392_0_0j6
  · exact n1392_0_0j7
  · exact n1392_0_0j8
  · exact n1392_0_0j9
  · exact n1392_0_0j10
private theorem n1393_0_0j0 : SpanFeatureComponent (atomOwner ⟨1393,by decide⟩) 121 (⟨247997,409600,by decide,by decide⟩ : ℚ) (⟨837127,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1393_0_0v (by simp) n1393_0_0t0
private theorem n1393_0_0j1 : SpanFeatureComponent (atomOwner ⟨1393,by decide⟩) 121 (⟨247997,409600,by decide,by decide⟩ : ℚ) (⟨837127,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1393_0_0v (by simp) n1393_0_0t1
private theorem n1393_0_0j2 : SpanFeatureComponent (atomOwner ⟨1393,by decide⟩) 121 (⟨247997,409600,by decide,by decide⟩ : ℚ) (⟨837127,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1393_0_0v (by simp) n1393_0_0t2
private theorem n1393_0_0j3 : SpanFeatureComponent (atomOwner ⟨1393,by decide⟩) 121 (⟨247997,409600,by decide,by decide⟩ : ℚ) (⟨837127,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1393_0_0v (by simp) n1393_0_0t3
private theorem n1393_0_0j5 : SpanFeatureComponent (atomOwner ⟨1393,by decide⟩) 121 (⟨247997,409600,by decide,by decide⟩ : ℚ) (⟨837127,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1393_0_0v (by simp) n1393_0_0t5
private theorem n1393_0_0j6 : SpanFeatureComponent (atomOwner ⟨1393,by decide⟩) 121 (⟨247997,409600,by decide,by decide⟩ : ℚ) (⟨837127,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1393_0_0v (fun _ => activeSpan121) n1393_0_0t6
private theorem n1393_0_0j7 : SpanFeatureComponent (atomOwner ⟨1393,by decide⟩) 121 (⟨247997,409600,by decide,by decide⟩ : ℚ) (⟨837127,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1393_0_0v (by simp) n1393_0_0t7
private theorem n1393_0_0j8 : SpanFeatureComponent (atomOwner ⟨1393,by decide⟩) 121 (⟨247997,409600,by decide,by decide⟩ : ℚ) (⟨837127,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1393_0_0v (by simp) n1393_0_0t8
private theorem n1393_0_0j9 : SpanFeatureComponent (atomOwner ⟨1393,by decide⟩) 121 (⟨247997,409600,by decide,by decide⟩ : ℚ) (⟨837127,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1393_0_0v (by simp) n1393_0_0t9
private theorem n1393_0_0j4 : SpanFeatureComponent (atomOwner ⟨1393,by decide⟩) 121 (⟨247997,409600,by decide,by decide⟩ : ℚ) (⟨837127,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1393_valid endpointValue1394_valid endpointPass1393_4
private theorem n1393_0_0j10 : SpanFeatureComponent (atomOwner ⟨1393,by decide⟩) 121 (⟨247997,409600,by decide,by decide⟩ : ℚ) (⟨837127,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1393_valid endpointValue1394_valid endpointPass1393_10
theorem atomReplay1393 : Numerics.SpanFeatureBounds (atomOwner ⟨1393,by decide⟩) (atomSpan ⟨1393,by decide⟩) (atomLeft ⟨1393,by decide⟩) (atomRight ⟨1393,by decide⟩) := by
  have hs : atomSpan ⟨1393,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1393,by decide⟩ = (⟨247997,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1393,by decide⟩ = (⟨837127,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1393_0_0j0
  · exact n1393_0_0j1
  · exact n1393_0_0j2
  · exact n1393_0_0j3
  · exact n1393_0_0j4
  · exact n1393_0_0j5
  · exact n1393_0_0j6
  · exact n1393_0_0j7
  · exact n1393_0_0j8
  · exact n1393_0_0j9
  · exact n1393_0_0j10
private theorem n1394_0_0j0 : SpanFeatureComponent (atomOwner ⟨1394,by decide⟩) 121 (⟨837127,1382400,by decide,by decide⟩ : ℚ) (⟨6698197,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1394_0_0v (by simp) n1394_0_0t0
private theorem n1394_0_0j1 : SpanFeatureComponent (atomOwner ⟨1394,by decide⟩) 121 (⟨837127,1382400,by decide,by decide⟩ : ℚ) (⟨6698197,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1394_0_0v (by simp) n1394_0_0t1
private theorem n1394_0_0j2 : SpanFeatureComponent (atomOwner ⟨1394,by decide⟩) 121 (⟨837127,1382400,by decide,by decide⟩ : ℚ) (⟨6698197,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1394_0_0v (by simp) n1394_0_0t2
private theorem n1394_0_0j3 : SpanFeatureComponent (atomOwner ⟨1394,by decide⟩) 121 (⟨837127,1382400,by decide,by decide⟩ : ℚ) (⟨6698197,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1394_0_0v (by simp) n1394_0_0t3
private theorem n1394_0_0j5 : SpanFeatureComponent (atomOwner ⟨1394,by decide⟩) 121 (⟨837127,1382400,by decide,by decide⟩ : ℚ) (⟨6698197,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1394_0_0v (by simp) n1394_0_0t5
private theorem n1394_0_0j6 : SpanFeatureComponent (atomOwner ⟨1394,by decide⟩) 121 (⟨837127,1382400,by decide,by decide⟩ : ℚ) (⟨6698197,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1394_0_0v (fun _ => activeSpan121) n1394_0_0t6
private theorem n1394_0_0j7 : SpanFeatureComponent (atomOwner ⟨1394,by decide⟩) 121 (⟨837127,1382400,by decide,by decide⟩ : ℚ) (⟨6698197,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1394_0_0v (by simp) n1394_0_0t7
private theorem n1394_0_0j8 : SpanFeatureComponent (atomOwner ⟨1394,by decide⟩) 121 (⟨837127,1382400,by decide,by decide⟩ : ℚ) (⟨6698197,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1394_0_0v (by simp) n1394_0_0t8
private theorem n1394_0_0j9 : SpanFeatureComponent (atomOwner ⟨1394,by decide⟩) 121 (⟨837127,1382400,by decide,by decide⟩ : ℚ) (⟨6698197,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1394_0_0v (by simp) n1394_0_0t9
private theorem n1394_0_0j4 : SpanFeatureComponent (atomOwner ⟨1394,by decide⟩) 121 (⟨837127,1382400,by decide,by decide⟩ : ℚ) (⟨6698197,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1394_valid endpointValue1395_valid endpointPass1394_4
private theorem n1394_0_0j10 : SpanFeatureComponent (atomOwner ⟨1394,by decide⟩) 121 (⟨837127,1382400,by decide,by decide⟩ : ℚ) (⟨6698197,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1394_valid endpointValue1395_valid endpointPass1394_10
theorem atomReplay1394 : Numerics.SpanFeatureBounds (atomOwner ⟨1394,by decide⟩) (atomSpan ⟨1394,by decide⟩) (atomLeft ⟨1394,by decide⟩) (atomRight ⟨1394,by decide⟩) := by
  have hs : atomSpan ⟨1394,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1394,by decide⟩ = (⟨837127,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1394,by decide⟩ = (⟨6698197,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1394_0_0j0
  · exact n1394_0_0j1
  · exact n1394_0_0j2
  · exact n1394_0_0j3
  · exact n1394_0_0j4
  · exact n1394_0_0j5
  · exact n1394_0_0j6
  · exact n1394_0_0j7
  · exact n1394_0_0j8
  · exact n1394_0_0j9
  · exact n1394_0_0j10
private theorem n1395_0_0j0 : SpanFeatureComponent (atomOwner ⟨1395,by decide⟩) 121 (⟨6698197,11059200,by decide,by decide⟩ : ℚ) (⟨3877,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1395_0_0v (by simp) n1395_0_0t0
private theorem n1395_0_0j1 : SpanFeatureComponent (atomOwner ⟨1395,by decide⟩) 121 (⟨6698197,11059200,by decide,by decide⟩ : ℚ) (⟨3877,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1395_0_0v (by simp) n1395_0_0t1
private theorem n1395_0_0j2 : SpanFeatureComponent (atomOwner ⟨1395,by decide⟩) 121 (⟨6698197,11059200,by decide,by decide⟩ : ℚ) (⟨3877,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1395_0_0v (by simp) n1395_0_0t2
private theorem n1395_0_0j3 : SpanFeatureComponent (atomOwner ⟨1395,by decide⟩) 121 (⟨6698197,11059200,by decide,by decide⟩ : ℚ) (⟨3877,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1395_0_0v (by simp) n1395_0_0t3
private theorem n1395_0_0j5 : SpanFeatureComponent (atomOwner ⟨1395,by decide⟩) 121 (⟨6698197,11059200,by decide,by decide⟩ : ℚ) (⟨3877,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1395_0_0v (by simp) n1395_0_0t5
private theorem n1395_0_0j6 : SpanFeatureComponent (atomOwner ⟨1395,by decide⟩) 121 (⟨6698197,11059200,by decide,by decide⟩ : ℚ) (⟨3877,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1395_0_0v (fun _ => activeSpan121) n1395_0_0t6
private theorem n1395_0_0j7 : SpanFeatureComponent (atomOwner ⟨1395,by decide⟩) 121 (⟨6698197,11059200,by decide,by decide⟩ : ℚ) (⟨3877,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1395_0_0v (by simp) n1395_0_0t7
private theorem n1395_0_0j8 : SpanFeatureComponent (atomOwner ⟨1395,by decide⟩) 121 (⟨6698197,11059200,by decide,by decide⟩ : ℚ) (⟨3877,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1395_0_0v (by simp) n1395_0_0t8
private theorem n1395_0_0j9 : SpanFeatureComponent (atomOwner ⟨1395,by decide⟩) 121 (⟨6698197,11059200,by decide,by decide⟩ : ℚ) (⟨3877,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1395_0_0v (by simp) n1395_0_0t9
private theorem n1395_0_0j4 : SpanFeatureComponent (atomOwner ⟨1395,by decide⟩) 121 (⟨6698197,11059200,by decide,by decide⟩ : ℚ) (⟨3877,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1395_valid endpointValue1396_valid endpointPass1395_4
private theorem n1395_0_0j10 : SpanFeatureComponent (atomOwner ⟨1395,by decide⟩) 121 (⟨6698197,11059200,by decide,by decide⟩ : ℚ) (⟨3877,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1395_valid endpointValue1396_valid endpointPass1395_10
theorem atomReplay1395 : Numerics.SpanFeatureBounds (atomOwner ⟨1395,by decide⟩) (atomSpan ⟨1395,by decide⟩) (atomLeft ⟨1395,by decide⟩) (atomRight ⟨1395,by decide⟩) := by
  have hs : atomSpan ⟨1395,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1395,by decide⟩ = (⟨6698197,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1395,by decide⟩ = (⟨3877,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1395_0_0j0
  · exact n1395_0_0j1
  · exact n1395_0_0j2
  · exact n1395_0_0j3
  · exact n1395_0_0j4
  · exact n1395_0_0j5
  · exact n1395_0_0j6
  · exact n1395_0_0j7
  · exact n1395_0_0j8
  · exact n1395_0_0j9
  · exact n1395_0_0j10
private theorem n1396_0_0j0 : SpanFeatureComponent (atomOwner ⟨1396,by decide⟩) 121 (⟨3877,6400,by decide,by decide⟩ : ℚ) (⟨6700787,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1396_0_0v (by simp) n1396_0_0t0
private theorem n1396_0_0j1 : SpanFeatureComponent (atomOwner ⟨1396,by decide⟩) 121 (⟨3877,6400,by decide,by decide⟩ : ℚ) (⟨6700787,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1396_0_0v (by simp) n1396_0_0t1
private theorem n1396_0_0j2 : SpanFeatureComponent (atomOwner ⟨1396,by decide⟩) 121 (⟨3877,6400,by decide,by decide⟩ : ℚ) (⟨6700787,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1396_0_0v (by simp) n1396_0_0t2
private theorem n1396_0_0j3 : SpanFeatureComponent (atomOwner ⟨1396,by decide⟩) 121 (⟨3877,6400,by decide,by decide⟩ : ℚ) (⟨6700787,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1396_0_0v (by simp) n1396_0_0t3
private theorem n1396_0_0j5 : SpanFeatureComponent (atomOwner ⟨1396,by decide⟩) 121 (⟨3877,6400,by decide,by decide⟩ : ℚ) (⟨6700787,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1396_0_0v (by simp) n1396_0_0t5
private theorem n1396_0_0j6 : SpanFeatureComponent (atomOwner ⟨1396,by decide⟩) 121 (⟨3877,6400,by decide,by decide⟩ : ℚ) (⟨6700787,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1396_0_0v (fun _ => activeSpan121) n1396_0_0t6
private theorem n1396_0_0j7 : SpanFeatureComponent (atomOwner ⟨1396,by decide⟩) 121 (⟨3877,6400,by decide,by decide⟩ : ℚ) (⟨6700787,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1396_0_0v (by simp) n1396_0_0t7
private theorem n1396_0_0j8 : SpanFeatureComponent (atomOwner ⟨1396,by decide⟩) 121 (⟨3877,6400,by decide,by decide⟩ : ℚ) (⟨6700787,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1396_0_0v (by simp) n1396_0_0t8
private theorem n1396_0_0j9 : SpanFeatureComponent (atomOwner ⟨1396,by decide⟩) 121 (⟨3877,6400,by decide,by decide⟩ : ℚ) (⟨6700787,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1396_0_0v (by simp) n1396_0_0t9
private theorem n1396_0_0j4 : SpanFeatureComponent (atomOwner ⟨1396,by decide⟩) 121 (⟨3877,6400,by decide,by decide⟩ : ℚ) (⟨6700787,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1396_valid endpointValue1397_valid endpointPass1396_4
private theorem n1396_0_0j10 : SpanFeatureComponent (atomOwner ⟨1396,by decide⟩) 121 (⟨3877,6400,by decide,by decide⟩ : ℚ) (⟨6700787,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1396_valid endpointValue1397_valid endpointPass1396_10
theorem atomReplay1396 : Numerics.SpanFeatureBounds (atomOwner ⟨1396,by decide⟩) (atomSpan ⟨1396,by decide⟩) (atomLeft ⟨1396,by decide⟩) (atomRight ⟨1396,by decide⟩) := by
  have hs : atomSpan ⟨1396,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1396,by decide⟩ = (⟨3877,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1396,by decide⟩ = (⟨6700787,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1396_0_0j0
  · exact n1396_0_0j1
  · exact n1396_0_0j2
  · exact n1396_0_0j3
  · exact n1396_0_0j4
  · exact n1396_0_0j5
  · exact n1396_0_0j6
  · exact n1396_0_0j7
  · exact n1396_0_0j8
  · exact n1396_0_0j9
  · exact n1396_0_0j10
private theorem n1397_0_0j0 : SpanFeatureComponent (atomOwner ⟨1397,by decide⟩) 121 (⟨6700787,11059200,by decide,by decide⟩ : ℚ) (⟨837773,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1397_0_0v (by simp) n1397_0_0t0
private theorem n1397_0_0j1 : SpanFeatureComponent (atomOwner ⟨1397,by decide⟩) 121 (⟨6700787,11059200,by decide,by decide⟩ : ℚ) (⟨837773,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1397_0_0v (by simp) n1397_0_0t1
private theorem n1397_0_0j2 : SpanFeatureComponent (atomOwner ⟨1397,by decide⟩) 121 (⟨6700787,11059200,by decide,by decide⟩ : ℚ) (⟨837773,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1397_0_0v (by simp) n1397_0_0t2
private theorem n1397_0_0j3 : SpanFeatureComponent (atomOwner ⟨1397,by decide⟩) 121 (⟨6700787,11059200,by decide,by decide⟩ : ℚ) (⟨837773,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1397_0_0v (by simp) n1397_0_0t3
private theorem n1397_0_0j5 : SpanFeatureComponent (atomOwner ⟨1397,by decide⟩) 121 (⟨6700787,11059200,by decide,by decide⟩ : ℚ) (⟨837773,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1397_0_0v (by simp) n1397_0_0t5
private theorem n1397_0_0j6 : SpanFeatureComponent (atomOwner ⟨1397,by decide⟩) 121 (⟨6700787,11059200,by decide,by decide⟩ : ℚ) (⟨837773,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1397_0_0v (fun _ => activeSpan121) n1397_0_0t6
private theorem n1397_0_0j7 : SpanFeatureComponent (atomOwner ⟨1397,by decide⟩) 121 (⟨6700787,11059200,by decide,by decide⟩ : ℚ) (⟨837773,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1397_0_0v (by simp) n1397_0_0t7
private theorem n1397_0_0j8 : SpanFeatureComponent (atomOwner ⟨1397,by decide⟩) 121 (⟨6700787,11059200,by decide,by decide⟩ : ℚ) (⟨837773,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1397_0_0v (by simp) n1397_0_0t8
private theorem n1397_0_0j9 : SpanFeatureComponent (atomOwner ⟨1397,by decide⟩) 121 (⟨6700787,11059200,by decide,by decide⟩ : ℚ) (⟨837773,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1397_0_0v (by simp) n1397_0_0t9
private theorem n1397_0_0j4 : SpanFeatureComponent (atomOwner ⟨1397,by decide⟩) 121 (⟨6700787,11059200,by decide,by decide⟩ : ℚ) (⟨837773,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1397_valid endpointValue1398_valid endpointPass1397_4
private theorem n1397_0_0j10 : SpanFeatureComponent (atomOwner ⟨1397,by decide⟩) 121 (⟨6700787,11059200,by decide,by decide⟩ : ℚ) (⟨837773,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1397_valid endpointValue1398_valid endpointPass1397_10
theorem atomReplay1397 : Numerics.SpanFeatureBounds (atomOwner ⟨1397,by decide⟩) (atomSpan ⟨1397,by decide⟩) (atomLeft ⟨1397,by decide⟩) (atomRight ⟨1397,by decide⟩) := by
  have hs : atomSpan ⟨1397,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1397,by decide⟩ = (⟨6700787,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1397,by decide⟩ = (⟨837773,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1397_0_0j0
  · exact n1397_0_0j1
  · exact n1397_0_0j2
  · exact n1397_0_0j3
  · exact n1397_0_0j4
  · exact n1397_0_0j5
  · exact n1397_0_0j6
  · exact n1397_0_0j7
  · exact n1397_0_0j8
  · exact n1397_0_0j9
  · exact n1397_0_0j10
private theorem n1398_0_0j0 : SpanFeatureComponent (atomOwner ⟨1398,by decide⟩) 121 (⟨837773,1382400,by decide,by decide⟩ : ℚ) (⟨248283,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1398_0_0v (by simp) n1398_0_0t0
private theorem n1398_0_0j1 : SpanFeatureComponent (atomOwner ⟨1398,by decide⟩) 121 (⟨837773,1382400,by decide,by decide⟩ : ℚ) (⟨248283,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1398_0_0v (by simp) n1398_0_0t1
private theorem n1398_0_0j2 : SpanFeatureComponent (atomOwner ⟨1398,by decide⟩) 121 (⟨837773,1382400,by decide,by decide⟩ : ℚ) (⟨248283,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1398_0_0v (by simp) n1398_0_0t2
private theorem n1398_0_0j3 : SpanFeatureComponent (atomOwner ⟨1398,by decide⟩) 121 (⟨837773,1382400,by decide,by decide⟩ : ℚ) (⟨248283,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1398_0_0v (by simp) n1398_0_0t3
private theorem n1398_0_0j5 : SpanFeatureComponent (atomOwner ⟨1398,by decide⟩) 121 (⟨837773,1382400,by decide,by decide⟩ : ℚ) (⟨248283,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1398_0_0v (by simp) n1398_0_0t5
private theorem n1398_0_0j6 : SpanFeatureComponent (atomOwner ⟨1398,by decide⟩) 121 (⟨837773,1382400,by decide,by decide⟩ : ℚ) (⟨248283,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1398_0_0v (fun _ => activeSpan121) n1398_0_0t6
private theorem n1398_0_0j7 : SpanFeatureComponent (atomOwner ⟨1398,by decide⟩) 121 (⟨837773,1382400,by decide,by decide⟩ : ℚ) (⟨248283,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1398_0_0v (by simp) n1398_0_0t7
private theorem n1398_0_0j8 : SpanFeatureComponent (atomOwner ⟨1398,by decide⟩) 121 (⟨837773,1382400,by decide,by decide⟩ : ℚ) (⟨248283,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1398_0_0v (by simp) n1398_0_0t8
private theorem n1398_0_0j9 : SpanFeatureComponent (atomOwner ⟨1398,by decide⟩) 121 (⟨837773,1382400,by decide,by decide⟩ : ℚ) (⟨248283,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1398_0_0v (by simp) n1398_0_0t9
private theorem n1398_0_0j4 : SpanFeatureComponent (atomOwner ⟨1398,by decide⟩) 121 (⟨837773,1382400,by decide,by decide⟩ : ℚ) (⟨248283,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1398_valid endpointValue1399_valid endpointPass1398_4
private theorem n1398_0_0j10 : SpanFeatureComponent (atomOwner ⟨1398,by decide⟩) 121 (⟨837773,1382400,by decide,by decide⟩ : ℚ) (⟨248283,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1398_valid endpointValue1399_valid endpointPass1398_10
theorem atomReplay1398 : Numerics.SpanFeatureBounds (atomOwner ⟨1398,by decide⟩) (atomSpan ⟨1398,by decide⟩) (atomLeft ⟨1398,by decide⟩) (atomRight ⟨1398,by decide⟩) := by
  have hs : atomSpan ⟨1398,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1398,by decide⟩ = (⟨837773,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1398,by decide⟩ = (⟨248283,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1398_0_0j0
  · exact n1398_0_0j1
  · exact n1398_0_0j2
  · exact n1398_0_0j3
  · exact n1398_0_0j4
  · exact n1398_0_0j5
  · exact n1398_0_0j6
  · exact n1398_0_0j7
  · exact n1398_0_0j8
  · exact n1398_0_0j9
  · exact n1398_0_0j10
private theorem n1399_0_0j0 : SpanFeatureComponent (atomOwner ⟨1399,by decide⟩) 121 (⟨248283,409600,by decide,by decide⟩ : ℚ) (⟨1637,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1399_0_0v (by simp) n1399_0_0t0
private theorem n1399_0_0j1 : SpanFeatureComponent (atomOwner ⟨1399,by decide⟩) 121 (⟨248283,409600,by decide,by decide⟩ : ℚ) (⟨1637,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1399_0_0v (by simp) n1399_0_0t1
private theorem n1399_0_0j2 : SpanFeatureComponent (atomOwner ⟨1399,by decide⟩) 121 (⟨248283,409600,by decide,by decide⟩ : ℚ) (⟨1637,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1399_0_0v (by simp) n1399_0_0t2
private theorem n1399_0_0j3 : SpanFeatureComponent (atomOwner ⟨1399,by decide⟩) 121 (⟨248283,409600,by decide,by decide⟩ : ℚ) (⟨1637,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1399_0_0v (by simp) n1399_0_0t3
private theorem n1399_0_0j5 : SpanFeatureComponent (atomOwner ⟨1399,by decide⟩) 121 (⟨248283,409600,by decide,by decide⟩ : ℚ) (⟨1637,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1399_0_0v (by simp) n1399_0_0t5
private theorem n1399_0_0j6 : SpanFeatureComponent (atomOwner ⟨1399,by decide⟩) 121 (⟨248283,409600,by decide,by decide⟩ : ℚ) (⟨1637,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1399_0_0v (fun _ => activeSpan121) n1399_0_0t6
private theorem n1399_0_0j7 : SpanFeatureComponent (atomOwner ⟨1399,by decide⟩) 121 (⟨248283,409600,by decide,by decide⟩ : ℚ) (⟨1637,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1399_0_0v (by simp) n1399_0_0t7
private theorem n1399_0_0j8 : SpanFeatureComponent (atomOwner ⟨1399,by decide⟩) 121 (⟨248283,409600,by decide,by decide⟩ : ℚ) (⟨1637,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1399_0_0v (by simp) n1399_0_0t8
private theorem n1399_0_0j9 : SpanFeatureComponent (atomOwner ⟨1399,by decide⟩) 121 (⟨248283,409600,by decide,by decide⟩ : ℚ) (⟨1637,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1399_0_0v (by simp) n1399_0_0t9
private theorem n1399_0_0j4 : SpanFeatureComponent (atomOwner ⟨1399,by decide⟩) 121 (⟨248283,409600,by decide,by decide⟩ : ℚ) (⟨1637,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1399_valid endpointValue1400_valid endpointPass1399_4
private theorem n1399_0_0j10 : SpanFeatureComponent (atomOwner ⟨1399,by decide⟩) 121 (⟨248283,409600,by decide,by decide⟩ : ℚ) (⟨1637,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1399_valid endpointValue1400_valid endpointPass1399_10
theorem atomReplay1399 : Numerics.SpanFeatureBounds (atomOwner ⟨1399,by decide⟩) (atomSpan ⟨1399,by decide⟩) (atomLeft ⟨1399,by decide⟩) (atomRight ⟨1399,by decide⟩) := by
  have hs : atomSpan ⟨1399,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1399,by decide⟩ = (⟨248283,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1399,by decide⟩ = (⟨1637,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1399_0_0j0
  · exact n1399_0_0j1
  · exact n1399_0_0j2
  · exact n1399_0_0j3
  · exact n1399_0_0j4
  · exact n1399_0_0j5
  · exact n1399_0_0j6
  · exact n1399_0_0j7
  · exact n1399_0_0j8
  · exact n1399_0_0j9
  · exact n1399_0_0j10
private theorem n1400_0_0j0 : SpanFeatureComponent (atomOwner ⟨1400,by decide⟩) 121 (⟨1637,2700,by decide,by decide⟩ : ℚ) (⟨1986941,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1400_0_0v (by simp) n1400_0_0t0
private theorem n1400_0_0j1 : SpanFeatureComponent (atomOwner ⟨1400,by decide⟩) 121 (⟨1637,2700,by decide,by decide⟩ : ℚ) (⟨1986941,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1400_0_0v (by simp) n1400_0_0t1
private theorem n1400_0_0j2 : SpanFeatureComponent (atomOwner ⟨1400,by decide⟩) 121 (⟨1637,2700,by decide,by decide⟩ : ℚ) (⟨1986941,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1400_0_0v (by simp) n1400_0_0t2
private theorem n1400_0_0j3 : SpanFeatureComponent (atomOwner ⟨1400,by decide⟩) 121 (⟨1637,2700,by decide,by decide⟩ : ℚ) (⟨1986941,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1400_0_0v (by simp) n1400_0_0t3
private theorem n1400_0_0j5 : SpanFeatureComponent (atomOwner ⟨1400,by decide⟩) 121 (⟨1637,2700,by decide,by decide⟩ : ℚ) (⟨1986941,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1400_0_0v (by simp) n1400_0_0t5
private theorem n1400_0_0j6 : SpanFeatureComponent (atomOwner ⟨1400,by decide⟩) 121 (⟨1637,2700,by decide,by decide⟩ : ℚ) (⟨1986941,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1400_0_0v (fun _ => activeSpan121) n1400_0_0t6
private theorem n1400_0_0j7 : SpanFeatureComponent (atomOwner ⟨1400,by decide⟩) 121 (⟨1637,2700,by decide,by decide⟩ : ℚ) (⟨1986941,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1400_0_0v (by simp) n1400_0_0t7
private theorem n1400_0_0j8 : SpanFeatureComponent (atomOwner ⟨1400,by decide⟩) 121 (⟨1637,2700,by decide,by decide⟩ : ℚ) (⟨1986941,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1400_0_0v (by simp) n1400_0_0t8
private theorem n1400_0_0j9 : SpanFeatureComponent (atomOwner ⟨1400,by decide⟩) 121 (⟨1637,2700,by decide,by decide⟩ : ℚ) (⟨1986941,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1400_0_0v (by simp) n1400_0_0t9
private theorem n1400_0_0j4 : SpanFeatureComponent (atomOwner ⟨1400,by decide⟩) 121 (⟨1637,2700,by decide,by decide⟩ : ℚ) (⟨1986941,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1400_valid endpointValue1401_valid endpointPass1400_4
private theorem n1400_0_0j10 : SpanFeatureComponent (atomOwner ⟨1400,by decide⟩) 121 (⟨1637,2700,by decide,by decide⟩ : ℚ) (⟨1986941,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1400_valid endpointValue1401_valid endpointPass1400_10
theorem atomReplay1400 : Numerics.SpanFeatureBounds (atomOwner ⟨1400,by decide⟩) (atomSpan ⟨1400,by decide⟩) (atomLeft ⟨1400,by decide⟩) (atomRight ⟨1400,by decide⟩) := by
  have hs : atomSpan ⟨1400,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1400,by decide⟩ = (⟨1637,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1400,by decide⟩ = (⟨1986941,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1400_0_0j0
  · exact n1400_0_0j1
  · exact n1400_0_0j2
  · exact n1400_0_0j3
  · exact n1400_0_0j4
  · exact n1400_0_0j5
  · exact n1400_0_0j6
  · exact n1400_0_0j7
  · exact n1400_0_0j8
  · exact n1400_0_0j9
  · exact n1400_0_0j10
private theorem n1401_0_0j0 : SpanFeatureComponent (atomOwner ⟨1401,by decide⟩) 121 (⟨1986941,3276800,by decide,by decide⟩ : ℚ) (⟨6706711,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1401_0_0v (by simp) n1401_0_0t0
private theorem n1401_0_0j1 : SpanFeatureComponent (atomOwner ⟨1401,by decide⟩) 121 (⟨1986941,3276800,by decide,by decide⟩ : ℚ) (⟨6706711,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1401_0_0v (by simp) n1401_0_0t1
private theorem n1401_0_0j2 : SpanFeatureComponent (atomOwner ⟨1401,by decide⟩) 121 (⟨1986941,3276800,by decide,by decide⟩ : ℚ) (⟨6706711,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1401_0_0v (by simp) n1401_0_0t2
private theorem n1401_0_0j3 : SpanFeatureComponent (atomOwner ⟨1401,by decide⟩) 121 (⟨1986941,3276800,by decide,by decide⟩ : ℚ) (⟨6706711,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1401_0_0v (by simp) n1401_0_0t3
private theorem n1401_0_0j5 : SpanFeatureComponent (atomOwner ⟨1401,by decide⟩) 121 (⟨1986941,3276800,by decide,by decide⟩ : ℚ) (⟨6706711,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1401_0_0v (by simp) n1401_0_0t5
private theorem n1401_0_0j6 : SpanFeatureComponent (atomOwner ⟨1401,by decide⟩) 121 (⟨1986941,3276800,by decide,by decide⟩ : ℚ) (⟨6706711,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1401_0_0v (fun _ => activeSpan121) n1401_0_0t6
private theorem n1401_0_0j7 : SpanFeatureComponent (atomOwner ⟨1401,by decide⟩) 121 (⟨1986941,3276800,by decide,by decide⟩ : ℚ) (⟨6706711,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1401_0_0v (by simp) n1401_0_0t7
private theorem n1401_0_0j8 : SpanFeatureComponent (atomOwner ⟨1401,by decide⟩) 121 (⟨1986941,3276800,by decide,by decide⟩ : ℚ) (⟨6706711,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1401_0_0v (by simp) n1401_0_0t8
private theorem n1401_0_0j9 : SpanFeatureComponent (atomOwner ⟨1401,by decide⟩) 121 (⟨1986941,3276800,by decide,by decide⟩ : ℚ) (⟨6706711,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1401_0_0v (by simp) n1401_0_0t9
private theorem n1401_0_0j4 : SpanFeatureComponent (atomOwner ⟨1401,by decide⟩) 121 (⟨1986941,3276800,by decide,by decide⟩ : ℚ) (⟨6706711,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1401_valid endpointValue1402_valid endpointPass1401_4
private theorem n1401_0_0j10 : SpanFeatureComponent (atomOwner ⟨1401,by decide⟩) 121 (⟨1986941,3276800,by decide,by decide⟩ : ℚ) (⟨6706711,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1401_valid endpointValue1402_valid endpointPass1401_10
theorem atomReplay1401 : Numerics.SpanFeatureBounds (atomOwner ⟨1401,by decide⟩) (atomSpan ⟨1401,by decide⟩) (atomLeft ⟨1401,by decide⟩) (atomRight ⟨1401,by decide⟩) := by
  have hs : atomSpan ⟨1401,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1401,by decide⟩ = (⟨1986941,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1401,by decide⟩ = (⟨6706711,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1401_0_0j0
  · exact n1401_0_0j1
  · exact n1401_0_0j2
  · exact n1401_0_0j3
  · exact n1401_0_0j4
  · exact n1401_0_0j5
  · exact n1401_0_0j6
  · exact n1401_0_0j7
  · exact n1401_0_0j8
  · exact n1401_0_0j9
  · exact n1401_0_0j10
private theorem n1402_0_0j0 : SpanFeatureComponent (atomOwner ⟨1402,by decide⟩) 121 (⟨6706711,11059200,by decide,by decide⟩ : ℚ) (⟨53660053,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1402_0_0v (by simp) n1402_0_0t0
private theorem n1402_0_0j1 : SpanFeatureComponent (atomOwner ⟨1402,by decide⟩) 121 (⟨6706711,11059200,by decide,by decide⟩ : ℚ) (⟨53660053,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1402_0_0v (by simp) n1402_0_0t1
private theorem n1402_0_0j2 : SpanFeatureComponent (atomOwner ⟨1402,by decide⟩) 121 (⟨6706711,11059200,by decide,by decide⟩ : ℚ) (⟨53660053,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1402_0_0v (by simp) n1402_0_0t2
private theorem n1402_0_0j3 : SpanFeatureComponent (atomOwner ⟨1402,by decide⟩) 121 (⟨6706711,11059200,by decide,by decide⟩ : ℚ) (⟨53660053,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1402_0_0v (by simp) n1402_0_0t3
private theorem n1402_0_0j5 : SpanFeatureComponent (atomOwner ⟨1402,by decide⟩) 121 (⟨6706711,11059200,by decide,by decide⟩ : ℚ) (⟨53660053,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1402_0_0v (by simp) n1402_0_0t5
private theorem n1402_0_0j6 : SpanFeatureComponent (atomOwner ⟨1402,by decide⟩) 121 (⟨6706711,11059200,by decide,by decide⟩ : ℚ) (⟨53660053,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1402_0_0v (fun _ => activeSpan121) n1402_0_0t6
private theorem n1402_0_0j7 : SpanFeatureComponent (atomOwner ⟨1402,by decide⟩) 121 (⟨6706711,11059200,by decide,by decide⟩ : ℚ) (⟨53660053,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1402_0_0v (by simp) n1402_0_0t7
private theorem n1402_0_0j8 : SpanFeatureComponent (atomOwner ⟨1402,by decide⟩) 121 (⟨6706711,11059200,by decide,by decide⟩ : ℚ) (⟨53660053,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1402_0_0v (by simp) n1402_0_0t8
private theorem n1402_0_0j9 : SpanFeatureComponent (atomOwner ⟨1402,by decide⟩) 121 (⟨6706711,11059200,by decide,by decide⟩ : ℚ) (⟨53660053,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1402_0_0v (by simp) n1402_0_0t9
private theorem n1402_0_0j4 : SpanFeatureComponent (atomOwner ⟨1402,by decide⟩) 121 (⟨6706711,11059200,by decide,by decide⟩ : ℚ) (⟨53660053,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1402_valid endpointValue1403_valid endpointPass1402_4
private theorem n1402_0_0j10 : SpanFeatureComponent (atomOwner ⟨1402,by decide⟩) 121 (⟨6706711,11059200,by decide,by decide⟩ : ℚ) (⟨53660053,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1402_valid endpointValue1403_valid endpointPass1402_10
theorem atomReplay1402 : Numerics.SpanFeatureBounds (atomOwner ⟨1402,by decide⟩) (atomSpan ⟨1402,by decide⟩) (atomLeft ⟨1402,by decide⟩) (atomRight ⟨1402,by decide⟩) := by
  have hs : atomSpan ⟨1402,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1402,by decide⟩ = (⟨6706711,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1402,by decide⟩ = (⟨53660053,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1402_0_0j0
  · exact n1402_0_0j1
  · exact n1402_0_0j2
  · exact n1402_0_0j3
  · exact n1402_0_0j4
  · exact n1402_0_0j5
  · exact n1402_0_0j6
  · exact n1402_0_0j7
  · exact n1402_0_0j8
  · exact n1402_0_0j9
  · exact n1402_0_0j10
private theorem n1403_0_0j0 : SpanFeatureComponent (atomOwner ⟨1403,by decide⟩) 121 (⟨53660053,88473600,by decide,by decide⟩ : ℚ) (⟨31057,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1403_0_0v (by simp) n1403_0_0t0
private theorem n1403_0_0j1 : SpanFeatureComponent (atomOwner ⟨1403,by decide⟩) 121 (⟨53660053,88473600,by decide,by decide⟩ : ℚ) (⟨31057,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1403_0_0v (by simp) n1403_0_0t1
private theorem n1403_0_0j2 : SpanFeatureComponent (atomOwner ⟨1403,by decide⟩) 121 (⟨53660053,88473600,by decide,by decide⟩ : ℚ) (⟨31057,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1403_0_0v (by simp) n1403_0_0t2
private theorem n1403_0_0j3 : SpanFeatureComponent (atomOwner ⟨1403,by decide⟩) 121 (⟨53660053,88473600,by decide,by decide⟩ : ℚ) (⟨31057,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1403_0_0v (by simp) n1403_0_0t3
private theorem n1403_0_0j5 : SpanFeatureComponent (atomOwner ⟨1403,by decide⟩) 121 (⟨53660053,88473600,by decide,by decide⟩ : ℚ) (⟨31057,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1403_0_0v (by simp) n1403_0_0t5
private theorem n1403_0_0j6 : SpanFeatureComponent (atomOwner ⟨1403,by decide⟩) 121 (⟨53660053,88473600,by decide,by decide⟩ : ℚ) (⟨31057,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1403_0_0v (fun _ => activeSpan121) n1403_0_0t6
private theorem n1403_0_0j7 : SpanFeatureComponent (atomOwner ⟨1403,by decide⟩) 121 (⟨53660053,88473600,by decide,by decide⟩ : ℚ) (⟨31057,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1403_0_0v (by simp) n1403_0_0t7
private theorem n1403_0_0j8 : SpanFeatureComponent (atomOwner ⟨1403,by decide⟩) 121 (⟨53660053,88473600,by decide,by decide⟩ : ℚ) (⟨31057,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1403_0_0v (by simp) n1403_0_0t8
private theorem n1403_0_0j9 : SpanFeatureComponent (atomOwner ⟨1403,by decide⟩) 121 (⟨53660053,88473600,by decide,by decide⟩ : ℚ) (⟨31057,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1403_0_0v (by simp) n1403_0_0t9
private theorem n1403_0_0j4 : SpanFeatureComponent (atomOwner ⟨1403,by decide⟩) 121 (⟨53660053,88473600,by decide,by decide⟩ : ℚ) (⟨31057,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1403_valid endpointValue1404_valid endpointPass1403_4
private theorem n1403_0_0j10 : SpanFeatureComponent (atomOwner ⟨1403,by decide⟩) 121 (⟨53660053,88473600,by decide,by decide⟩ : ℚ) (⟨31057,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1403_valid endpointValue1404_valid endpointPass1403_10
theorem atomReplay1403 : Numerics.SpanFeatureBounds (atomOwner ⟨1403,by decide⟩) (atomSpan ⟨1403,by decide⟩) (atomLeft ⟨1403,by decide⟩) (atomRight ⟨1403,by decide⟩) := by
  have hs : atomSpan ⟨1403,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1403,by decide⟩ = (⟨53660053,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1403,by decide⟩ = (⟨31057,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1403_0_0j0
  · exact n1403_0_0j1
  · exact n1403_0_0j2
  · exact n1403_0_0j3
  · exact n1403_0_0j4
  · exact n1403_0_0j5
  · exact n1403_0_0j6
  · exact n1403_0_0j7
  · exact n1403_0_0j8
  · exact n1403_0_0j9
  · exact n1403_0_0j10
private theorem n1404_0_0j0 : SpanFeatureComponent (atomOwner ⟨1404,by decide⟩) 121 (⟨31057,51200,by decide,by decide⟩ : ℚ) (⟨53673011,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1404_0_0v (by simp) n1404_0_0t0
private theorem n1404_0_0j1 : SpanFeatureComponent (atomOwner ⟨1404,by decide⟩) 121 (⟨31057,51200,by decide,by decide⟩ : ℚ) (⟨53673011,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1404_0_0v (by simp) n1404_0_0t1
private theorem n1404_0_0j2 : SpanFeatureComponent (atomOwner ⟨1404,by decide⟩) 121 (⟨31057,51200,by decide,by decide⟩ : ℚ) (⟨53673011,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1404_0_0v (by simp) n1404_0_0t2
private theorem n1404_0_0j3 : SpanFeatureComponent (atomOwner ⟨1404,by decide⟩) 121 (⟨31057,51200,by decide,by decide⟩ : ℚ) (⟨53673011,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1404_0_0v (by simp) n1404_0_0t3
private theorem n1404_0_0j5 : SpanFeatureComponent (atomOwner ⟨1404,by decide⟩) 121 (⟨31057,51200,by decide,by decide⟩ : ℚ) (⟨53673011,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1404_0_0v (by simp) n1404_0_0t5
private theorem n1404_0_0j6 : SpanFeatureComponent (atomOwner ⟨1404,by decide⟩) 121 (⟨31057,51200,by decide,by decide⟩ : ℚ) (⟨53673011,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1404_0_0v (fun _ => activeSpan121) n1404_0_0t6
private theorem n1404_0_0j7 : SpanFeatureComponent (atomOwner ⟨1404,by decide⟩) 121 (⟨31057,51200,by decide,by decide⟩ : ℚ) (⟨53673011,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1404_0_0v (by simp) n1404_0_0t7
private theorem n1404_0_0j8 : SpanFeatureComponent (atomOwner ⟨1404,by decide⟩) 121 (⟨31057,51200,by decide,by decide⟩ : ℚ) (⟨53673011,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1404_0_0v (by simp) n1404_0_0t8
private theorem n1404_0_0j9 : SpanFeatureComponent (atomOwner ⟨1404,by decide⟩) 121 (⟨31057,51200,by decide,by decide⟩ : ℚ) (⟨53673011,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1404_0_0v (by simp) n1404_0_0t9
private theorem n1404_0_0j4 : SpanFeatureComponent (atomOwner ⟨1404,by decide⟩) 121 (⟨31057,51200,by decide,by decide⟩ : ℚ) (⟨53673011,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1404_valid endpointValue1405_valid endpointPass1404_4
private theorem n1404_0_0j10 : SpanFeatureComponent (atomOwner ⟨1404,by decide⟩) 121 (⟨31057,51200,by decide,by decide⟩ : ℚ) (⟨53673011,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1404_valid endpointValue1405_valid endpointPass1404_10
theorem atomReplay1404 : Numerics.SpanFeatureBounds (atomOwner ⟨1404,by decide⟩) (atomSpan ⟨1404,by decide⟩) (atomLeft ⟨1404,by decide⟩) (atomRight ⟨1404,by decide⟩) := by
  have hs : atomSpan ⟨1404,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1404,by decide⟩ = (⟨31057,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1404,by decide⟩ = (⟨53673011,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1404_0_0j0
  · exact n1404_0_0j1
  · exact n1404_0_0j2
  · exact n1404_0_0j3
  · exact n1404_0_0j4
  · exact n1404_0_0j5
  · exact n1404_0_0j6
  · exact n1404_0_0j7
  · exact n1404_0_0j8
  · exact n1404_0_0j9
  · exact n1404_0_0j10
private theorem n1405_0_0j0 : SpanFeatureComponent (atomOwner ⟨1405,by decide⟩) 121 (⟨53673011,88473600,by decide,by decide⟩ : ℚ) (⟨6709949,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1405_0_0v (by simp) n1405_0_0t0
private theorem n1405_0_0j1 : SpanFeatureComponent (atomOwner ⟨1405,by decide⟩) 121 (⟨53673011,88473600,by decide,by decide⟩ : ℚ) (⟨6709949,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1405_0_0v (by simp) n1405_0_0t1
private theorem n1405_0_0j2 : SpanFeatureComponent (atomOwner ⟨1405,by decide⟩) 121 (⟨53673011,88473600,by decide,by decide⟩ : ℚ) (⟨6709949,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1405_0_0v (by simp) n1405_0_0t2
private theorem n1405_0_0j3 : SpanFeatureComponent (atomOwner ⟨1405,by decide⟩) 121 (⟨53673011,88473600,by decide,by decide⟩ : ℚ) (⟨6709949,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1405_0_0v (by simp) n1405_0_0t3
private theorem n1405_0_0j5 : SpanFeatureComponent (atomOwner ⟨1405,by decide⟩) 121 (⟨53673011,88473600,by decide,by decide⟩ : ℚ) (⟨6709949,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1405_0_0v (by simp) n1405_0_0t5
private theorem n1405_0_0j6 : SpanFeatureComponent (atomOwner ⟨1405,by decide⟩) 121 (⟨53673011,88473600,by decide,by decide⟩ : ℚ) (⟨6709949,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1405_0_0v (fun _ => activeSpan121) n1405_0_0t6
private theorem n1405_0_0j7 : SpanFeatureComponent (atomOwner ⟨1405,by decide⟩) 121 (⟨53673011,88473600,by decide,by decide⟩ : ℚ) (⟨6709949,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1405_0_0v (by simp) n1405_0_0t7
private theorem n1405_0_0j8 : SpanFeatureComponent (atomOwner ⟨1405,by decide⟩) 121 (⟨53673011,88473600,by decide,by decide⟩ : ℚ) (⟨6709949,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1405_0_0v (by simp) n1405_0_0t8
private theorem n1405_0_0j9 : SpanFeatureComponent (atomOwner ⟨1405,by decide⟩) 121 (⟨53673011,88473600,by decide,by decide⟩ : ℚ) (⟨6709949,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1405_0_0v (by simp) n1405_0_0t9
private theorem n1405_0_0j4 : SpanFeatureComponent (atomOwner ⟨1405,by decide⟩) 121 (⟨53673011,88473600,by decide,by decide⟩ : ℚ) (⟨6709949,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1405_valid endpointValue1406_valid endpointPass1405_4
private theorem n1405_0_0j10 : SpanFeatureComponent (atomOwner ⟨1405,by decide⟩) 121 (⟨53673011,88473600,by decide,by decide⟩ : ℚ) (⟨6709949,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1405_valid endpointValue1406_valid endpointPass1405_10
theorem atomReplay1405 : Numerics.SpanFeatureBounds (atomOwner ⟨1405,by decide⟩) (atomSpan ⟨1405,by decide⟩) (atomLeft ⟨1405,by decide⟩) (atomRight ⟨1405,by decide⟩) := by
  have hs : atomSpan ⟨1405,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1405,by decide⟩ = (⟨53673011,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1405,by decide⟩ = (⟨6709949,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1405_0_0j0
  · exact n1405_0_0j1
  · exact n1405_0_0j2
  · exact n1405_0_0j3
  · exact n1405_0_0j4
  · exact n1405_0_0j5
  · exact n1405_0_0j6
  · exact n1405_0_0j7
  · exact n1405_0_0j8
  · exact n1405_0_0j9
  · exact n1405_0_0j10
private theorem n1406_0_0j0 : SpanFeatureComponent (atomOwner ⟨1406,by decide⟩) 121 (⟨6709949,11059200,by decide,by decide⟩ : ℚ) (⟨1988379,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1406_0_0v (by simp) n1406_0_0t0
private theorem n1406_0_0j1 : SpanFeatureComponent (atomOwner ⟨1406,by decide⟩) 121 (⟨6709949,11059200,by decide,by decide⟩ : ℚ) (⟨1988379,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1406_0_0v (by simp) n1406_0_0t1
private theorem n1406_0_0j2 : SpanFeatureComponent (atomOwner ⟨1406,by decide⟩) 121 (⟨6709949,11059200,by decide,by decide⟩ : ℚ) (⟨1988379,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1406_0_0v (by simp) n1406_0_0t2
private theorem n1406_0_0j3 : SpanFeatureComponent (atomOwner ⟨1406,by decide⟩) 121 (⟨6709949,11059200,by decide,by decide⟩ : ℚ) (⟨1988379,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1406_0_0v (by simp) n1406_0_0t3
private theorem n1406_0_0j5 : SpanFeatureComponent (atomOwner ⟨1406,by decide⟩) 121 (⟨6709949,11059200,by decide,by decide⟩ : ℚ) (⟨1988379,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1406_0_0v (by simp) n1406_0_0t5
private theorem n1406_0_0j6 : SpanFeatureComponent (atomOwner ⟨1406,by decide⟩) 121 (⟨6709949,11059200,by decide,by decide⟩ : ℚ) (⟨1988379,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1406_0_0v (fun _ => activeSpan121) n1406_0_0t6
private theorem n1406_0_0j7 : SpanFeatureComponent (atomOwner ⟨1406,by decide⟩) 121 (⟨6709949,11059200,by decide,by decide⟩ : ℚ) (⟨1988379,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1406_0_0v (by simp) n1406_0_0t7
private theorem n1406_0_0j8 : SpanFeatureComponent (atomOwner ⟨1406,by decide⟩) 121 (⟨6709949,11059200,by decide,by decide⟩ : ℚ) (⟨1988379,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1406_0_0v (by simp) n1406_0_0t8
private theorem n1406_0_0j9 : SpanFeatureComponent (atomOwner ⟨1406,by decide⟩) 121 (⟨6709949,11059200,by decide,by decide⟩ : ℚ) (⟨1988379,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1406_0_0v (by simp) n1406_0_0t9
private theorem n1406_0_0j4 : SpanFeatureComponent (atomOwner ⟨1406,by decide⟩) 121 (⟨6709949,11059200,by decide,by decide⟩ : ℚ) (⟨1988379,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1406_valid endpointValue1407_valid endpointPass1406_4
private theorem n1406_0_0j10 : SpanFeatureComponent (atomOwner ⟨1406,by decide⟩) 121 (⟨6709949,11059200,by decide,by decide⟩ : ℚ) (⟨1988379,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1406_valid endpointValue1407_valid endpointPass1406_10
theorem atomReplay1406 : Numerics.SpanFeatureBounds (atomOwner ⟨1406,by decide⟩) (atomSpan ⟨1406,by decide⟩) (atomLeft ⟨1406,by decide⟩) (atomRight ⟨1406,by decide⟩) := by
  have hs : atomSpan ⟨1406,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1406,by decide⟩ = (⟨6709949,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1406,by decide⟩ = (⟨1988379,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1406_0_0j0
  · exact n1406_0_0j1
  · exact n1406_0_0j2
  · exact n1406_0_0j3
  · exact n1406_0_0j4
  · exact n1406_0_0j5
  · exact n1406_0_0j6
  · exact n1406_0_0j7
  · exact n1406_0_0j8
  · exact n1406_0_0j9
  · exact n1406_0_0j10
private theorem n1407_0_0j0 : SpanFeatureComponent (atomOwner ⟨1407,by decide⟩) 121 (⟨1988379,3276800,by decide,by decide⟩ : ℚ) (⟨104869,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1407_0_0v (by simp) n1407_0_0t0
private theorem n1407_0_0j1 : SpanFeatureComponent (atomOwner ⟨1407,by decide⟩) 121 (⟨1988379,3276800,by decide,by decide⟩ : ℚ) (⟨104869,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1407_0_0v (by simp) n1407_0_0t1
private theorem n1407_0_0j2 : SpanFeatureComponent (atomOwner ⟨1407,by decide⟩) 121 (⟨1988379,3276800,by decide,by decide⟩ : ℚ) (⟨104869,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1407_0_0v (by simp) n1407_0_0t2
private theorem n1407_0_0j3 : SpanFeatureComponent (atomOwner ⟨1407,by decide⟩) 121 (⟨1988379,3276800,by decide,by decide⟩ : ℚ) (⟨104869,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1407_0_0v (by simp) n1407_0_0t3
private theorem n1407_0_0j5 : SpanFeatureComponent (atomOwner ⟨1407,by decide⟩) 121 (⟨1988379,3276800,by decide,by decide⟩ : ℚ) (⟨104869,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1407_0_0v (by simp) n1407_0_0t5
private theorem n1407_0_0j6 : SpanFeatureComponent (atomOwner ⟨1407,by decide⟩) 121 (⟨1988379,3276800,by decide,by decide⟩ : ℚ) (⟨104869,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1407_0_0v (fun _ => activeSpan121) n1407_0_0t6
private theorem n1407_0_0j7 : SpanFeatureComponent (atomOwner ⟨1407,by decide⟩) 121 (⟨1988379,3276800,by decide,by decide⟩ : ℚ) (⟨104869,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1407_0_0v (by simp) n1407_0_0t7
private theorem n1407_0_0j8 : SpanFeatureComponent (atomOwner ⟨1407,by decide⟩) 121 (⟨1988379,3276800,by decide,by decide⟩ : ℚ) (⟨104869,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1407_0_0v (by simp) n1407_0_0t8
private theorem n1407_0_0j9 : SpanFeatureComponent (atomOwner ⟨1407,by decide⟩) 121 (⟨1988379,3276800,by decide,by decide⟩ : ℚ) (⟨104869,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1407_0_0v (by simp) n1407_0_0t9
private theorem n1407_0_0j4 : SpanFeatureComponent (atomOwner ⟨1407,by decide⟩) 121 (⟨1988379,3276800,by decide,by decide⟩ : ℚ) (⟨104869,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1407_valid endpointValue1408_valid endpointPass1407_4
private theorem n1407_0_0j10 : SpanFeatureComponent (atomOwner ⟨1407,by decide⟩) 121 (⟨1988379,3276800,by decide,by decide⟩ : ℚ) (⟨104869,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1407_valid endpointValue1408_valid endpointPass1407_10
theorem atomReplay1407 : Numerics.SpanFeatureBounds (atomOwner ⟨1407,by decide⟩) (atomSpan ⟨1407,by decide⟩) (atomLeft ⟨1407,by decide⟩) (atomRight ⟨1407,by decide⟩) := by
  have hs : atomSpan ⟨1407,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1407,by decide⟩ = (⟨1988379,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1407,by decide⟩ = (⟨104869,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1407_0_0j0
  · exact n1407_0_0j1
  · exact n1407_0_0j2
  · exact n1407_0_0j3
  · exact n1407_0_0j4
  · exact n1407_0_0j5
  · exact n1407_0_0j6
  · exact n1407_0_0j7
  · exact n1407_0_0j8
  · exact n1407_0_0j9
  · exact n1407_0_0j10

theorem replayPart43 : CoversIndices AtomReplayed 1376 1408 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1376 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1376
  · intro h
    exact atomReplay1377
  · intro h
    exact atomReplay1378
  · intro h
    exact atomReplay1379
  · intro h
    exact atomReplay1380
  · intro h
    exact atomReplay1381
  · intro h
    exact atomReplay1382
  · intro h
    exact atomReplay1383
  · intro h
    exact atomReplay1384
  · intro h
    exact atomReplay1385
  · intro h
    exact atomReplay1386
  · intro h
    exact atomReplay1387
  · intro h
    exact atomReplay1388
  · intro h
    exact atomReplay1389
  · intro h
    exact atomReplay1390
  · intro h
    exact atomReplay1391
  · intro h
    exact atomReplay1392
  · intro h
    exact atomReplay1393
  · intro h
    exact atomReplay1394
  · intro h
    exact atomReplay1395
  · intro h
    exact atomReplay1396
  · intro h
    exact atomReplay1397
  · intro h
    exact atomReplay1398
  · intro h
    exact atomReplay1399
  · intro h
    exact atomReplay1400
  · intro h
    exact atomReplay1401
  · intro h
    exact atomReplay1402
  · intro h
    exact atomReplay1403
  · intro h
    exact atomReplay1404
  · intro h
    exact atomReplay1405
  · intro h
    exact atomReplay1406
  · intro h
    exact atomReplay1407
end Frankl.CertificateFeature
