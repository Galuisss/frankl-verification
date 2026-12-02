import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part382
import Frankl.CertificateFeatureReplay.Part380
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12224_0_0j0 : SpanFeatureComponent (atomOwner ⟨12224,by decide⟩) 140 (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) (⟨18476791,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12224_0_0v (by simp) n12224_0_0t0
private theorem n12224_0_0j1 : SpanFeatureComponent (atomOwner ⟨12224,by decide⟩) 140 (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) (⟨18476791,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12224_0_0v (by simp) n12224_0_0t1
private theorem n12224_0_0j2 : SpanFeatureComponent (atomOwner ⟨12224,by decide⟩) 140 (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) (⟨18476791,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12224_0_0v (by simp) n12224_0_0t2
private theorem n12224_0_0j3 : SpanFeatureComponent (atomOwner ⟨12224,by decide⟩) 140 (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) (⟨18476791,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12224_0_0v (by simp) n12224_0_0t3
private theorem n12224_0_0j5 : SpanFeatureComponent (atomOwner ⟨12224,by decide⟩) 140 (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) (⟨18476791,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12224_0_0v (by simp) n12224_0_0t5
private theorem n12224_0_0j6 : SpanFeatureComponent (atomOwner ⟨12224,by decide⟩) 140 (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) (⟨18476791,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12224_0_0v (fun _ => activeSpan140) n12224_0_0t6
private theorem n12224_0_0j7 : SpanFeatureComponent (atomOwner ⟨12224,by decide⟩) 140 (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) (⟨18476791,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12224_0_0v (by simp) n12224_0_0t7
private theorem n12224_0_0j8 : SpanFeatureComponent (atomOwner ⟨12224,by decide⟩) 140 (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) (⟨18476791,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12224_0_0v (by simp) n12224_0_0t8
private theorem n12224_0_0j9 : SpanFeatureComponent (atomOwner ⟨12224,by decide⟩) 140 (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) (⟨18476791,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12224_0_0v (by simp) n12224_0_0t9
private theorem n12224_0_0j4 : SpanFeatureComponent (atomOwner ⟨12224,by decide⟩) 140 (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) (⟨18476791,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12224_valid endpointValue12225_valid endpointPass12224_4
private theorem n12224_0_0j10 : SpanFeatureComponent (atomOwner ⟨12224,by decide⟩) 140 (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) (⟨18476791,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12224_valid endpointValue12225_valid endpointPass12224_10
theorem atomReplay12224 : Numerics.SpanFeatureBounds (atomOwner ⟨12224,by decide⟩) (atomSpan ⟨12224,by decide⟩) (atomLeft ⟨12224,by decide⟩) (atomRight ⟨12224,by decide⟩) := by
  have hs : atomSpan ⟨12224,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12224,by decide⟩ = (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12224,by decide⟩ = (⟨18476791,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12224_0_0j0
  · exact n12224_0_0j1
  · exact n12224_0_0j2
  · exact n12224_0_0j3
  · exact n12224_0_0j4
  · exact n12224_0_0j5
  · exact n12224_0_0j6
  · exact n12224_0_0j7
  · exact n12224_0_0j8
  · exact n12224_0_0j9
  · exact n12224_0_0j10
private theorem n12225_0_0j0 : SpanFeatureComponent (atomOwner ⟨12225,by decide⟩) 140 (⟨18476791,26214400,by decide,by decide⟩ : ℚ) (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12225_0_0v (by simp) n12225_0_0t0
private theorem n12225_0_0j1 : SpanFeatureComponent (atomOwner ⟨12225,by decide⟩) 140 (⟨18476791,26214400,by decide,by decide⟩ : ℚ) (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12225_0_0v (by simp) n12225_0_0t1
private theorem n12225_0_0j2 : SpanFeatureComponent (atomOwner ⟨12225,by decide⟩) 140 (⟨18476791,26214400,by decide,by decide⟩ : ℚ) (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12225_0_0v (by simp) n12225_0_0t2
private theorem n12225_0_0j3 : SpanFeatureComponent (atomOwner ⟨12225,by decide⟩) 140 (⟨18476791,26214400,by decide,by decide⟩ : ℚ) (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12225_0_0v (by simp) n12225_0_0t3
private theorem n12225_0_0j5 : SpanFeatureComponent (atomOwner ⟨12225,by decide⟩) 140 (⟨18476791,26214400,by decide,by decide⟩ : ℚ) (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12225_0_0v (by simp) n12225_0_0t5
private theorem n12225_0_0j6 : SpanFeatureComponent (atomOwner ⟨12225,by decide⟩) 140 (⟨18476791,26214400,by decide,by decide⟩ : ℚ) (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12225_0_0v (fun _ => activeSpan140) n12225_0_0t6
private theorem n12225_0_0j7 : SpanFeatureComponent (atomOwner ⟨12225,by decide⟩) 140 (⟨18476791,26214400,by decide,by decide⟩ : ℚ) (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12225_0_0v (by simp) n12225_0_0t7
private theorem n12225_0_0j8 : SpanFeatureComponent (atomOwner ⟨12225,by decide⟩) 140 (⟨18476791,26214400,by decide,by decide⟩ : ℚ) (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12225_0_0v (by simp) n12225_0_0t8
private theorem n12225_0_0j9 : SpanFeatureComponent (atomOwner ⟨12225,by decide⟩) 140 (⟨18476791,26214400,by decide,by decide⟩ : ℚ) (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12225_0_0v (by simp) n12225_0_0t9
private theorem n12225_0_0j4 : SpanFeatureComponent (atomOwner ⟨12225,by decide⟩) 140 (⟨18476791,26214400,by decide,by decide⟩ : ℚ) (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12225_valid endpointValue12226_valid endpointPass12225_4
private theorem n12225_0_0j10 : SpanFeatureComponent (atomOwner ⟨12225,by decide⟩) 140 (⟨18476791,26214400,by decide,by decide⟩ : ℚ) (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12225_valid endpointValue12226_valid endpointPass12225_10
theorem atomReplay12225 : Numerics.SpanFeatureBounds (atomOwner ⟨12225,by decide⟩) (atomSpan ⟨12225,by decide⟩) (atomLeft ⟨12225,by decide⟩) (atomRight ⟨12225,by decide⟩) := by
  have hs : atomSpan ⟨12225,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12225,by decide⟩ = (⟨18476791,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12225,by decide⟩ = (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12225_0_0j0
  · exact n12225_0_0j1
  · exact n12225_0_0j2
  · exact n12225_0_0j3
  · exact n12225_0_0j4
  · exact n12225_0_0j5
  · exact n12225_0_0j6
  · exact n12225_0_0j7
  · exact n12225_0_0j8
  · exact n12225_0_0j9
  · exact n12225_0_0j10
private theorem n12226_0_0j0 : SpanFeatureComponent (atomOwner ⟨12226,by decide⟩) 140 (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) (⟨7795061,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12226_0_0v (by simp) n12226_0_0t0
private theorem n12226_0_0j1 : SpanFeatureComponent (atomOwner ⟨12226,by decide⟩) 140 (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) (⟨7795061,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12226_0_0v (by simp) n12226_0_0t1
private theorem n12226_0_0j2 : SpanFeatureComponent (atomOwner ⟨12226,by decide⟩) 140 (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) (⟨7795061,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12226_0_0v (by simp) n12226_0_0t2
private theorem n12226_0_0j3 : SpanFeatureComponent (atomOwner ⟨12226,by decide⟩) 140 (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) (⟨7795061,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12226_0_0v (by simp) n12226_0_0t3
private theorem n12226_0_0j5 : SpanFeatureComponent (atomOwner ⟨12226,by decide⟩) 140 (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) (⟨7795061,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12226_0_0v (by simp) n12226_0_0t5
private theorem n12226_0_0j6 : SpanFeatureComponent (atomOwner ⟨12226,by decide⟩) 140 (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) (⟨7795061,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12226_0_0v (fun _ => activeSpan140) n12226_0_0t6
private theorem n12226_0_0j7 : SpanFeatureComponent (atomOwner ⟨12226,by decide⟩) 140 (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) (⟨7795061,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12226_0_0v (by simp) n12226_0_0t7
private theorem n12226_0_0j8 : SpanFeatureComponent (atomOwner ⟨12226,by decide⟩) 140 (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) (⟨7795061,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12226_0_0v (by simp) n12226_0_0t8
private theorem n12226_0_0j9 : SpanFeatureComponent (atomOwner ⟨12226,by decide⟩) 140 (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) (⟨7795061,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12226_0_0v (by simp) n12226_0_0t9
private theorem n12226_0_0j4 : SpanFeatureComponent (atomOwner ⟨12226,by decide⟩) 140 (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) (⟨7795061,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12226_valid endpointValue12227_valid endpointPass12226_4
private theorem n12226_0_0j10 : SpanFeatureComponent (atomOwner ⟨12226,by decide⟩) 140 (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) (⟨7795061,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12226_valid endpointValue12227_valid endpointPass12226_10
theorem atomReplay12226 : Numerics.SpanFeatureBounds (atomOwner ⟨12226,by decide⟩) (atomSpan ⟨12226,by decide⟩) (atomLeft ⟨12226,by decide⟩) (atomRight ⟨12226,by decide⟩) := by
  have hs : atomSpan ⟨12226,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12226,by decide⟩ = (⟨3991029497,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12226,by decide⟩ = (⟨7795061,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12226_0_0j0
  · exact n12226_0_0j1
  · exact n12226_0_0j2
  · exact n12226_0_0j3
  · exact n12226_0_0j4
  · exact n12226_0_0j5
  · exact n12226_0_0j6
  · exact n12226_0_0j7
  · exact n12226_0_0j8
  · exact n12226_0_0j9
  · exact n12226_0_0j10
private theorem n12227_0_0j0 : SpanFeatureComponent (atomOwner ⟨12227,by decide⟩) 140 (⟨7795061,11059200,by decide,by decide⟩ : ℚ) (⟨29563793,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12227_0_0v (by simp) n12227_0_0t0
private theorem n12227_0_0j1 : SpanFeatureComponent (atomOwner ⟨12227,by decide⟩) 140 (⟨7795061,11059200,by decide,by decide⟩ : ℚ) (⟨29563793,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12227_0_0v (by simp) n12227_0_0t1
private theorem n12227_0_0j2 : SpanFeatureComponent (atomOwner ⟨12227,by decide⟩) 140 (⟨7795061,11059200,by decide,by decide⟩ : ℚ) (⟨29563793,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12227_0_0v (by simp) n12227_0_0t2
private theorem n12227_0_0j3 : SpanFeatureComponent (atomOwner ⟨12227,by decide⟩) 140 (⟨7795061,11059200,by decide,by decide⟩ : ℚ) (⟨29563793,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12227_0_0v (by simp) n12227_0_0t3
private theorem n12227_0_0j5 : SpanFeatureComponent (atomOwner ⟨12227,by decide⟩) 140 (⟨7795061,11059200,by decide,by decide⟩ : ℚ) (⟨29563793,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12227_0_0v (by simp) n12227_0_0t5
private theorem n12227_0_0j6 : SpanFeatureComponent (atomOwner ⟨12227,by decide⟩) 140 (⟨7795061,11059200,by decide,by decide⟩ : ℚ) (⟨29563793,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12227_0_0v (fun _ => activeSpan140) n12227_0_0t6
private theorem n12227_0_0j7 : SpanFeatureComponent (atomOwner ⟨12227,by decide⟩) 140 (⟨7795061,11059200,by decide,by decide⟩ : ℚ) (⟨29563793,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12227_0_0v (by simp) n12227_0_0t7
private theorem n12227_0_0j8 : SpanFeatureComponent (atomOwner ⟨12227,by decide⟩) 140 (⟨7795061,11059200,by decide,by decide⟩ : ℚ) (⟨29563793,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12227_0_0v (by simp) n12227_0_0t8
private theorem n12227_0_0j9 : SpanFeatureComponent (atomOwner ⟨12227,by decide⟩) 140 (⟨7795061,11059200,by decide,by decide⟩ : ℚ) (⟨29563793,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12227_0_0v (by simp) n12227_0_0t9
private theorem n12227_0_0j4 : SpanFeatureComponent (atomOwner ⟨12227,by decide⟩) 140 (⟨7795061,11059200,by decide,by decide⟩ : ℚ) (⟨29563793,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12227_valid endpointValue12228_valid endpointPass12227_4
private theorem n12227_0_0j10 : SpanFeatureComponent (atomOwner ⟨12227,by decide⟩) 140 (⟨7795061,11059200,by decide,by decide⟩ : ℚ) (⟨29563793,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12227_valid endpointValue12228_valid endpointPass12227_10
theorem atomReplay12227 : Numerics.SpanFeatureBounds (atomOwner ⟨12227,by decide⟩) (atomSpan ⟨12227,by decide⟩) (atomLeft ⟨12227,by decide⟩) (atomRight ⟨12227,by decide⟩) := by
  have hs : atomSpan ⟨12227,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12227,by decide⟩ = (⟨7795061,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12227,by decide⟩ = (⟨29563793,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12227_0_0j0
  · exact n12227_0_0j1
  · exact n12227_0_0j2
  · exact n12227_0_0j3
  · exact n12227_0_0j4
  · exact n12227_0_0j5
  · exact n12227_0_0j6
  · exact n12227_0_0j7
  · exact n12227_0_0j8
  · exact n12227_0_0j9
  · exact n12227_0_0j10
private theorem n12228_0_0j0 : SpanFeatureComponent (atomOwner ⟨12228,by decide⟩) 140 (⟨29563793,41943040,by decide,by decide⟩ : ℚ) (⟨99778799,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12228_0_0v (by simp) n12228_0_0t0
private theorem n12228_0_0j1 : SpanFeatureComponent (atomOwner ⟨12228,by decide⟩) 140 (⟨29563793,41943040,by decide,by decide⟩ : ℚ) (⟨99778799,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12228_0_0v (by simp) n12228_0_0t1
private theorem n12228_0_0j2 : SpanFeatureComponent (atomOwner ⟨12228,by decide⟩) 140 (⟨29563793,41943040,by decide,by decide⟩ : ℚ) (⟨99778799,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12228_0_0v (by simp) n12228_0_0t2
private theorem n12228_0_0j3 : SpanFeatureComponent (atomOwner ⟨12228,by decide⟩) 140 (⟨29563793,41943040,by decide,by decide⟩ : ℚ) (⟨99778799,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12228_0_0v (by simp) n12228_0_0t3
private theorem n12228_0_0j5 : SpanFeatureComponent (atomOwner ⟨12228,by decide⟩) 140 (⟨29563793,41943040,by decide,by decide⟩ : ℚ) (⟨99778799,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12228_0_0v (by simp) n12228_0_0t5
private theorem n12228_0_0j6 : SpanFeatureComponent (atomOwner ⟨12228,by decide⟩) 140 (⟨29563793,41943040,by decide,by decide⟩ : ℚ) (⟨99778799,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12228_0_0v (fun _ => activeSpan140) n12228_0_0t6
private theorem n12228_0_0j7 : SpanFeatureComponent (atomOwner ⟨12228,by decide⟩) 140 (⟨29563793,41943040,by decide,by decide⟩ : ℚ) (⟨99778799,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12228_0_0v (by simp) n12228_0_0t7
private theorem n12228_0_0j8 : SpanFeatureComponent (atomOwner ⟨12228,by decide⟩) 140 (⟨29563793,41943040,by decide,by decide⟩ : ℚ) (⟨99778799,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12228_0_0v (by simp) n12228_0_0t8
private theorem n12228_0_0j9 : SpanFeatureComponent (atomOwner ⟨12228,by decide⟩) 140 (⟨29563793,41943040,by decide,by decide⟩ : ℚ) (⟨99778799,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12228_0_0v (by simp) n12228_0_0t9
private theorem n12228_0_0j4 : SpanFeatureComponent (atomOwner ⟨12228,by decide⟩) 140 (⟨29563793,41943040,by decide,by decide⟩ : ℚ) (⟨99778799,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12228_valid endpointValue12229_valid endpointPass12228_4
private theorem n12228_0_0j10 : SpanFeatureComponent (atomOwner ⟨12228,by decide⟩) 140 (⟨29563793,41943040,by decide,by decide⟩ : ℚ) (⟨99778799,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12228_valid endpointValue12229_valid endpointPass12228_10
theorem atomReplay12228 : Numerics.SpanFeatureBounds (atomOwner ⟨12228,by decide⟩) (atomSpan ⟨12228,by decide⟩) (atomLeft ⟨12228,by decide⟩) (atomRight ⟨12228,by decide⟩) := by
  have hs : atomSpan ⟨12228,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12228,by decide⟩ = (⟨29563793,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12228,by decide⟩ = (⟨99778799,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12228_0_0j0
  · exact n12228_0_0j1
  · exact n12228_0_0j2
  · exact n12228_0_0j3
  · exact n12228_0_0j4
  · exact n12228_0_0j5
  · exact n12228_0_0j6
  · exact n12228_0_0j7
  · exact n12228_0_0j8
  · exact n12228_0_0j9
  · exact n12228_0_0j10
private theorem n12229_0_0j0 : SpanFeatureComponent (atomOwner ⟨12229,by decide⟩) 140 (⟨99778799,141557760,by decide,by decide⟩ : ℚ) (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12229_0_0v (by simp) n12229_0_0t0
private theorem n12229_0_0j1 : SpanFeatureComponent (atomOwner ⟨12229,by decide⟩) 140 (⟨99778799,141557760,by decide,by decide⟩ : ℚ) (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12229_0_0v (by simp) n12229_0_0t1
private theorem n12229_0_0j2 : SpanFeatureComponent (atomOwner ⟨12229,by decide⟩) 140 (⟨99778799,141557760,by decide,by decide⟩ : ℚ) (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12229_0_0v (by simp) n12229_0_0t2
private theorem n12229_0_0j3 : SpanFeatureComponent (atomOwner ⟨12229,by decide⟩) 140 (⟨99778799,141557760,by decide,by decide⟩ : ℚ) (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12229_0_0v (by simp) n12229_0_0t3
private theorem n12229_0_0j5 : SpanFeatureComponent (atomOwner ⟨12229,by decide⟩) 140 (⟨99778799,141557760,by decide,by decide⟩ : ℚ) (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12229_0_0v (by simp) n12229_0_0t5
private theorem n12229_0_0j6 : SpanFeatureComponent (atomOwner ⟨12229,by decide⟩) 140 (⟨99778799,141557760,by decide,by decide⟩ : ℚ) (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12229_0_0v (fun _ => activeSpan140) n12229_0_0t6
private theorem n12229_0_0j7 : SpanFeatureComponent (atomOwner ⟨12229,by decide⟩) 140 (⟨99778799,141557760,by decide,by decide⟩ : ℚ) (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12229_0_0v (by simp) n12229_0_0t7
private theorem n12229_0_0j8 : SpanFeatureComponent (atomOwner ⟨12229,by decide⟩) 140 (⟨99778799,141557760,by decide,by decide⟩ : ℚ) (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12229_0_0v (by simp) n12229_0_0t8
private theorem n12229_0_0j9 : SpanFeatureComponent (atomOwner ⟨12229,by decide⟩) 140 (⟨99778799,141557760,by decide,by decide⟩ : ℚ) (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12229_0_0v (by simp) n12229_0_0t9
private theorem n12229_0_0j4 : SpanFeatureComponent (atomOwner ⟨12229,by decide⟩) 140 (⟨99778799,141557760,by decide,by decide⟩ : ℚ) (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12229_valid endpointValue12230_valid endpointPass12229_4
private theorem n12229_0_0j10 : SpanFeatureComponent (atomOwner ⟨12229,by decide⟩) 140 (⟨99778799,141557760,by decide,by decide⟩ : ℚ) (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12229_valid endpointValue12230_valid endpointPass12229_10
theorem atomReplay12229 : Numerics.SpanFeatureBounds (atomOwner ⟨12229,by decide⟩) (atomSpan ⟨12229,by decide⟩) (atomLeft ⟨12229,by decide⟩) (atomRight ⟨12229,by decide⟩) := by
  have hs : atomSpan ⟨12229,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12229,by decide⟩ = (⟨99778799,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12229,by decide⟩ = (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12229_0_0j0
  · exact n12229_0_0j1
  · exact n12229_0_0j2
  · exact n12229_0_0j3
  · exact n12229_0_0j4
  · exact n12229_0_0j5
  · exact n12229_0_0j6
  · exact n12229_0_0j7
  · exact n12229_0_0j8
  · exact n12229_0_0j9
  · exact n12229_0_0j10
private theorem n12230_0_0j0 : SpanFeatureComponent (atomOwner ⟨12230,by decide⟩) 140 (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) (⟨2309739,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12230_0_0v (by simp) n12230_0_0t0
private theorem n12230_0_0j1 : SpanFeatureComponent (atomOwner ⟨12230,by decide⟩) 140 (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) (⟨2309739,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12230_0_0v (by simp) n12230_0_0t1
private theorem n12230_0_0j2 : SpanFeatureComponent (atomOwner ⟨12230,by decide⟩) 140 (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) (⟨2309739,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12230_0_0v (by simp) n12230_0_0t2
private theorem n12230_0_0j3 : SpanFeatureComponent (atomOwner ⟨12230,by decide⟩) 140 (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) (⟨2309739,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12230_0_0v (by simp) n12230_0_0t3
private theorem n12230_0_0j5 : SpanFeatureComponent (atomOwner ⟨12230,by decide⟩) 140 (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) (⟨2309739,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12230_0_0v (by simp) n12230_0_0t5
private theorem n12230_0_0j6 : SpanFeatureComponent (atomOwner ⟨12230,by decide⟩) 140 (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) (⟨2309739,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12230_0_0v (fun _ => activeSpan140) n12230_0_0t6
private theorem n12230_0_0j7 : SpanFeatureComponent (atomOwner ⟨12230,by decide⟩) 140 (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) (⟨2309739,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12230_0_0v (by simp) n12230_0_0t7
private theorem n12230_0_0j8 : SpanFeatureComponent (atomOwner ⟨12230,by decide⟩) 140 (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) (⟨2309739,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12230_0_0v (by simp) n12230_0_0t8
private theorem n12230_0_0j9 : SpanFeatureComponent (atomOwner ⟨12230,by decide⟩) 140 (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) (⟨2309739,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12230_0_0v (by simp) n12230_0_0t9
private theorem n12230_0_0j4 : SpanFeatureComponent (atomOwner ⟨12230,by decide⟩) 140 (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) (⟨2309739,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12230_valid endpointValue12231_valid endpointPass12230_4
private theorem n12230_0_0j10 : SpanFeatureComponent (atomOwner ⟨12230,by decide⟩) 140 (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) (⟨2309739,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12230_valid endpointValue12231_valid endpointPass12230_10
theorem atomReplay12230 : Numerics.SpanFeatureBounds (atomOwner ⟨12230,by decide⟩) (atomSpan ⟨12230,by decide⟩) (atomLeft ⟨12230,by decide⟩) (atomRight ⟨12230,by decide⟩) := by
  have hs : atomSpan ⟨12230,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12230,by decide⟩ = (⟨3991190941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12230,by decide⟩ = (⟨2309739,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12230_0_0j0
  · exact n12230_0_0j1
  · exact n12230_0_0j2
  · exact n12230_0_0j3
  · exact n12230_0_0j4
  · exact n12230_0_0j5
  · exact n12230_0_0j6
  · exact n12230_0_0j7
  · exact n12230_0_0j8
  · exact n12230_0_0j9
  · exact n12230_0_0j10
private theorem n12231_0_0j0 : SpanFeatureComponent (atomOwner ⟨12231,by decide⟩) 140 (⟨2309739,3276800,by decide,by decide⟩ : ℚ) (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12231_0_0v (by simp) n12231_0_0t0
private theorem n12231_0_0j1 : SpanFeatureComponent (atomOwner ⟨12231,by decide⟩) 140 (⟨2309739,3276800,by decide,by decide⟩ : ℚ) (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12231_0_0v (by simp) n12231_0_0t1
private theorem n12231_0_0j2 : SpanFeatureComponent (atomOwner ⟨12231,by decide⟩) 140 (⟨2309739,3276800,by decide,by decide⟩ : ℚ) (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12231_0_0v (by simp) n12231_0_0t2
private theorem n12231_0_0j3 : SpanFeatureComponent (atomOwner ⟨12231,by decide⟩) 140 (⟨2309739,3276800,by decide,by decide⟩ : ℚ) (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12231_0_0v (by simp) n12231_0_0t3
private theorem n12231_0_0j5 : SpanFeatureComponent (atomOwner ⟨12231,by decide⟩) 140 (⟨2309739,3276800,by decide,by decide⟩ : ℚ) (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12231_0_0v (by simp) n12231_0_0t5
private theorem n12231_0_0j6 : SpanFeatureComponent (atomOwner ⟨12231,by decide⟩) 140 (⟨2309739,3276800,by decide,by decide⟩ : ℚ) (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12231_0_0v (fun _ => activeSpan140) n12231_0_0t6
private theorem n12231_0_0j7 : SpanFeatureComponent (atomOwner ⟨12231,by decide⟩) 140 (⟨2309739,3276800,by decide,by decide⟩ : ℚ) (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12231_0_0v (by simp) n12231_0_0t7
private theorem n12231_0_0j8 : SpanFeatureComponent (atomOwner ⟨12231,by decide⟩) 140 (⟨2309739,3276800,by decide,by decide⟩ : ℚ) (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12231_0_0v (by simp) n12231_0_0t8
private theorem n12231_0_0j9 : SpanFeatureComponent (atomOwner ⟨12231,by decide⟩) 140 (⟨2309739,3276800,by decide,by decide⟩ : ℚ) (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12231_0_0v (by simp) n12231_0_0t9
private theorem n12231_0_0j4 : SpanFeatureComponent (atomOwner ⟨12231,by decide⟩) 140 (⟨2309739,3276800,by decide,by decide⟩ : ℚ) (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12231_valid endpointValue12232_valid endpointPass12231_4
private theorem n12231_0_0j10 : SpanFeatureComponent (atomOwner ⟨12231,by decide⟩) 140 (⟨2309739,3276800,by decide,by decide⟩ : ℚ) (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12231_valid endpointValue12232_valid endpointPass12231_10
theorem atomReplay12231 : Numerics.SpanFeatureBounds (atomOwner ⟨12231,by decide⟩) (atomSpan ⟨12231,by decide⟩) (atomLeft ⟨12231,by decide⟩) (atomRight ⟨12231,by decide⟩) := by
  have hs : atomSpan ⟨12231,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12231,by decide⟩ = (⟨2309739,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12231,by decide⟩ = (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12231_0_0j0
  · exact n12231_0_0j1
  · exact n12231_0_0j2
  · exact n12231_0_0j3
  · exact n12231_0_0j4
  · exact n12231_0_0j5
  · exact n12231_0_0j6
  · exact n12231_0_0j7
  · exact n12231_0_0j8
  · exact n12231_0_0j9
  · exact n12231_0_0j10
private theorem n12232_0_0j0 : SpanFeatureComponent (atomOwner ⟨12232,by decide⟩) 140 (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) (⟨99782557,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12232_0_0v (by simp) n12232_0_0t0
private theorem n12232_0_0j1 : SpanFeatureComponent (atomOwner ⟨12232,by decide⟩) 140 (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) (⟨99782557,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12232_0_0v (by simp) n12232_0_0t1
private theorem n12232_0_0j2 : SpanFeatureComponent (atomOwner ⟨12232,by decide⟩) 140 (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) (⟨99782557,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12232_0_0v (by simp) n12232_0_0t2
private theorem n12232_0_0j3 : SpanFeatureComponent (atomOwner ⟨12232,by decide⟩) 140 (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) (⟨99782557,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12232_0_0v (by simp) n12232_0_0t3
private theorem n12232_0_0j5 : SpanFeatureComponent (atomOwner ⟨12232,by decide⟩) 140 (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) (⟨99782557,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12232_0_0v (by simp) n12232_0_0t5
private theorem n12232_0_0j6 : SpanFeatureComponent (atomOwner ⟨12232,by decide⟩) 140 (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) (⟨99782557,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12232_0_0v (fun _ => activeSpan140) n12232_0_0t6
private theorem n12232_0_0j7 : SpanFeatureComponent (atomOwner ⟨12232,by decide⟩) 140 (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) (⟨99782557,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12232_0_0v (by simp) n12232_0_0t7
private theorem n12232_0_0j8 : SpanFeatureComponent (atomOwner ⟨12232,by decide⟩) 140 (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) (⟨99782557,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12232_0_0v (by simp) n12232_0_0t8
private theorem n12232_0_0j9 : SpanFeatureComponent (atomOwner ⟨12232,by decide⟩) 140 (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) (⟨99782557,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12232_0_0v (by simp) n12232_0_0t9
private theorem n12232_0_0j4 : SpanFeatureComponent (atomOwner ⟨12232,by decide⟩) 140 (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) (⟨99782557,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12232_valid endpointValue12233_valid endpointPass12232_4
private theorem n12232_0_0j10 : SpanFeatureComponent (atomOwner ⟨12232,by decide⟩) 140 (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) (⟨99782557,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12232_valid endpointValue12233_valid endpointPass12232_10
theorem atomReplay12232 : Numerics.SpanFeatureBounds (atomOwner ⟨12232,by decide⟩) (atomSpan ⟨12232,by decide⟩) (atomLeft ⟨12232,by decide⟩) (atomRight ⟨12232,by decide⟩) := by
  have hs : atomSpan ⟨12232,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12232,by decide⟩ = (⟨3991266107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12232,by decide⟩ = (⟨99782557,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12232_0_0j0
  · exact n12232_0_0j1
  · exact n12232_0_0j2
  · exact n12232_0_0j3
  · exact n12232_0_0j4
  · exact n12232_0_0j5
  · exact n12232_0_0j6
  · exact n12232_0_0j7
  · exact n12232_0_0j8
  · exact n12232_0_0j9
  · exact n12232_0_0j10
private theorem n12233_0_0j0 : SpanFeatureComponent (atomOwner ⟨12233,by decide⟩) 140 (⟨99782557,141557760,by decide,by decide⟩ : ℚ) (⟨29565463,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12233_0_0v (by simp) n12233_0_0t0
private theorem n12233_0_0j1 : SpanFeatureComponent (atomOwner ⟨12233,by decide⟩) 140 (⟨99782557,141557760,by decide,by decide⟩ : ℚ) (⟨29565463,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12233_0_0v (by simp) n12233_0_0t1
private theorem n12233_0_0j2 : SpanFeatureComponent (atomOwner ⟨12233,by decide⟩) 140 (⟨99782557,141557760,by decide,by decide⟩ : ℚ) (⟨29565463,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12233_0_0v (by simp) n12233_0_0t2
private theorem n12233_0_0j3 : SpanFeatureComponent (atomOwner ⟨12233,by decide⟩) 140 (⟨99782557,141557760,by decide,by decide⟩ : ℚ) (⟨29565463,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12233_0_0v (by simp) n12233_0_0t3
private theorem n12233_0_0j5 : SpanFeatureComponent (atomOwner ⟨12233,by decide⟩) 140 (⟨99782557,141557760,by decide,by decide⟩ : ℚ) (⟨29565463,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12233_0_0v (by simp) n12233_0_0t5
private theorem n12233_0_0j6 : SpanFeatureComponent (atomOwner ⟨12233,by decide⟩) 140 (⟨99782557,141557760,by decide,by decide⟩ : ℚ) (⟨29565463,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12233_0_0v (fun _ => activeSpan140) n12233_0_0t6
private theorem n12233_0_0j7 : SpanFeatureComponent (atomOwner ⟨12233,by decide⟩) 140 (⟨99782557,141557760,by decide,by decide⟩ : ℚ) (⟨29565463,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12233_0_0v (by simp) n12233_0_0t7
private theorem n12233_0_0j8 : SpanFeatureComponent (atomOwner ⟨12233,by decide⟩) 140 (⟨99782557,141557760,by decide,by decide⟩ : ℚ) (⟨29565463,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12233_0_0v (by simp) n12233_0_0t8
private theorem n12233_0_0j9 : SpanFeatureComponent (atomOwner ⟨12233,by decide⟩) 140 (⟨99782557,141557760,by decide,by decide⟩ : ℚ) (⟨29565463,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12233_0_0v (by simp) n12233_0_0t9
private theorem n12233_0_0j4 : SpanFeatureComponent (atomOwner ⟨12233,by decide⟩) 140 (⟨99782557,141557760,by decide,by decide⟩ : ℚ) (⟨29565463,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12233_valid endpointValue12234_valid endpointPass12233_4
private theorem n12233_0_0j10 : SpanFeatureComponent (atomOwner ⟨12233,by decide⟩) 140 (⟨99782557,141557760,by decide,by decide⟩ : ℚ) (⟨29565463,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12233_valid endpointValue12234_valid endpointPass12233_10
theorem atomReplay12233 : Numerics.SpanFeatureBounds (atomOwner ⟨12233,by decide⟩) (atomSpan ⟨12233,by decide⟩) (atomLeft ⟨12233,by decide⟩) (atomRight ⟨12233,by decide⟩) := by
  have hs : atomSpan ⟨12233,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12233,by decide⟩ = (⟨99782557,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12233,by decide⟩ = (⟨29565463,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12233_0_0j0
  · exact n12233_0_0j1
  · exact n12233_0_0j2
  · exact n12233_0_0j3
  · exact n12233_0_0j4
  · exact n12233_0_0j5
  · exact n12233_0_0j6
  · exact n12233_0_0j7
  · exact n12233_0_0j8
  · exact n12233_0_0j9
  · exact n12233_0_0j10
private theorem n12234_0_0j0 : SpanFeatureComponent (atomOwner ⟨12234,by decide⟩) 140 (⟨29565463,41943040,by decide,by decide⟩ : ℚ) (⟨121807,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12234_0_0v (by simp) n12234_0_0t0
private theorem n12234_0_0j1 : SpanFeatureComponent (atomOwner ⟨12234,by decide⟩) 140 (⟨29565463,41943040,by decide,by decide⟩ : ℚ) (⟨121807,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12234_0_0v (by simp) n12234_0_0t1
private theorem n12234_0_0j2 : SpanFeatureComponent (atomOwner ⟨12234,by decide⟩) 140 (⟨29565463,41943040,by decide,by decide⟩ : ℚ) (⟨121807,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12234_0_0v (by simp) n12234_0_0t2
private theorem n12234_0_0j3 : SpanFeatureComponent (atomOwner ⟨12234,by decide⟩) 140 (⟨29565463,41943040,by decide,by decide⟩ : ℚ) (⟨121807,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12234_0_0v (by simp) n12234_0_0t3
private theorem n12234_0_0j5 : SpanFeatureComponent (atomOwner ⟨12234,by decide⟩) 140 (⟨29565463,41943040,by decide,by decide⟩ : ℚ) (⟨121807,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12234_0_0v (by simp) n12234_0_0t5
private theorem n12234_0_0j6 : SpanFeatureComponent (atomOwner ⟨12234,by decide⟩) 140 (⟨29565463,41943040,by decide,by decide⟩ : ℚ) (⟨121807,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12234_0_0v (fun _ => activeSpan140) n12234_0_0t6
private theorem n12234_0_0j7 : SpanFeatureComponent (atomOwner ⟨12234,by decide⟩) 140 (⟨29565463,41943040,by decide,by decide⟩ : ℚ) (⟨121807,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12234_0_0v (by simp) n12234_0_0t7
private theorem n12234_0_0j8 : SpanFeatureComponent (atomOwner ⟨12234,by decide⟩) 140 (⟨29565463,41943040,by decide,by decide⟩ : ℚ) (⟨121807,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12234_0_0v (by simp) n12234_0_0t8
private theorem n12234_0_0j9 : SpanFeatureComponent (atomOwner ⟨12234,by decide⟩) 140 (⟨29565463,41943040,by decide,by decide⟩ : ℚ) (⟨121807,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12234_0_0v (by simp) n12234_0_0t9
private theorem n12234_0_0j4 : SpanFeatureComponent (atomOwner ⟨12234,by decide⟩) 140 (⟨29565463,41943040,by decide,by decide⟩ : ℚ) (⟨121807,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12234_valid endpointValue12235_valid endpointPass12234_4
private theorem n12234_0_0j10 : SpanFeatureComponent (atomOwner ⟨12234,by decide⟩) 140 (⟨29565463,41943040,by decide,by decide⟩ : ℚ) (⟨121807,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12234_valid endpointValue12235_valid endpointPass12234_10
theorem atomReplay12234 : Numerics.SpanFeatureBounds (atomOwner ⟨12234,by decide⟩) (atomSpan ⟨12234,by decide⟩) (atomLeft ⟨12234,by decide⟩) (atomRight ⟨12234,by decide⟩) := by
  have hs : atomSpan ⟨12234,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12234,by decide⟩ = (⟨29565463,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12234,by decide⟩ = (⟨121807,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12234_0_0j0
  · exact n12234_0_0j1
  · exact n12234_0_0j2
  · exact n12234_0_0j3
  · exact n12234_0_0j4
  · exact n12234_0_0j5
  · exact n12234_0_0j6
  · exact n12234_0_0j7
  · exact n12234_0_0j8
  · exact n12234_0_0j9
  · exact n12234_0_0j10
private theorem n12235_0_0j0 : SpanFeatureComponent (atomOwner ⟨12235,by decide⟩) 140 (⟨121807,172800,by decide,by decide⟩ : ℚ) (⟨18478877,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12235_0_0v (by simp) n12235_0_0t0
private theorem n12235_0_0j1 : SpanFeatureComponent (atomOwner ⟨12235,by decide⟩) 140 (⟨121807,172800,by decide,by decide⟩ : ℚ) (⟨18478877,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12235_0_0v (by simp) n12235_0_0t1
private theorem n12235_0_0j2 : SpanFeatureComponent (atomOwner ⟨12235,by decide⟩) 140 (⟨121807,172800,by decide,by decide⟩ : ℚ) (⟨18478877,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12235_0_0v (by simp) n12235_0_0t2
private theorem n12235_0_0j3 : SpanFeatureComponent (atomOwner ⟨12235,by decide⟩) 140 (⟨121807,172800,by decide,by decide⟩ : ℚ) (⟨18478877,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12235_0_0v (by simp) n12235_0_0t3
private theorem n12235_0_0j5 : SpanFeatureComponent (atomOwner ⟨12235,by decide⟩) 140 (⟨121807,172800,by decide,by decide⟩ : ℚ) (⟨18478877,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12235_0_0v (by simp) n12235_0_0t5
private theorem n12235_0_0j6 : SpanFeatureComponent (atomOwner ⟨12235,by decide⟩) 140 (⟨121807,172800,by decide,by decide⟩ : ℚ) (⟨18478877,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12235_0_0v (fun _ => activeSpan140) n12235_0_0t6
private theorem n12235_0_0j7 : SpanFeatureComponent (atomOwner ⟨12235,by decide⟩) 140 (⟨121807,172800,by decide,by decide⟩ : ℚ) (⟨18478877,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12235_0_0v (by simp) n12235_0_0t7
private theorem n12235_0_0j8 : SpanFeatureComponent (atomOwner ⟨12235,by decide⟩) 140 (⟨121807,172800,by decide,by decide⟩ : ℚ) (⟨18478877,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12235_0_0v (by simp) n12235_0_0t8
private theorem n12235_0_0j9 : SpanFeatureComponent (atomOwner ⟨12235,by decide⟩) 140 (⟨121807,172800,by decide,by decide⟩ : ℚ) (⟨18478877,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12235_0_0v (by simp) n12235_0_0t9
private theorem n12235_0_0j4 : SpanFeatureComponent (atomOwner ⟨12235,by decide⟩) 140 (⟨121807,172800,by decide,by decide⟩ : ℚ) (⟨18478877,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12235_valid endpointValue12236_valid endpointPass12235_4
private theorem n12235_0_0j10 : SpanFeatureComponent (atomOwner ⟨12235,by decide⟩) 140 (⟨121807,172800,by decide,by decide⟩ : ℚ) (⟨18478877,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12235_valid endpointValue12236_valid endpointPass12235_10
theorem atomReplay12235 : Numerics.SpanFeatureBounds (atomOwner ⟨12235,by decide⟩) (atomSpan ⟨12235,by decide⟩) (atomLeft ⟨12235,by decide⟩) (atomRight ⟨12235,by decide⟩) := by
  have hs : atomSpan ⟨12235,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12235,by decide⟩ = (⟨121807,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12235,by decide⟩ = (⟨18478877,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12235_0_0j0
  · exact n12235_0_0j1
  · exact n12235_0_0j2
  · exact n12235_0_0j3
  · exact n12235_0_0j4
  · exact n12235_0_0j5
  · exact n12235_0_0j6
  · exact n12235_0_0j7
  · exact n12235_0_0j8
  · exact n12235_0_0j9
  · exact n12235_0_0j10
private theorem n12236_0_0j0 : SpanFeatureComponent (atomOwner ⟨12236,by decide⟩) 140 (⟨18478877,26214400,by decide,by decide⟩ : ℚ) (⟨2494687,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12236_0_0v (by simp) n12236_0_0t0
private theorem n12236_0_0j1 : SpanFeatureComponent (atomOwner ⟨12236,by decide⟩) 140 (⟨18478877,26214400,by decide,by decide⟩ : ℚ) (⟨2494687,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12236_0_0v (by simp) n12236_0_0t1
private theorem n12236_0_0j2 : SpanFeatureComponent (atomOwner ⟨12236,by decide⟩) 140 (⟨18478877,26214400,by decide,by decide⟩ : ℚ) (⟨2494687,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12236_0_0v (by simp) n12236_0_0t2
private theorem n12236_0_0j3 : SpanFeatureComponent (atomOwner ⟨12236,by decide⟩) 140 (⟨18478877,26214400,by decide,by decide⟩ : ℚ) (⟨2494687,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12236_0_0v (by simp) n12236_0_0t3
private theorem n12236_0_0j5 : SpanFeatureComponent (atomOwner ⟨12236,by decide⟩) 140 (⟨18478877,26214400,by decide,by decide⟩ : ℚ) (⟨2494687,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12236_0_0v (by simp) n12236_0_0t5
private theorem n12236_0_0j6 : SpanFeatureComponent (atomOwner ⟨12236,by decide⟩) 140 (⟨18478877,26214400,by decide,by decide⟩ : ℚ) (⟨2494687,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12236_0_0v (fun _ => activeSpan140) n12236_0_0t6
private theorem n12236_0_0j7 : SpanFeatureComponent (atomOwner ⟨12236,by decide⟩) 140 (⟨18478877,26214400,by decide,by decide⟩ : ℚ) (⟨2494687,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12236_0_0v (by simp) n12236_0_0t7
private theorem n12236_0_0j8 : SpanFeatureComponent (atomOwner ⟨12236,by decide⟩) 140 (⟨18478877,26214400,by decide,by decide⟩ : ℚ) (⟨2494687,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12236_0_0v (by simp) n12236_0_0t8
private theorem n12236_0_0j9 : SpanFeatureComponent (atomOwner ⟨12236,by decide⟩) 140 (⟨18478877,26214400,by decide,by decide⟩ : ℚ) (⟨2494687,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12236_0_0v (by simp) n12236_0_0t9
private theorem n12236_0_0j4 : SpanFeatureComponent (atomOwner ⟨12236,by decide⟩) 140 (⟨18478877,26214400,by decide,by decide⟩ : ℚ) (⟨2494687,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12236_valid endpointValue12237_valid endpointPass12236_4
private theorem n12236_0_0j10 : SpanFeatureComponent (atomOwner ⟨12236,by decide⟩) 140 (⟨18478877,26214400,by decide,by decide⟩ : ℚ) (⟨2494687,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12236_valid endpointValue12237_valid endpointPass12236_10
theorem atomReplay12236 : Numerics.SpanFeatureBounds (atomOwner ⟨12236,by decide⟩) (atomSpan ⟨12236,by decide⟩) (atomLeft ⟨12236,by decide⟩) (atomRight ⟨12236,by decide⟩) := by
  have hs : atomSpan ⟨12236,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12236,by decide⟩ = (⟨18478877,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12236,by decide⟩ = (⟨2494687,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12236_0_0j0
  · exact n12236_0_0j1
  · exact n12236_0_0j2
  · exact n12236_0_0j3
  · exact n12236_0_0j4
  · exact n12236_0_0j5
  · exact n12236_0_0j6
  · exact n12236_0_0j7
  · exact n12236_0_0j8
  · exact n12236_0_0j9
  · exact n12236_0_0j10
private theorem n12237_0_0j0 : SpanFeatureComponent (atomOwner ⟨12237,by decide⟩) 140 (⟨2494687,3538944,by decide,by decide⟩ : ℚ) (⟨498944629,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12237_0_0v (by simp) n12237_0_0t0
private theorem n12237_0_0j1 : SpanFeatureComponent (atomOwner ⟨12237,by decide⟩) 140 (⟨2494687,3538944,by decide,by decide⟩ : ℚ) (⟨498944629,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12237_0_0v (by simp) n12237_0_0t1
private theorem n12237_0_0j2 : SpanFeatureComponent (atomOwner ⟨12237,by decide⟩) 140 (⟨2494687,3538944,by decide,by decide⟩ : ℚ) (⟨498944629,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12237_0_0v (by simp) n12237_0_0t2
private theorem n12237_0_0j3 : SpanFeatureComponent (atomOwner ⟨12237,by decide⟩) 140 (⟨2494687,3538944,by decide,by decide⟩ : ℚ) (⟨498944629,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12237_0_0v (by simp) n12237_0_0t3
private theorem n12237_0_0j5 : SpanFeatureComponent (atomOwner ⟨12237,by decide⟩) 140 (⟨2494687,3538944,by decide,by decide⟩ : ℚ) (⟨498944629,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12237_0_0v (by simp) n12237_0_0t5
private theorem n12237_0_0j6 : SpanFeatureComponent (atomOwner ⟨12237,by decide⟩) 140 (⟨2494687,3538944,by decide,by decide⟩ : ℚ) (⟨498944629,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12237_0_0v (fun _ => activeSpan140) n12237_0_0t6
private theorem n12237_0_0j7 : SpanFeatureComponent (atomOwner ⟨12237,by decide⟩) 140 (⟨2494687,3538944,by decide,by decide⟩ : ℚ) (⟨498944629,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12237_0_0v (by simp) n12237_0_0t7
private theorem n12237_0_0j8 : SpanFeatureComponent (atomOwner ⟨12237,by decide⟩) 140 (⟨2494687,3538944,by decide,by decide⟩ : ℚ) (⟨498944629,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12237_0_0v (by simp) n12237_0_0t8
private theorem n12237_0_0j9 : SpanFeatureComponent (atomOwner ⟨12237,by decide⟩) 140 (⟨2494687,3538944,by decide,by decide⟩ : ℚ) (⟨498944629,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12237_0_0v (by simp) n12237_0_0t9
private theorem n12237_0_0j4 : SpanFeatureComponent (atomOwner ⟨12237,by decide⟩) 140 (⟨2494687,3538944,by decide,by decide⟩ : ℚ) (⟨498944629,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12237_valid endpointValue12238_valid endpointPass12237_4
private theorem n12237_0_0j10 : SpanFeatureComponent (atomOwner ⟨12237,by decide⟩) 140 (⟨2494687,3538944,by decide,by decide⟩ : ℚ) (⟨498944629,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12237_valid endpointValue12238_valid endpointPass12237_10
theorem atomReplay12237 : Numerics.SpanFeatureBounds (atomOwner ⟨12237,by decide⟩) (atomSpan ⟨12237,by decide⟩) (atomLeft ⟨12237,by decide⟩) (atomRight ⟨12237,by decide⟩) := by
  have hs : atomSpan ⟨12237,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12237,by decide⟩ = (⟨2494687,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12237,by decide⟩ = (⟨498944629,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12237_0_0j0
  · exact n12237_0_0j1
  · exact n12237_0_0j2
  · exact n12237_0_0j3
  · exact n12237_0_0j4
  · exact n12237_0_0j5
  · exact n12237_0_0j6
  · exact n12237_0_0j7
  · exact n12237_0_0j8
  · exact n12237_0_0j9
  · exact n12237_0_0j10
private theorem n12238_0_0j0 : SpanFeatureComponent (atomOwner ⟨12238,by decide⟩) 140 (⟨498944629,707788800,by decide,by decide⟩ : ℚ) (⟨57749,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12238_0_0v (by simp) n12238_0_0t0
private theorem n12238_0_0j1 : SpanFeatureComponent (atomOwner ⟨12238,by decide⟩) 140 (⟨498944629,707788800,by decide,by decide⟩ : ℚ) (⟨57749,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12238_0_0v (by simp) n12238_0_0t1
private theorem n12238_0_0j2 : SpanFeatureComponent (atomOwner ⟨12238,by decide⟩) 140 (⟨498944629,707788800,by decide,by decide⟩ : ℚ) (⟨57749,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12238_0_0v (by simp) n12238_0_0t2
private theorem n12238_0_0j3 : SpanFeatureComponent (atomOwner ⟨12238,by decide⟩) 140 (⟨498944629,707788800,by decide,by decide⟩ : ℚ) (⟨57749,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12238_0_0v (by simp) n12238_0_0t3
private theorem n12238_0_0j5 : SpanFeatureComponent (atomOwner ⟨12238,by decide⟩) 140 (⟨498944629,707788800,by decide,by decide⟩ : ℚ) (⟨57749,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12238_0_0v (by simp) n12238_0_0t5
private theorem n12238_0_0j6 : SpanFeatureComponent (atomOwner ⟨12238,by decide⟩) 140 (⟨498944629,707788800,by decide,by decide⟩ : ℚ) (⟨57749,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12238_0_0v (fun _ => activeSpan140) n12238_0_0t6
private theorem n12238_0_0j7 : SpanFeatureComponent (atomOwner ⟨12238,by decide⟩) 140 (⟨498944629,707788800,by decide,by decide⟩ : ℚ) (⟨57749,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12238_0_0v (by simp) n12238_0_0t7
private theorem n12238_0_0j8 : SpanFeatureComponent (atomOwner ⟨12238,by decide⟩) 140 (⟨498944629,707788800,by decide,by decide⟩ : ℚ) (⟨57749,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12238_0_0v (by simp) n12238_0_0t8
private theorem n12238_0_0j9 : SpanFeatureComponent (atomOwner ⟨12238,by decide⟩) 140 (⟨498944629,707788800,by decide,by decide⟩ : ℚ) (⟨57749,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12238_0_0v (by simp) n12238_0_0t9
private theorem n12238_0_0j4 : SpanFeatureComponent (atomOwner ⟨12238,by decide⟩) 140 (⟨498944629,707788800,by decide,by decide⟩ : ℚ) (⟨57749,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12238_valid endpointValue12239_valid endpointPass12238_4
private theorem n12238_0_0j10 : SpanFeatureComponent (atomOwner ⟨12238,by decide⟩) 140 (⟨498944629,707788800,by decide,by decide⟩ : ℚ) (⟨57749,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12238_valid endpointValue12239_valid endpointPass12238_10
theorem atomReplay12238 : Numerics.SpanFeatureBounds (atomOwner ⟨12238,by decide⟩) (atomSpan ⟨12238,by decide⟩) (atomLeft ⟨12238,by decide⟩) (atomRight ⟨12238,by decide⟩) := by
  have hs : atomSpan ⟨12238,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12238,by decide⟩ = (⟨498944629,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12238,by decide⟩ = (⟨57749,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12238_0_0j0
  · exact n12238_0_0j1
  · exact n12238_0_0j2
  · exact n12238_0_0j3
  · exact n12238_0_0j4
  · exact n12238_0_0j5
  · exact n12238_0_0j6
  · exact n12238_0_0j7
  · exact n12238_0_0j8
  · exact n12238_0_0j9
  · exact n12238_0_0j10
private theorem n12239_0_0j0 : SpanFeatureComponent (atomOwner ⟨12239,by decide⟩) 140 (⟨57749,81920,by decide,by decide⟩ : ℚ) (⟨498957587,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12239_0_0v (by simp) n12239_0_0t0
private theorem n12239_0_0j1 : SpanFeatureComponent (atomOwner ⟨12239,by decide⟩) 140 (⟨57749,81920,by decide,by decide⟩ : ℚ) (⟨498957587,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12239_0_0v (by simp) n12239_0_0t1
private theorem n12239_0_0j2 : SpanFeatureComponent (atomOwner ⟨12239,by decide⟩) 140 (⟨57749,81920,by decide,by decide⟩ : ℚ) (⟨498957587,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12239_0_0v (by simp) n12239_0_0t2
private theorem n12239_0_0j3 : SpanFeatureComponent (atomOwner ⟨12239,by decide⟩) 140 (⟨57749,81920,by decide,by decide⟩ : ℚ) (⟨498957587,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12239_0_0v (by simp) n12239_0_0t3
private theorem n12239_0_0j5 : SpanFeatureComponent (atomOwner ⟨12239,by decide⟩) 140 (⟨57749,81920,by decide,by decide⟩ : ℚ) (⟨498957587,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12239_0_0v (by simp) n12239_0_0t5
private theorem n12239_0_0j6 : SpanFeatureComponent (atomOwner ⟨12239,by decide⟩) 140 (⟨57749,81920,by decide,by decide⟩ : ℚ) (⟨498957587,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12239_0_0v (fun _ => activeSpan140) n12239_0_0t6
private theorem n12239_0_0j7 : SpanFeatureComponent (atomOwner ⟨12239,by decide⟩) 140 (⟨57749,81920,by decide,by decide⟩ : ℚ) (⟨498957587,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12239_0_0v (by simp) n12239_0_0t7
private theorem n12239_0_0j8 : SpanFeatureComponent (atomOwner ⟨12239,by decide⟩) 140 (⟨57749,81920,by decide,by decide⟩ : ℚ) (⟨498957587,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12239_0_0v (by simp) n12239_0_0t8
private theorem n12239_0_0j9 : SpanFeatureComponent (atomOwner ⟨12239,by decide⟩) 140 (⟨57749,81920,by decide,by decide⟩ : ℚ) (⟨498957587,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12239_0_0v (by simp) n12239_0_0t9
private theorem n12239_0_0j4 : SpanFeatureComponent (atomOwner ⟨12239,by decide⟩) 140 (⟨57749,81920,by decide,by decide⟩ : ℚ) (⟨498957587,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12239_valid endpointValue12240_valid endpointPass12239_4
private theorem n12239_0_0j10 : SpanFeatureComponent (atomOwner ⟨12239,by decide⟩) 140 (⟨57749,81920,by decide,by decide⟩ : ℚ) (⟨498957587,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12239_valid endpointValue12240_valid endpointPass12239_10
theorem atomReplay12239 : Numerics.SpanFeatureBounds (atomOwner ⟨12239,by decide⟩) (atomSpan ⟨12239,by decide⟩) (atomLeft ⟨12239,by decide⟩) (atomRight ⟨12239,by decide⟩) := by
  have hs : atomSpan ⟨12239,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12239,by decide⟩ = (⟨57749,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12239,by decide⟩ = (⟨498957587,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12239_0_0j0
  · exact n12239_0_0j1
  · exact n12239_0_0j2
  · exact n12239_0_0j3
  · exact n12239_0_0j4
  · exact n12239_0_0j5
  · exact n12239_0_0j6
  · exact n12239_0_0j7
  · exact n12239_0_0j8
  · exact n12239_0_0j9
  · exact n12239_0_0j10
private theorem n12240_0_0j0 : SpanFeatureComponent (atomOwner ⟨12240,by decide⟩) 140 (⟨498957587,707788800,by decide,by decide⟩ : ℚ) (⟨62370413,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12240_0_0v (by simp) n12240_0_0t0
private theorem n12240_0_0j1 : SpanFeatureComponent (atomOwner ⟨12240,by decide⟩) 140 (⟨498957587,707788800,by decide,by decide⟩ : ℚ) (⟨62370413,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12240_0_0v (by simp) n12240_0_0t1
private theorem n12240_0_0j2 : SpanFeatureComponent (atomOwner ⟨12240,by decide⟩) 140 (⟨498957587,707788800,by decide,by decide⟩ : ℚ) (⟨62370413,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12240_0_0v (by simp) n12240_0_0t2
private theorem n12240_0_0j3 : SpanFeatureComponent (atomOwner ⟨12240,by decide⟩) 140 (⟨498957587,707788800,by decide,by decide⟩ : ℚ) (⟨62370413,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12240_0_0v (by simp) n12240_0_0t3
private theorem n12240_0_0j5 : SpanFeatureComponent (atomOwner ⟨12240,by decide⟩) 140 (⟨498957587,707788800,by decide,by decide⟩ : ℚ) (⟨62370413,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12240_0_0v (by simp) n12240_0_0t5
private theorem n12240_0_0j6 : SpanFeatureComponent (atomOwner ⟨12240,by decide⟩) 140 (⟨498957587,707788800,by decide,by decide⟩ : ℚ) (⟨62370413,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12240_0_0v (fun _ => activeSpan140) n12240_0_0t6
private theorem n12240_0_0j7 : SpanFeatureComponent (atomOwner ⟨12240,by decide⟩) 140 (⟨498957587,707788800,by decide,by decide⟩ : ℚ) (⟨62370413,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12240_0_0v (by simp) n12240_0_0t7
private theorem n12240_0_0j8 : SpanFeatureComponent (atomOwner ⟨12240,by decide⟩) 140 (⟨498957587,707788800,by decide,by decide⟩ : ℚ) (⟨62370413,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12240_0_0v (by simp) n12240_0_0t8
private theorem n12240_0_0j9 : SpanFeatureComponent (atomOwner ⟨12240,by decide⟩) 140 (⟨498957587,707788800,by decide,by decide⟩ : ℚ) (⟨62370413,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12240_0_0v (by simp) n12240_0_0t9
private theorem n12240_0_0j4 : SpanFeatureComponent (atomOwner ⟨12240,by decide⟩) 140 (⟨498957587,707788800,by decide,by decide⟩ : ℚ) (⟨62370413,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12240_valid endpointValue12241_valid endpointPass12240_4
private theorem n12240_0_0j10 : SpanFeatureComponent (atomOwner ⟨12240,by decide⟩) 140 (⟨498957587,707788800,by decide,by decide⟩ : ℚ) (⟨62370413,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12240_valid endpointValue12241_valid endpointPass12240_10
theorem atomReplay12240 : Numerics.SpanFeatureBounds (atomOwner ⟨12240,by decide⟩) (atomSpan ⟨12240,by decide⟩) (atomLeft ⟨12240,by decide⟩) (atomRight ⟨12240,by decide⟩) := by
  have hs : atomSpan ⟨12240,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12240,by decide⟩ = (⟨498957587,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12240,by decide⟩ = (⟨62370413,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12240_0_0j0
  · exact n12240_0_0j1
  · exact n12240_0_0j2
  · exact n12240_0_0j3
  · exact n12240_0_0j4
  · exact n12240_0_0j5
  · exact n12240_0_0j6
  · exact n12240_0_0j7
  · exact n12240_0_0j8
  · exact n12240_0_0j9
  · exact n12240_0_0j10
private theorem n12241_0_0j0 : SpanFeatureComponent (atomOwner ⟨12241,by decide⟩) 140 (⟨62370413,88473600,by decide,by decide⟩ : ℚ) (⟨3696063,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12241_0_0v (by simp) n12241_0_0t0
private theorem n12241_0_0j1 : SpanFeatureComponent (atomOwner ⟨12241,by decide⟩) 140 (⟨62370413,88473600,by decide,by decide⟩ : ℚ) (⟨3696063,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12241_0_0v (by simp) n12241_0_0t1
private theorem n12241_0_0j2 : SpanFeatureComponent (atomOwner ⟨12241,by decide⟩) 140 (⟨62370413,88473600,by decide,by decide⟩ : ℚ) (⟨3696063,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12241_0_0v (by simp) n12241_0_0t2
private theorem n12241_0_0j3 : SpanFeatureComponent (atomOwner ⟨12241,by decide⟩) 140 (⟨62370413,88473600,by decide,by decide⟩ : ℚ) (⟨3696063,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12241_0_0v (by simp) n12241_0_0t3
private theorem n12241_0_0j5 : SpanFeatureComponent (atomOwner ⟨12241,by decide⟩) 140 (⟨62370413,88473600,by decide,by decide⟩ : ℚ) (⟨3696063,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12241_0_0v (by simp) n12241_0_0t5
private theorem n12241_0_0j6 : SpanFeatureComponent (atomOwner ⟨12241,by decide⟩) 140 (⟨62370413,88473600,by decide,by decide⟩ : ℚ) (⟨3696063,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12241_0_0v (fun _ => activeSpan140) n12241_0_0t6
private theorem n12241_0_0j7 : SpanFeatureComponent (atomOwner ⟨12241,by decide⟩) 140 (⟨62370413,88473600,by decide,by decide⟩ : ℚ) (⟨3696063,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12241_0_0v (by simp) n12241_0_0t7
private theorem n12241_0_0j8 : SpanFeatureComponent (atomOwner ⟨12241,by decide⟩) 140 (⟨62370413,88473600,by decide,by decide⟩ : ℚ) (⟨3696063,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12241_0_0v (by simp) n12241_0_0t8
private theorem n12241_0_0j9 : SpanFeatureComponent (atomOwner ⟨12241,by decide⟩) 140 (⟨62370413,88473600,by decide,by decide⟩ : ℚ) (⟨3696063,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12241_0_0v (by simp) n12241_0_0t9
private theorem n12241_0_0j4 : SpanFeatureComponent (atomOwner ⟨12241,by decide⟩) 140 (⟨62370413,88473600,by decide,by decide⟩ : ℚ) (⟨3696063,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12241_valid endpointValue12242_valid endpointPass12241_4
private theorem n12241_0_0j10 : SpanFeatureComponent (atomOwner ⟨12241,by decide⟩) 140 (⟨62370413,88473600,by decide,by decide⟩ : ℚ) (⟨3696063,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12241_valid endpointValue12242_valid endpointPass12241_10
theorem atomReplay12241 : Numerics.SpanFeatureBounds (atomOwner ⟨12241,by decide⟩) (atomSpan ⟨12241,by decide⟩) (atomLeft ⟨12241,by decide⟩) (atomRight ⟨12241,by decide⟩) := by
  have hs : atomSpan ⟨12241,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12241,by decide⟩ = (⟨62370413,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12241,by decide⟩ = (⟨3696063,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12241_0_0j0
  · exact n12241_0_0j1
  · exact n12241_0_0j2
  · exact n12241_0_0j3
  · exact n12241_0_0j4
  · exact n12241_0_0j5
  · exact n12241_0_0j6
  · exact n12241_0_0j7
  · exact n12241_0_0j8
  · exact n12241_0_0j9
  · exact n12241_0_0j10
private theorem n12242_0_0j0 : SpanFeatureComponent (atomOwner ⟨12242,by decide⟩) 140 (⟨3696063,5242880,by decide,by decide⟩ : ℚ) (⟨974557,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12242_0_0v (by simp) n12242_0_0t0
private theorem n12242_0_0j1 : SpanFeatureComponent (atomOwner ⟨12242,by decide⟩) 140 (⟨3696063,5242880,by decide,by decide⟩ : ℚ) (⟨974557,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12242_0_0v (by simp) n12242_0_0t1
private theorem n12242_0_0j2 : SpanFeatureComponent (atomOwner ⟨12242,by decide⟩) 140 (⟨3696063,5242880,by decide,by decide⟩ : ℚ) (⟨974557,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12242_0_0v (by simp) n12242_0_0t2
private theorem n12242_0_0j3 : SpanFeatureComponent (atomOwner ⟨12242,by decide⟩) 140 (⟨3696063,5242880,by decide,by decide⟩ : ℚ) (⟨974557,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12242_0_0v (by simp) n12242_0_0t3
private theorem n12242_0_0j5 : SpanFeatureComponent (atomOwner ⟨12242,by decide⟩) 140 (⟨3696063,5242880,by decide,by decide⟩ : ℚ) (⟨974557,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12242_0_0v (by simp) n12242_0_0t5
private theorem n12242_0_0j6 : SpanFeatureComponent (atomOwner ⟨12242,by decide⟩) 140 (⟨3696063,5242880,by decide,by decide⟩ : ℚ) (⟨974557,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12242_0_0v (fun _ => activeSpan140) n12242_0_0t6
private theorem n12242_0_0j7 : SpanFeatureComponent (atomOwner ⟨12242,by decide⟩) 140 (⟨3696063,5242880,by decide,by decide⟩ : ℚ) (⟨974557,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12242_0_0v (by simp) n12242_0_0t7
private theorem n12242_0_0j8 : SpanFeatureComponent (atomOwner ⟨12242,by decide⟩) 140 (⟨3696063,5242880,by decide,by decide⟩ : ℚ) (⟨974557,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12242_0_0v (by simp) n12242_0_0t8
private theorem n12242_0_0j9 : SpanFeatureComponent (atomOwner ⟨12242,by decide⟩) 140 (⟨3696063,5242880,by decide,by decide⟩ : ℚ) (⟨974557,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12242_0_0v (by simp) n12242_0_0t9
private theorem n12242_0_0j4 : SpanFeatureComponent (atomOwner ⟨12242,by decide⟩) 140 (⟨3696063,5242880,by decide,by decide⟩ : ℚ) (⟨974557,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12242_valid endpointValue12243_valid endpointPass12242_4
private theorem n12242_0_0j10 : SpanFeatureComponent (atomOwner ⟨12242,by decide⟩) 140 (⟨3696063,5242880,by decide,by decide⟩ : ℚ) (⟨974557,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12242_valid endpointValue12243_valid endpointPass12242_10
theorem atomReplay12242 : Numerics.SpanFeatureBounds (atomOwner ⟨12242,by decide⟩) (atomSpan ⟨12242,by decide⟩) (atomLeft ⟨12242,by decide⟩) (atomRight ⟨12242,by decide⟩) := by
  have hs : atomSpan ⟨12242,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12242,by decide⟩ = (⟨3696063,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12242,by decide⟩ = (⟨974557,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12242_0_0j0
  · exact n12242_0_0j1
  · exact n12242_0_0j2
  · exact n12242_0_0j3
  · exact n12242_0_0j4
  · exact n12242_0_0j5
  · exact n12242_0_0j6
  · exact n12242_0_0j7
  · exact n12242_0_0j8
  · exact n12242_0_0j9
  · exact n12242_0_0j10
private theorem n12243_0_0j0 : SpanFeatureComponent (atomOwner ⟨12243,by decide⟩) 140 (⟨974557,1382400,by decide,by decide⟩ : ℚ) (⟨2310097,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12243_0_0v (by simp) n12243_0_0t0
private theorem n12243_0_0j1 : SpanFeatureComponent (atomOwner ⟨12243,by decide⟩) 140 (⟨974557,1382400,by decide,by decide⟩ : ℚ) (⟨2310097,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12243_0_0v (by simp) n12243_0_0t1
private theorem n12243_0_0j2 : SpanFeatureComponent (atomOwner ⟨12243,by decide⟩) 140 (⟨974557,1382400,by decide,by decide⟩ : ℚ) (⟨2310097,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12243_0_0v (by simp) n12243_0_0t2
private theorem n12243_0_0j3 : SpanFeatureComponent (atomOwner ⟨12243,by decide⟩) 140 (⟨974557,1382400,by decide,by decide⟩ : ℚ) (⟨2310097,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12243_0_0v (by simp) n12243_0_0t3
private theorem n12243_0_0j5 : SpanFeatureComponent (atomOwner ⟨12243,by decide⟩) 140 (⟨974557,1382400,by decide,by decide⟩ : ℚ) (⟨2310097,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12243_0_0v (by simp) n12243_0_0t5
private theorem n12243_0_0j6 : SpanFeatureComponent (atomOwner ⟨12243,by decide⟩) 140 (⟨974557,1382400,by decide,by decide⟩ : ℚ) (⟨2310097,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12243_0_0v (fun _ => activeSpan140) n12243_0_0t6
private theorem n12243_0_0j7 : SpanFeatureComponent (atomOwner ⟨12243,by decide⟩) 140 (⟨974557,1382400,by decide,by decide⟩ : ℚ) (⟨2310097,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12243_0_0v (by simp) n12243_0_0t7
private theorem n12243_0_0j8 : SpanFeatureComponent (atomOwner ⟨12243,by decide⟩) 140 (⟨974557,1382400,by decide,by decide⟩ : ℚ) (⟨2310097,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12243_0_0v (by simp) n12243_0_0t8
private theorem n12243_0_0j9 : SpanFeatureComponent (atomOwner ⟨12243,by decide⟩) 140 (⟨974557,1382400,by decide,by decide⟩ : ℚ) (⟨2310097,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12243_0_0v (by simp) n12243_0_0t9
private theorem n12243_0_0j4 : SpanFeatureComponent (atomOwner ⟨12243,by decide⟩) 140 (⟨974557,1382400,by decide,by decide⟩ : ℚ) (⟨2310097,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12243_valid endpointValue12244_valid endpointPass12243_4
private theorem n12243_0_0j10 : SpanFeatureComponent (atomOwner ⟨12243,by decide⟩) 140 (⟨974557,1382400,by decide,by decide⟩ : ℚ) (⟨2310097,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12243_valid endpointValue12244_valid endpointPass12243_10
theorem atomReplay12243 : Numerics.SpanFeatureBounds (atomOwner ⟨12243,by decide⟩) (atomSpan ⟨12243,by decide⟩) (atomLeft ⟨12243,by decide⟩) (atomRight ⟨12243,by decide⟩) := by
  have hs : atomSpan ⟨12243,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12243,by decide⟩ = (⟨974557,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12243,by decide⟩ = (⟨2310097,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12243_0_0j0
  · exact n12243_0_0j1
  · exact n12243_0_0j2
  · exact n12243_0_0j3
  · exact n12243_0_0j4
  · exact n12243_0_0j5
  · exact n12243_0_0j6
  · exact n12243_0_0j7
  · exact n12243_0_0j8
  · exact n12243_0_0j9
  · exact n12243_0_0j10
private theorem n12244_0_0j0 : SpanFeatureComponent (atomOwner ⟨12244,by decide⟩) 140 (⟨2310097,3276800,by decide,by decide⟩ : ℚ) (⟨1559333,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12244_0_0v (by simp) n12244_0_0t0
private theorem n12244_0_0j1 : SpanFeatureComponent (atomOwner ⟨12244,by decide⟩) 140 (⟨2310097,3276800,by decide,by decide⟩ : ℚ) (⟨1559333,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12244_0_0v (by simp) n12244_0_0t1
private theorem n12244_0_0j2 : SpanFeatureComponent (atomOwner ⟨12244,by decide⟩) 140 (⟨2310097,3276800,by decide,by decide⟩ : ℚ) (⟨1559333,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12244_0_0v (by simp) n12244_0_0t2
private theorem n12244_0_0j3 : SpanFeatureComponent (atomOwner ⟨12244,by decide⟩) 140 (⟨2310097,3276800,by decide,by decide⟩ : ℚ) (⟨1559333,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12244_0_0v (by simp) n12244_0_0t3
private theorem n12244_0_0j5 : SpanFeatureComponent (atomOwner ⟨12244,by decide⟩) 140 (⟨2310097,3276800,by decide,by decide⟩ : ℚ) (⟨1559333,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12244_0_0v (by simp) n12244_0_0t5
private theorem n12244_0_0j6 : SpanFeatureComponent (atomOwner ⟨12244,by decide⟩) 140 (⟨2310097,3276800,by decide,by decide⟩ : ℚ) (⟨1559333,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12244_0_0v (fun _ => activeSpan140) n12244_0_0t6
private theorem n12244_0_0j7 : SpanFeatureComponent (atomOwner ⟨12244,by decide⟩) 140 (⟨2310097,3276800,by decide,by decide⟩ : ℚ) (⟨1559333,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12244_0_0v (by simp) n12244_0_0t7
private theorem n12244_0_0j8 : SpanFeatureComponent (atomOwner ⟨12244,by decide⟩) 140 (⟨2310097,3276800,by decide,by decide⟩ : ℚ) (⟨1559333,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12244_0_0v (by simp) n12244_0_0t8
private theorem n12244_0_0j9 : SpanFeatureComponent (atomOwner ⟨12244,by decide⟩) 140 (⟨2310097,3276800,by decide,by decide⟩ : ℚ) (⟨1559333,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12244_0_0v (by simp) n12244_0_0t9
private theorem n12244_0_0j4 : SpanFeatureComponent (atomOwner ⟨12244,by decide⟩) 140 (⟨2310097,3276800,by decide,by decide⟩ : ℚ) (⟨1559333,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12244_valid endpointValue12245_valid endpointPass12244_4
private theorem n12244_0_0j10 : SpanFeatureComponent (atomOwner ⟨12244,by decide⟩) 140 (⟨2310097,3276800,by decide,by decide⟩ : ℚ) (⟨1559333,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12244_valid endpointValue12245_valid endpointPass12244_10
theorem atomReplay12244 : Numerics.SpanFeatureBounds (atomOwner ⟨12244,by decide⟩) (atomSpan ⟨12244,by decide⟩) (atomLeft ⟨12244,by decide⟩) (atomRight ⟨12244,by decide⟩) := by
  have hs : atomSpan ⟨12244,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12244,by decide⟩ = (⟨2310097,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12244,by decide⟩ = (⟨1559333,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12244_0_0j0
  · exact n12244_0_0j1
  · exact n12244_0_0j2
  · exact n12244_0_0j3
  · exact n12244_0_0j4
  · exact n12244_0_0j5
  · exact n12244_0_0j6
  · exact n12244_0_0j7
  · exact n12244_0_0j8
  · exact n12244_0_0j9
  · exact n12244_0_0j10
private theorem n12245_0_0j0 : SpanFeatureComponent (atomOwner ⟨12245,by decide⟩) 140 (⟨1559333,2211840,by decide,by decide⟩ : ℚ) (⟨141,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12245_0_0v (by simp) n12245_0_0t0
private theorem n12245_0_0j1 : SpanFeatureComponent (atomOwner ⟨12245,by decide⟩) 140 (⟨1559333,2211840,by decide,by decide⟩ : ℚ) (⟨141,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12245_0_0v (by simp) n12245_0_0t1
private theorem n12245_0_0j2 : SpanFeatureComponent (atomOwner ⟨12245,by decide⟩) 140 (⟨1559333,2211840,by decide,by decide⟩ : ℚ) (⟨141,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12245_0_0v (by simp) n12245_0_0t2
private theorem n12245_0_0j3 : SpanFeatureComponent (atomOwner ⟨12245,by decide⟩) 140 (⟨1559333,2211840,by decide,by decide⟩ : ℚ) (⟨141,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12245_0_0v (by simp) n12245_0_0t3
private theorem n12245_0_0j5 : SpanFeatureComponent (atomOwner ⟨12245,by decide⟩) 140 (⟨1559333,2211840,by decide,by decide⟩ : ℚ) (⟨141,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12245_0_0v (by simp) n12245_0_0t5
private theorem n12245_0_0j6 : SpanFeatureComponent (atomOwner ⟨12245,by decide⟩) 140 (⟨1559333,2211840,by decide,by decide⟩ : ℚ) (⟨141,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12245_0_0v (fun _ => activeSpan140) n12245_0_0t6
private theorem n12245_0_0j7 : SpanFeatureComponent (atomOwner ⟨12245,by decide⟩) 140 (⟨1559333,2211840,by decide,by decide⟩ : ℚ) (⟨141,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12245_0_0v (by simp) n12245_0_0t7
private theorem n12245_0_0j8 : SpanFeatureComponent (atomOwner ⟨12245,by decide⟩) 140 (⟨1559333,2211840,by decide,by decide⟩ : ℚ) (⟨141,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12245_0_0v (by simp) n12245_0_0t8
private theorem n12245_0_0j9 : SpanFeatureComponent (atomOwner ⟨12245,by decide⟩) 140 (⟨1559333,2211840,by decide,by decide⟩ : ℚ) (⟨141,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12245_0_0v (by simp) n12245_0_0t9
private theorem n12245_0_0j4 : SpanFeatureComponent (atomOwner ⟨12245,by decide⟩) 140 (⟨1559333,2211840,by decide,by decide⟩ : ℚ) (⟨141,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12245_valid endpointValue12246_valid endpointPass12245_4
private theorem n12245_0_0j10 : SpanFeatureComponent (atomOwner ⟨12245,by decide⟩) 140 (⟨1559333,2211840,by decide,by decide⟩ : ℚ) (⟨141,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12245_valid endpointValue12246_valid endpointPass12245_10
theorem atomReplay12245 : Numerics.SpanFeatureBounds (atomOwner ⟨12245,by decide⟩) (atomSpan ⟨12245,by decide⟩) (atomLeft ⟨12245,by decide⟩) (atomRight ⟨12245,by decide⟩) := by
  have hs : atomSpan ⟨12245,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12245,by decide⟩ = (⟨1559333,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12245,by decide⟩ = (⟨141,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12245_0_0j0
  · exact n12245_0_0j1
  · exact n12245_0_0j2
  · exact n12245_0_0j3
  · exact n12245_0_0j4
  · exact n12245_0_0j5
  · exact n12245_0_0j6
  · exact n12245_0_0j7
  · exact n12245_0_0j8
  · exact n12245_0_0j9
  · exact n12245_0_0j10
private theorem n12246_0_0j0 : SpanFeatureComponent (atomOwner ⟨12246,by decide⟩) 141 (⟨141,200,by decide,by decide⟩ : ℚ) (⟨7796807,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12246_0_0v (by simp) n12246_0_0t0
private theorem n12246_0_0j1 : SpanFeatureComponent (atomOwner ⟨12246,by decide⟩) 141 (⟨141,200,by decide,by decide⟩ : ℚ) (⟨7796807,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12246_0_0v (by simp) n12246_0_0t1
private theorem n12246_0_0j2 : SpanFeatureComponent (atomOwner ⟨12246,by decide⟩) 141 (⟨141,200,by decide,by decide⟩ : ℚ) (⟨7796807,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12246_0_0v (by simp) n12246_0_0t2
private theorem n12246_0_0j3 : SpanFeatureComponent (atomOwner ⟨12246,by decide⟩) 141 (⟨141,200,by decide,by decide⟩ : ℚ) (⟨7796807,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12246_0_0v (by simp) n12246_0_0t3
private theorem n12246_0_0j5 : SpanFeatureComponent (atomOwner ⟨12246,by decide⟩) 141 (⟨141,200,by decide,by decide⟩ : ℚ) (⟨7796807,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12246_0_0v (by simp) n12246_0_0t5
private theorem n12246_0_0j6 : SpanFeatureComponent (atomOwner ⟨12246,by decide⟩) 141 (⟨141,200,by decide,by decide⟩ : ℚ) (⟨7796807,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12246_0_0v (fun _ => activeSpan141) n12246_0_0t6
private theorem n12246_0_0j7 : SpanFeatureComponent (atomOwner ⟨12246,by decide⟩) 141 (⟨141,200,by decide,by decide⟩ : ℚ) (⟨7796807,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12246_0_0v (by simp) n12246_0_0t7
private theorem n12246_0_0j8 : SpanFeatureComponent (atomOwner ⟨12246,by decide⟩) 141 (⟨141,200,by decide,by decide⟩ : ℚ) (⟨7796807,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12246_0_0v (by simp) n12246_0_0t8
private theorem n12246_0_0j9 : SpanFeatureComponent (atomOwner ⟨12246,by decide⟩) 141 (⟨141,200,by decide,by decide⟩ : ℚ) (⟨7796807,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12246_0_0v (by simp) n12246_0_0t9
private theorem n12246_0_0j4 : SpanFeatureComponent (atomOwner ⟨12246,by decide⟩) 141 (⟨141,200,by decide,by decide⟩ : ℚ) (⟨7796807,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12246_valid endpointValue12247_valid endpointPass12246_4
private theorem n12246_0_0j10 : SpanFeatureComponent (atomOwner ⟨12246,by decide⟩) 141 (⟨141,200,by decide,by decide⟩ : ℚ) (⟨7796807,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12246_valid endpointValue12247_valid endpointPass12246_10
theorem atomReplay12246 : Numerics.SpanFeatureBounds (atomOwner ⟨12246,by decide⟩) (atomSpan ⟨12246,by decide⟩) (atomLeft ⟨12246,by decide⟩) (atomRight ⟨12246,by decide⟩) := by
  have hs : atomSpan ⟨12246,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12246,by decide⟩ = (⟨141,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12246,by decide⟩ = (⟨7796807,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12246_0_0j0
  · exact n12246_0_0j1
  · exact n12246_0_0j2
  · exact n12246_0_0j3
  · exact n12246_0_0j4
  · exact n12246_0_0j5
  · exact n12246_0_0j6
  · exact n12246_0_0j7
  · exact n12246_0_0j8
  · exact n12246_0_0j9
  · exact n12246_0_0j10
private theorem n12247_0_0j0 : SpanFeatureComponent (atomOwner ⟨12247,by decide⟩) 141 (⟨7796807,11059200,by decide,by decide⟩ : ℚ) (⟨2310191,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12247_0_0v (by simp) n12247_0_0t0
private theorem n12247_0_0j1 : SpanFeatureComponent (atomOwner ⟨12247,by decide⟩) 141 (⟨7796807,11059200,by decide,by decide⟩ : ℚ) (⟨2310191,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12247_0_0v (by simp) n12247_0_0t1
private theorem n12247_0_0j2 : SpanFeatureComponent (atomOwner ⟨12247,by decide⟩) 141 (⟨7796807,11059200,by decide,by decide⟩ : ℚ) (⟨2310191,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12247_0_0v (by simp) n12247_0_0t2
private theorem n12247_0_0j3 : SpanFeatureComponent (atomOwner ⟨12247,by decide⟩) 141 (⟨7796807,11059200,by decide,by decide⟩ : ℚ) (⟨2310191,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12247_0_0v (by simp) n12247_0_0t3
private theorem n12247_0_0j5 : SpanFeatureComponent (atomOwner ⟨12247,by decide⟩) 141 (⟨7796807,11059200,by decide,by decide⟩ : ℚ) (⟨2310191,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12247_0_0v (by simp) n12247_0_0t5
private theorem n12247_0_0j6 : SpanFeatureComponent (atomOwner ⟨12247,by decide⟩) 141 (⟨7796807,11059200,by decide,by decide⟩ : ℚ) (⟨2310191,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12247_0_0v (fun _ => activeSpan141) n12247_0_0t6
private theorem n12247_0_0j7 : SpanFeatureComponent (atomOwner ⟨12247,by decide⟩) 141 (⟨7796807,11059200,by decide,by decide⟩ : ℚ) (⟨2310191,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12247_0_0v (by simp) n12247_0_0t7
private theorem n12247_0_0j8 : SpanFeatureComponent (atomOwner ⟨12247,by decide⟩) 141 (⟨7796807,11059200,by decide,by decide⟩ : ℚ) (⟨2310191,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12247_0_0v (by simp) n12247_0_0t8
private theorem n12247_0_0j9 : SpanFeatureComponent (atomOwner ⟨12247,by decide⟩) 141 (⟨7796807,11059200,by decide,by decide⟩ : ℚ) (⟨2310191,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12247_0_0v (by simp) n12247_0_0t9
private theorem n12247_0_0j4 : SpanFeatureComponent (atomOwner ⟨12247,by decide⟩) 141 (⟨7796807,11059200,by decide,by decide⟩ : ℚ) (⟨2310191,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12247_valid endpointValue12248_valid endpointPass12247_4
private theorem n12247_0_0j10 : SpanFeatureComponent (atomOwner ⟨12247,by decide⟩) 141 (⟨7796807,11059200,by decide,by decide⟩ : ℚ) (⟨2310191,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12247_valid endpointValue12248_valid endpointPass12247_10
theorem atomReplay12247 : Numerics.SpanFeatureBounds (atomOwner ⟨12247,by decide⟩) (atomSpan ⟨12247,by decide⟩) (atomLeft ⟨12247,by decide⟩) (atomRight ⟨12247,by decide⟩) := by
  have hs : atomSpan ⟨12247,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12247,by decide⟩ = (⟨7796807,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12247,by decide⟩ = (⟨2310191,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12247_0_0j0
  · exact n12247_0_0j1
  · exact n12247_0_0j2
  · exact n12247_0_0j3
  · exact n12247_0_0j4
  · exact n12247_0_0j5
  · exact n12247_0_0j6
  · exact n12247_0_0j7
  · exact n12247_0_0j8
  · exact n12247_0_0j9
  · exact n12247_0_0j10
private theorem n12248_0_0j0 : SpanFeatureComponent (atomOwner ⟨12248,by decide⟩) 141 (⟨2310191,3276800,by decide,by decide⟩ : ℚ) (⟨974627,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12248_0_0v (by simp) n12248_0_0t0
private theorem n12248_0_0j1 : SpanFeatureComponent (atomOwner ⟨12248,by decide⟩) 141 (⟨2310191,3276800,by decide,by decide⟩ : ℚ) (⟨974627,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12248_0_0v (by simp) n12248_0_0t1
private theorem n12248_0_0j2 : SpanFeatureComponent (atomOwner ⟨12248,by decide⟩) 141 (⟨2310191,3276800,by decide,by decide⟩ : ℚ) (⟨974627,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12248_0_0v (by simp) n12248_0_0t2
private theorem n12248_0_0j3 : SpanFeatureComponent (atomOwner ⟨12248,by decide⟩) 141 (⟨2310191,3276800,by decide,by decide⟩ : ℚ) (⟨974627,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12248_0_0v (by simp) n12248_0_0t3
private theorem n12248_0_0j5 : SpanFeatureComponent (atomOwner ⟨12248,by decide⟩) 141 (⟨2310191,3276800,by decide,by decide⟩ : ℚ) (⟨974627,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12248_0_0v (by simp) n12248_0_0t5
private theorem n12248_0_0j6 : SpanFeatureComponent (atomOwner ⟨12248,by decide⟩) 141 (⟨2310191,3276800,by decide,by decide⟩ : ℚ) (⟨974627,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12248_0_0v (fun _ => activeSpan141) n12248_0_0t6
private theorem n12248_0_0j7 : SpanFeatureComponent (atomOwner ⟨12248,by decide⟩) 141 (⟨2310191,3276800,by decide,by decide⟩ : ℚ) (⟨974627,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12248_0_0v (by simp) n12248_0_0t7
private theorem n12248_0_0j8 : SpanFeatureComponent (atomOwner ⟨12248,by decide⟩) 141 (⟨2310191,3276800,by decide,by decide⟩ : ℚ) (⟨974627,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12248_0_0v (by simp) n12248_0_0t8
private theorem n12248_0_0j9 : SpanFeatureComponent (atomOwner ⟨12248,by decide⟩) 141 (⟨2310191,3276800,by decide,by decide⟩ : ℚ) (⟨974627,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12248_0_0v (by simp) n12248_0_0t9
private theorem n12248_0_0j4 : SpanFeatureComponent (atomOwner ⟨12248,by decide⟩) 141 (⟨2310191,3276800,by decide,by decide⟩ : ℚ) (⟨974627,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12248_valid endpointValue12249_valid endpointPass12248_4
private theorem n12248_0_0j10 : SpanFeatureComponent (atomOwner ⟨12248,by decide⟩) 141 (⟨2310191,3276800,by decide,by decide⟩ : ℚ) (⟨974627,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12248_valid endpointValue12249_valid endpointPass12248_10
theorem atomReplay12248 : Numerics.SpanFeatureBounds (atomOwner ⟨12248,by decide⟩) (atomSpan ⟨12248,by decide⟩) (atomLeft ⟨12248,by decide⟩) (atomRight ⟨12248,by decide⟩) := by
  have hs : atomSpan ⟨12248,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12248,by decide⟩ = (⟨2310191,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12248,by decide⟩ = (⟨974627,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12248_0_0j0
  · exact n12248_0_0j1
  · exact n12248_0_0j2
  · exact n12248_0_0j3
  · exact n12248_0_0j4
  · exact n12248_0_0j5
  · exact n12248_0_0j6
  · exact n12248_0_0j7
  · exact n12248_0_0j8
  · exact n12248_0_0j9
  · exact n12248_0_0j10
private theorem n12249_0_0j0 : SpanFeatureComponent (atomOwner ⟨12249,by decide⟩) 141 (⟨974627,1382400,by decide,by decide⟩ : ℚ) (⟨18481989,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12249_0_0v (by simp) n12249_0_0t0
private theorem n12249_0_0j1 : SpanFeatureComponent (atomOwner ⟨12249,by decide⟩) 141 (⟨974627,1382400,by decide,by decide⟩ : ℚ) (⟨18481989,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12249_0_0v (by simp) n12249_0_0t1
private theorem n12249_0_0j2 : SpanFeatureComponent (atomOwner ⟨12249,by decide⟩) 141 (⟨974627,1382400,by decide,by decide⟩ : ℚ) (⟨18481989,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12249_0_0v (by simp) n12249_0_0t2
private theorem n12249_0_0j3 : SpanFeatureComponent (atomOwner ⟨12249,by decide⟩) 141 (⟨974627,1382400,by decide,by decide⟩ : ℚ) (⟨18481989,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12249_0_0v (by simp) n12249_0_0t3
private theorem n12249_0_0j5 : SpanFeatureComponent (atomOwner ⟨12249,by decide⟩) 141 (⟨974627,1382400,by decide,by decide⟩ : ℚ) (⟨18481989,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12249_0_0v (by simp) n12249_0_0t5
private theorem n12249_0_0j6 : SpanFeatureComponent (atomOwner ⟨12249,by decide⟩) 141 (⟨974627,1382400,by decide,by decide⟩ : ℚ) (⟨18481989,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12249_0_0v (fun _ => activeSpan141) n12249_0_0t6
private theorem n12249_0_0j7 : SpanFeatureComponent (atomOwner ⟨12249,by decide⟩) 141 (⟨974627,1382400,by decide,by decide⟩ : ℚ) (⟨18481989,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12249_0_0v (by simp) n12249_0_0t7
private theorem n12249_0_0j8 : SpanFeatureComponent (atomOwner ⟨12249,by decide⟩) 141 (⟨974627,1382400,by decide,by decide⟩ : ℚ) (⟨18481989,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12249_0_0v (by simp) n12249_0_0t8
private theorem n12249_0_0j9 : SpanFeatureComponent (atomOwner ⟨12249,by decide⟩) 141 (⟨974627,1382400,by decide,by decide⟩ : ℚ) (⟨18481989,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12249_0_0v (by simp) n12249_0_0t9
private theorem n12249_0_0j4 : SpanFeatureComponent (atomOwner ⟨12249,by decide⟩) 141 (⟨974627,1382400,by decide,by decide⟩ : ℚ) (⟨18481989,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12249_valid endpointValue12250_valid endpointPass12249_4
private theorem n12249_0_0j10 : SpanFeatureComponent (atomOwner ⟨12249,by decide⟩) 141 (⟨974627,1382400,by decide,by decide⟩ : ℚ) (⟨18481989,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12249_valid endpointValue12250_valid endpointPass12249_10
theorem atomReplay12249 : Numerics.SpanFeatureBounds (atomOwner ⟨12249,by decide⟩) (atomSpan ⟨12249,by decide⟩) (atomLeft ⟨12249,by decide⟩) (atomRight ⟨12249,by decide⟩) := by
  have hs : atomSpan ⟨12249,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12249,by decide⟩ = (⟨974627,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12249,by decide⟩ = (⟨18481989,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12249_0_0j0
  · exact n12249_0_0j1
  · exact n12249_0_0j2
  · exact n12249_0_0j3
  · exact n12249_0_0j4
  · exact n12249_0_0j5
  · exact n12249_0_0j6
  · exact n12249_0_0j7
  · exact n12249_0_0j8
  · exact n12249_0_0j9
  · exact n12249_0_0j10
private theorem n12250_0_0j0 : SpanFeatureComponent (atomOwner ⟨12250,by decide⟩) 141 (⟨18481989,26214400,by decide,by decide⟩ : ℚ) (⟨62377363,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12250_0_0v (by simp) n12250_0_0t0
private theorem n12250_0_0j1 : SpanFeatureComponent (atomOwner ⟨12250,by decide⟩) 141 (⟨18481989,26214400,by decide,by decide⟩ : ℚ) (⟨62377363,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12250_0_0v (by simp) n12250_0_0t1
private theorem n12250_0_0j2 : SpanFeatureComponent (atomOwner ⟨12250,by decide⟩) 141 (⟨18481989,26214400,by decide,by decide⟩ : ℚ) (⟨62377363,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12250_0_0v (by simp) n12250_0_0t2
private theorem n12250_0_0j3 : SpanFeatureComponent (atomOwner ⟨12250,by decide⟩) 141 (⟨18481989,26214400,by decide,by decide⟩ : ℚ) (⟨62377363,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12250_0_0v (by simp) n12250_0_0t3
private theorem n12250_0_0j5 : SpanFeatureComponent (atomOwner ⟨12250,by decide⟩) 141 (⟨18481989,26214400,by decide,by decide⟩ : ℚ) (⟨62377363,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12250_0_0v (by simp) n12250_0_0t5
private theorem n12250_0_0j6 : SpanFeatureComponent (atomOwner ⟨12250,by decide⟩) 141 (⟨18481989,26214400,by decide,by decide⟩ : ℚ) (⟨62377363,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12250_0_0v (fun _ => activeSpan141) n12250_0_0t6
private theorem n12250_0_0j7 : SpanFeatureComponent (atomOwner ⟨12250,by decide⟩) 141 (⟨18481989,26214400,by decide,by decide⟩ : ℚ) (⟨62377363,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12250_0_0v (by simp) n12250_0_0t7
private theorem n12250_0_0j8 : SpanFeatureComponent (atomOwner ⟨12250,by decide⟩) 141 (⟨18481989,26214400,by decide,by decide⟩ : ℚ) (⟨62377363,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12250_0_0v (by simp) n12250_0_0t8
private theorem n12250_0_0j9 : SpanFeatureComponent (atomOwner ⟨12250,by decide⟩) 141 (⟨18481989,26214400,by decide,by decide⟩ : ℚ) (⟨62377363,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12250_0_0v (by simp) n12250_0_0t9
private theorem n12250_0_0j4 : SpanFeatureComponent (atomOwner ⟨12250,by decide⟩) 141 (⟨18481989,26214400,by decide,by decide⟩ : ℚ) (⟨62377363,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12250_valid endpointValue12251_valid endpointPass12250_4
private theorem n12250_0_0j10 : SpanFeatureComponent (atomOwner ⟨12250,by decide⟩) 141 (⟨18481989,26214400,by decide,by decide⟩ : ℚ) (⟨62377363,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12250_valid endpointValue12251_valid endpointPass12250_10
theorem atomReplay12250 : Numerics.SpanFeatureBounds (atomOwner ⟨12250,by decide⟩) (atomSpan ⟨12250,by decide⟩) (atomLeft ⟨12250,by decide⟩) (atomRight ⟨12250,by decide⟩) := by
  have hs : atomSpan ⟨12250,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12250,by decide⟩ = (⟨18481989,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12250,by decide⟩ = (⟨62377363,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12250_0_0j0
  · exact n12250_0_0j1
  · exact n12250_0_0j2
  · exact n12250_0_0j3
  · exact n12250_0_0j4
  · exact n12250_0_0j5
  · exact n12250_0_0j6
  · exact n12250_0_0j7
  · exact n12250_0_0j8
  · exact n12250_0_0j9
  · exact n12250_0_0j10
private theorem n12251_0_0j0 : SpanFeatureComponent (atomOwner ⟨12251,by decide⟩) 141 (⟨62377363,88473600,by decide,by decide⟩ : ℚ) (⟨499024621,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12251_0_0v (by simp) n12251_0_0t0
private theorem n12251_0_0j1 : SpanFeatureComponent (atomOwner ⟨12251,by decide⟩) 141 (⟨62377363,88473600,by decide,by decide⟩ : ℚ) (⟨499024621,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12251_0_0v (by simp) n12251_0_0t1
private theorem n12251_0_0j2 : SpanFeatureComponent (atomOwner ⟨12251,by decide⟩) 141 (⟨62377363,88473600,by decide,by decide⟩ : ℚ) (⟨499024621,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12251_0_0v (by simp) n12251_0_0t2
private theorem n12251_0_0j3 : SpanFeatureComponent (atomOwner ⟨12251,by decide⟩) 141 (⟨62377363,88473600,by decide,by decide⟩ : ℚ) (⟨499024621,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12251_0_0v (by simp) n12251_0_0t3
private theorem n12251_0_0j5 : SpanFeatureComponent (atomOwner ⟨12251,by decide⟩) 141 (⟨62377363,88473600,by decide,by decide⟩ : ℚ) (⟨499024621,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12251_0_0v (by simp) n12251_0_0t5
private theorem n12251_0_0j6 : SpanFeatureComponent (atomOwner ⟨12251,by decide⟩) 141 (⟨62377363,88473600,by decide,by decide⟩ : ℚ) (⟨499024621,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12251_0_0v (fun _ => activeSpan141) n12251_0_0t6
private theorem n12251_0_0j7 : SpanFeatureComponent (atomOwner ⟨12251,by decide⟩) 141 (⟨62377363,88473600,by decide,by decide⟩ : ℚ) (⟨499024621,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12251_0_0v (by simp) n12251_0_0t7
private theorem n12251_0_0j8 : SpanFeatureComponent (atomOwner ⟨12251,by decide⟩) 141 (⟨62377363,88473600,by decide,by decide⟩ : ℚ) (⟨499024621,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12251_0_0v (by simp) n12251_0_0t8
private theorem n12251_0_0j9 : SpanFeatureComponent (atomOwner ⟨12251,by decide⟩) 141 (⟨62377363,88473600,by decide,by decide⟩ : ℚ) (⟨499024621,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12251_0_0v (by simp) n12251_0_0t9
private theorem n12251_0_0j4 : SpanFeatureComponent (atomOwner ⟨12251,by decide⟩) 141 (⟨62377363,88473600,by decide,by decide⟩ : ℚ) (⟨499024621,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12251_valid endpointValue12252_valid endpointPass12251_4
private theorem n12251_0_0j10 : SpanFeatureComponent (atomOwner ⟨12251,by decide⟩) 141 (⟨62377363,88473600,by decide,by decide⟩ : ℚ) (⟨499024621,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12251_valid endpointValue12252_valid endpointPass12251_10
theorem atomReplay12251 : Numerics.SpanFeatureBounds (atomOwner ⟨12251,by decide⟩) (atomSpan ⟨12251,by decide⟩) (atomLeft ⟨12251,by decide⟩) (atomRight ⟨12251,by decide⟩) := by
  have hs : atomSpan ⟨12251,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12251,by decide⟩ = (⟨62377363,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12251,by decide⟩ = (⟨499024621,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12251_0_0j0
  · exact n12251_0_0j1
  · exact n12251_0_0j2
  · exact n12251_0_0j3
  · exact n12251_0_0j4
  · exact n12251_0_0j5
  · exact n12251_0_0j6
  · exact n12251_0_0j7
  · exact n12251_0_0j8
  · exact n12251_0_0j9
  · exact n12251_0_0j10
private theorem n12252_0_0j0 : SpanFeatureComponent (atomOwner ⟨12252,by decide⟩) 141 (⟨499024621,707788800,by decide,by decide⟩ : ℚ) (⟨288791,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12252_0_0v (by simp) n12252_0_0t0
private theorem n12252_0_0j1 : SpanFeatureComponent (atomOwner ⟨12252,by decide⟩) 141 (⟨499024621,707788800,by decide,by decide⟩ : ℚ) (⟨288791,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12252_0_0v (by simp) n12252_0_0t1
private theorem n12252_0_0j2 : SpanFeatureComponent (atomOwner ⟨12252,by decide⟩) 141 (⟨499024621,707788800,by decide,by decide⟩ : ℚ) (⟨288791,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12252_0_0v (by simp) n12252_0_0t2
private theorem n12252_0_0j3 : SpanFeatureComponent (atomOwner ⟨12252,by decide⟩) 141 (⟨499024621,707788800,by decide,by decide⟩ : ℚ) (⟨288791,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12252_0_0v (by simp) n12252_0_0t3
private theorem n12252_0_0j5 : SpanFeatureComponent (atomOwner ⟨12252,by decide⟩) 141 (⟨499024621,707788800,by decide,by decide⟩ : ℚ) (⟨288791,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12252_0_0v (by simp) n12252_0_0t5
private theorem n12252_0_0j6 : SpanFeatureComponent (atomOwner ⟨12252,by decide⟩) 141 (⟨499024621,707788800,by decide,by decide⟩ : ℚ) (⟨288791,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12252_0_0v (fun _ => activeSpan141) n12252_0_0t6
private theorem n12252_0_0j7 : SpanFeatureComponent (atomOwner ⟨12252,by decide⟩) 141 (⟨499024621,707788800,by decide,by decide⟩ : ℚ) (⟨288791,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12252_0_0v (by simp) n12252_0_0t7
private theorem n12252_0_0j8 : SpanFeatureComponent (atomOwner ⟨12252,by decide⟩) 141 (⟨499024621,707788800,by decide,by decide⟩ : ℚ) (⟨288791,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12252_0_0v (by simp) n12252_0_0t8
private theorem n12252_0_0j9 : SpanFeatureComponent (atomOwner ⟨12252,by decide⟩) 141 (⟨499024621,707788800,by decide,by decide⟩ : ℚ) (⟨288791,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12252_0_0v (by simp) n12252_0_0t9
private theorem n12252_0_0j4 : SpanFeatureComponent (atomOwner ⟨12252,by decide⟩) 141 (⟨499024621,707788800,by decide,by decide⟩ : ℚ) (⟨288791,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12252_valid endpointValue12253_valid endpointPass12252_4
private theorem n12252_0_0j10 : SpanFeatureComponent (atomOwner ⟨12252,by decide⟩) 141 (⟨499024621,707788800,by decide,by decide⟩ : ℚ) (⟨288791,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12252_valid endpointValue12253_valid endpointPass12252_10
theorem atomReplay12252 : Numerics.SpanFeatureBounds (atomOwner ⟨12252,by decide⟩) (atomSpan ⟨12252,by decide⟩) (atomLeft ⟨12252,by decide⟩) (atomRight ⟨12252,by decide⟩) := by
  have hs : atomSpan ⟨12252,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12252,by decide⟩ = (⟨499024621,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12252,by decide⟩ = (⟨288791,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12252_0_0j0
  · exact n12252_0_0j1
  · exact n12252_0_0j2
  · exact n12252_0_0j3
  · exact n12252_0_0j4
  · exact n12252_0_0j5
  · exact n12252_0_0j6
  · exact n12252_0_0j7
  · exact n12252_0_0j8
  · exact n12252_0_0j9
  · exact n12252_0_0j10
private theorem n12253_0_0j0 : SpanFeatureComponent (atomOwner ⟨12253,by decide⟩) 141 (⟨288791,409600,by decide,by decide⟩ : ℚ) (⟨499037579,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12253_0_0v (by simp) n12253_0_0t0
private theorem n12253_0_0j1 : SpanFeatureComponent (atomOwner ⟨12253,by decide⟩) 141 (⟨288791,409600,by decide,by decide⟩ : ℚ) (⟨499037579,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12253_0_0v (by simp) n12253_0_0t1
private theorem n12253_0_0j2 : SpanFeatureComponent (atomOwner ⟨12253,by decide⟩) 141 (⟨288791,409600,by decide,by decide⟩ : ℚ) (⟨499037579,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12253_0_0v (by simp) n12253_0_0t2
private theorem n12253_0_0j3 : SpanFeatureComponent (atomOwner ⟨12253,by decide⟩) 141 (⟨288791,409600,by decide,by decide⟩ : ℚ) (⟨499037579,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12253_0_0v (by simp) n12253_0_0t3
private theorem n12253_0_0j5 : SpanFeatureComponent (atomOwner ⟨12253,by decide⟩) 141 (⟨288791,409600,by decide,by decide⟩ : ℚ) (⟨499037579,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12253_0_0v (by simp) n12253_0_0t5
private theorem n12253_0_0j6 : SpanFeatureComponent (atomOwner ⟨12253,by decide⟩) 141 (⟨288791,409600,by decide,by decide⟩ : ℚ) (⟨499037579,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12253_0_0v (fun _ => activeSpan141) n12253_0_0t6
private theorem n12253_0_0j7 : SpanFeatureComponent (atomOwner ⟨12253,by decide⟩) 141 (⟨288791,409600,by decide,by decide⟩ : ℚ) (⟨499037579,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12253_0_0v (by simp) n12253_0_0t7
private theorem n12253_0_0j8 : SpanFeatureComponent (atomOwner ⟨12253,by decide⟩) 141 (⟨288791,409600,by decide,by decide⟩ : ℚ) (⟨499037579,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12253_0_0v (by simp) n12253_0_0t8
private theorem n12253_0_0j9 : SpanFeatureComponent (atomOwner ⟨12253,by decide⟩) 141 (⟨288791,409600,by decide,by decide⟩ : ℚ) (⟨499037579,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12253_0_0v (by simp) n12253_0_0t9
private theorem n12253_0_0j4 : SpanFeatureComponent (atomOwner ⟨12253,by decide⟩) 141 (⟨288791,409600,by decide,by decide⟩ : ℚ) (⟨499037579,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12253_valid endpointValue12254_valid endpointPass12253_4
private theorem n12253_0_0j10 : SpanFeatureComponent (atomOwner ⟨12253,by decide⟩) 141 (⟨288791,409600,by decide,by decide⟩ : ℚ) (⟨499037579,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12253_valid endpointValue12254_valid endpointPass12253_10
theorem atomReplay12253 : Numerics.SpanFeatureBounds (atomOwner ⟨12253,by decide⟩) (atomSpan ⟨12253,by decide⟩) (atomLeft ⟨12253,by decide⟩) (atomRight ⟨12253,by decide⟩) := by
  have hs : atomSpan ⟨12253,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12253,by decide⟩ = (⟨288791,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12253,by decide⟩ = (⟨499037579,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12253_0_0j0
  · exact n12253_0_0j1
  · exact n12253_0_0j2
  · exact n12253_0_0j3
  · exact n12253_0_0j4
  · exact n12253_0_0j5
  · exact n12253_0_0j6
  · exact n12253_0_0j7
  · exact n12253_0_0j8
  · exact n12253_0_0j9
  · exact n12253_0_0j10
private theorem n12254_0_0j0 : SpanFeatureComponent (atomOwner ⟨12254,by decide⟩) 141 (⟨499037579,707788800,by decide,by decide⟩ : ℚ) (⟨62380601,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12254_0_0v (by simp) n12254_0_0t0
private theorem n12254_0_0j1 : SpanFeatureComponent (atomOwner ⟨12254,by decide⟩) 141 (⟨499037579,707788800,by decide,by decide⟩ : ℚ) (⟨62380601,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12254_0_0v (by simp) n12254_0_0t1
private theorem n12254_0_0j2 : SpanFeatureComponent (atomOwner ⟨12254,by decide⟩) 141 (⟨499037579,707788800,by decide,by decide⟩ : ℚ) (⟨62380601,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12254_0_0v (by simp) n12254_0_0t2
private theorem n12254_0_0j3 : SpanFeatureComponent (atomOwner ⟨12254,by decide⟩) 141 (⟨499037579,707788800,by decide,by decide⟩ : ℚ) (⟨62380601,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12254_0_0v (by simp) n12254_0_0t3
private theorem n12254_0_0j5 : SpanFeatureComponent (atomOwner ⟨12254,by decide⟩) 141 (⟨499037579,707788800,by decide,by decide⟩ : ℚ) (⟨62380601,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12254_0_0v (by simp) n12254_0_0t5
private theorem n12254_0_0j6 : SpanFeatureComponent (atomOwner ⟨12254,by decide⟩) 141 (⟨499037579,707788800,by decide,by decide⟩ : ℚ) (⟨62380601,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12254_0_0v (fun _ => activeSpan141) n12254_0_0t6
private theorem n12254_0_0j7 : SpanFeatureComponent (atomOwner ⟨12254,by decide⟩) 141 (⟨499037579,707788800,by decide,by decide⟩ : ℚ) (⟨62380601,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12254_0_0v (by simp) n12254_0_0t7
private theorem n12254_0_0j8 : SpanFeatureComponent (atomOwner ⟨12254,by decide⟩) 141 (⟨499037579,707788800,by decide,by decide⟩ : ℚ) (⟨62380601,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12254_0_0v (by simp) n12254_0_0t8
private theorem n12254_0_0j9 : SpanFeatureComponent (atomOwner ⟨12254,by decide⟩) 141 (⟨499037579,707788800,by decide,by decide⟩ : ℚ) (⟨62380601,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12254_0_0v (by simp) n12254_0_0t9
private theorem n12254_0_0j4 : SpanFeatureComponent (atomOwner ⟨12254,by decide⟩) 141 (⟨499037579,707788800,by decide,by decide⟩ : ℚ) (⟨62380601,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12254_valid endpointValue12255_valid endpointPass12254_4
private theorem n12254_0_0j10 : SpanFeatureComponent (atomOwner ⟨12254,by decide⟩) 141 (⟨499037579,707788800,by decide,by decide⟩ : ℚ) (⟨62380601,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12254_valid endpointValue12255_valid endpointPass12254_10
theorem atomReplay12254 : Numerics.SpanFeatureBounds (atomOwner ⟨12254,by decide⟩) (atomSpan ⟨12254,by decide⟩) (atomLeft ⟨12254,by decide⟩) (atomRight ⟨12254,by decide⟩) := by
  have hs : atomSpan ⟨12254,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12254,by decide⟩ = (⟨499037579,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12254,by decide⟩ = (⟨62380601,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12254_0_0j0
  · exact n12254_0_0j1
  · exact n12254_0_0j2
  · exact n12254_0_0j3
  · exact n12254_0_0j4
  · exact n12254_0_0j5
  · exact n12254_0_0j6
  · exact n12254_0_0j7
  · exact n12254_0_0j8
  · exact n12254_0_0j9
  · exact n12254_0_0j10
private theorem n12255_0_0j0 : SpanFeatureComponent (atomOwner ⟨12255,by decide⟩) 141 (⟨62380601,88473600,by decide,by decide⟩ : ℚ) (⟨18483427,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12255_0_0v (by simp) n12255_0_0t0
private theorem n12255_0_0j1 : SpanFeatureComponent (atomOwner ⟨12255,by decide⟩) 141 (⟨62380601,88473600,by decide,by decide⟩ : ℚ) (⟨18483427,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12255_0_0v (by simp) n12255_0_0t1
private theorem n12255_0_0j2 : SpanFeatureComponent (atomOwner ⟨12255,by decide⟩) 141 (⟨62380601,88473600,by decide,by decide⟩ : ℚ) (⟨18483427,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12255_0_0v (by simp) n12255_0_0t2
private theorem n12255_0_0j3 : SpanFeatureComponent (atomOwner ⟨12255,by decide⟩) 141 (⟨62380601,88473600,by decide,by decide⟩ : ℚ) (⟨18483427,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12255_0_0v (by simp) n12255_0_0t3
private theorem n12255_0_0j5 : SpanFeatureComponent (atomOwner ⟨12255,by decide⟩) 141 (⟨62380601,88473600,by decide,by decide⟩ : ℚ) (⟨18483427,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12255_0_0v (by simp) n12255_0_0t5
private theorem n12255_0_0j6 : SpanFeatureComponent (atomOwner ⟨12255,by decide⟩) 141 (⟨62380601,88473600,by decide,by decide⟩ : ℚ) (⟨18483427,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12255_0_0v (fun _ => activeSpan141) n12255_0_0t6
private theorem n12255_0_0j7 : SpanFeatureComponent (atomOwner ⟨12255,by decide⟩) 141 (⟨62380601,88473600,by decide,by decide⟩ : ℚ) (⟨18483427,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12255_0_0v (by simp) n12255_0_0t7
private theorem n12255_0_0j8 : SpanFeatureComponent (atomOwner ⟨12255,by decide⟩) 141 (⟨62380601,88473600,by decide,by decide⟩ : ℚ) (⟨18483427,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12255_0_0v (by simp) n12255_0_0t8
private theorem n12255_0_0j9 : SpanFeatureComponent (atomOwner ⟨12255,by decide⟩) 141 (⟨62380601,88473600,by decide,by decide⟩ : ℚ) (⟨18483427,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12255_0_0v (by simp) n12255_0_0t9
private theorem n12255_0_0j4 : SpanFeatureComponent (atomOwner ⟨12255,by decide⟩) 141 (⟨62380601,88473600,by decide,by decide⟩ : ℚ) (⟨18483427,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12255_valid endpointValue12256_valid endpointPass12255_4
private theorem n12255_0_0j10 : SpanFeatureComponent (atomOwner ⟨12255,by decide⟩) 141 (⟨62380601,88473600,by decide,by decide⟩ : ℚ) (⟨18483427,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12255_valid endpointValue12256_valid endpointPass12255_10
theorem atomReplay12255 : Numerics.SpanFeatureBounds (atomOwner ⟨12255,by decide⟩) (atomSpan ⟨12255,by decide⟩) (atomLeft ⟨12255,by decide⟩) (atomRight ⟨12255,by decide⟩) := by
  have hs : atomSpan ⟨12255,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12255,by decide⟩ = (⟨62380601,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12255,by decide⟩ = (⟨18483427,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12255_0_0j0
  · exact n12255_0_0j1
  · exact n12255_0_0j2
  · exact n12255_0_0j3
  · exact n12255_0_0j4
  · exact n12255_0_0j5
  · exact n12255_0_0j6
  · exact n12255_0_0j7
  · exact n12255_0_0j8
  · exact n12255_0_0j9
  · exact n12255_0_0j10

theorem replayPart382 : CoversIndices AtomReplayed 12224 12256 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12224 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12224
  · intro h
    exact atomReplay12225
  · intro h
    exact atomReplay12226
  · intro h
    exact atomReplay12227
  · intro h
    exact atomReplay12228
  · intro h
    exact atomReplay12229
  · intro h
    exact atomReplay12230
  · intro h
    exact atomReplay12231
  · intro h
    exact atomReplay12232
  · intro h
    exact atomReplay12233
  · intro h
    exact atomReplay12234
  · intro h
    exact atomReplay12235
  · intro h
    exact atomReplay12236
  · intro h
    exact atomReplay12237
  · intro h
    exact atomReplay12238
  · intro h
    exact atomReplay12239
  · intro h
    exact atomReplay12240
  · intro h
    exact atomReplay12241
  · intro h
    exact atomReplay12242
  · intro h
    exact atomReplay12243
  · intro h
    exact atomReplay12244
  · intro h
    exact atomReplay12245
  · intro h
    exact atomReplay12246
  · intro h
    exact atomReplay12247
  · intro h
    exact atomReplay12248
  · intro h
    exact atomReplay12249
  · intro h
    exact atomReplay12250
  · intro h
    exact atomReplay12251
  · intro h
    exact atomReplay12252
  · intro h
    exact atomReplay12253
  · intro h
    exact atomReplay12254
  · intro h
    exact atomReplay12255
end Frankl.CertificateFeature
