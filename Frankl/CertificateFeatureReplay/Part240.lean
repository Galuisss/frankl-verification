import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part240
import Frankl.CertificateFeatureReplay.Part238
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7680_0_0j0 : SpanFeatureComponent (atomOwner ⟨7680,by decide⟩) 132 (⟨44449797,67108864,by decide,by decide⟩ : ℚ) (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7680_0_0v (by simp) n7680_0_0t0
private theorem n7680_0_0j1 : SpanFeatureComponent (atomOwner ⟨7680,by decide⟩) 132 (⟨44449797,67108864,by decide,by decide⟩ : ℚ) (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7680_0_0v (by simp) n7680_0_0t1
private theorem n7680_0_0j2 : SpanFeatureComponent (atomOwner ⟨7680,by decide⟩) 132 (⟨44449797,67108864,by decide,by decide⟩ : ℚ) (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7680_0_0v (by simp) n7680_0_0t2
private theorem n7680_0_0j3 : SpanFeatureComponent (atomOwner ⟨7680,by decide⟩) 132 (⟨44449797,67108864,by decide,by decide⟩ : ℚ) (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7680_0_0v (by simp) n7680_0_0t3
private theorem n7680_0_0j5 : SpanFeatureComponent (atomOwner ⟨7680,by decide⟩) 132 (⟨44449797,67108864,by decide,by decide⟩ : ℚ) (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7680_0_0v (by simp) n7680_0_0t5
private theorem n7680_0_0j6 : SpanFeatureComponent (atomOwner ⟨7680,by decide⟩) 132 (⟨44449797,67108864,by decide,by decide⟩ : ℚ) (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7680_0_0v (fun _ => activeSpan132) n7680_0_0t6
private theorem n7680_0_0j7 : SpanFeatureComponent (atomOwner ⟨7680,by decide⟩) 132 (⟨44449797,67108864,by decide,by decide⟩ : ℚ) (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7680_0_0v (by simp) n7680_0_0t7
private theorem n7680_0_0j8 : SpanFeatureComponent (atomOwner ⟨7680,by decide⟩) 132 (⟨44449797,67108864,by decide,by decide⟩ : ℚ) (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7680_0_0v (by simp) n7680_0_0t8
private theorem n7680_0_0j9 : SpanFeatureComponent (atomOwner ⟨7680,by decide⟩) 132 (⟨44449797,67108864,by decide,by decide⟩ : ℚ) (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7680_0_0v (by simp) n7680_0_0t9
private theorem n7680_0_0j4 : SpanFeatureComponent (atomOwner ⟨7680,by decide⟩) 132 (⟨44449797,67108864,by decide,by decide⟩ : ℚ) (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7680_valid endpointValue7681_valid endpointPass7680_4
private theorem n7680_0_0j10 : SpanFeatureComponent (atomOwner ⟨7680,by decide⟩) 132 (⟨44449797,67108864,by decide,by decide⟩ : ℚ) (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7680_valid endpointValue7681_valid endpointPass7680_10
theorem atomReplay7680 : Numerics.SpanFeatureBounds (atomOwner ⟨7680,by decide⟩) (atomSpan ⟨7680,by decide⟩) (atomLeft ⟨7680,by decide⟩) (atomRight ⟨7680,by decide⟩) := by
  have hs : atomSpan ⟨7680,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7680,by decide⟩ = (⟨44449797,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7680,by decide⟩ = (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7680_0_0j0
  · exact n7680_0_0j1
  · exact n7680_0_0j2
  · exact n7680_0_0j3
  · exact n7680_0_0j4
  · exact n7680_0_0j5
  · exact n7680_0_0j6
  · exact n7680_0_0j7
  · exact n7680_0_0j8
  · exact n7680_0_0j9
  · exact n7680_0_0j10
private theorem n7681_0_0j0 : SpanFeatureComponent (atomOwner ⟨7681,by decide⟩) 132 (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7681_0_0v (by simp) n7681_0_0t0
private theorem n7681_0_0j1 : SpanFeatureComponent (atomOwner ⟨7681,by decide⟩) 132 (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7681_0_0v (by simp) n7681_0_0t1
private theorem n7681_0_0j2 : SpanFeatureComponent (atomOwner ⟨7681,by decide⟩) 132 (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7681_0_0v (by simp) n7681_0_0t2
private theorem n7681_0_0j3 : SpanFeatureComponent (atomOwner ⟨7681,by decide⟩) 132 (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7681_0_0v (by simp) n7681_0_0t3
private theorem n7681_0_0j5 : SpanFeatureComponent (atomOwner ⟨7681,by decide⟩) 132 (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7681_0_0v (by simp) n7681_0_0t5
private theorem n7681_0_0j6 : SpanFeatureComponent (atomOwner ⟨7681,by decide⟩) 132 (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7681_0_0v (fun _ => activeSpan132) n7681_0_0t6
private theorem n7681_0_0j7 : SpanFeatureComponent (atomOwner ⟨7681,by decide⟩) 132 (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7681_0_0v (by simp) n7681_0_0t7
private theorem n7681_0_0j8 : SpanFeatureComponent (atomOwner ⟨7681,by decide⟩) 132 (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7681_0_0v (by simp) n7681_0_0t8
private theorem n7681_0_0j9 : SpanFeatureComponent (atomOwner ⟨7681,by decide⟩) 132 (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7681_0_0v (by simp) n7681_0_0t9
private theorem n7681_0_0j4 : SpanFeatureComponent (atomOwner ⟨7681,by decide⟩) 132 (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7681_valid endpointValue7682_valid endpointPass7681_4
private theorem n7681_0_0j10 : SpanFeatureComponent (atomOwner ⟨7681,by decide⟩) 132 (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7681_valid endpointValue7682_valid endpointPass7681_10
theorem atomReplay7681 : Numerics.SpanFeatureBounds (atomOwner ⟨7681,by decide⟩) (atomSpan ⟨7681,by decide⟩) (atomLeft ⟨7681,by decide⟩) (atomRight ⟨7681,by decide⟩) := by
  have hs : atomSpan ⟨7681,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7681,by decide⟩ = (⟨3750506839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7681,by decide⟩ = (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7681_0_0j0
  · exact n7681_0_0j1
  · exact n7681_0_0j2
  · exact n7681_0_0j3
  · exact n7681_0_0j4
  · exact n7681_0_0j5
  · exact n7681_0_0j6
  · exact n7681_0_0j7
  · exact n7681_0_0j8
  · exact n7681_0_0j9
  · exact n7681_0_0j10
private theorem n7682_0_0j0 : SpanFeatureComponent (atomOwner ⟨7682,by decide⟩) 132 (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) (⟨17363969,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7682_0_0v (by simp) n7682_0_0t0
private theorem n7682_0_0j1 : SpanFeatureComponent (atomOwner ⟨7682,by decide⟩) 132 (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) (⟨17363969,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7682_0_0v (by simp) n7682_0_0t1
private theorem n7682_0_0j2 : SpanFeatureComponent (atomOwner ⟨7682,by decide⟩) 132 (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) (⟨17363969,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7682_0_0v (by simp) n7682_0_0t2
private theorem n7682_0_0j3 : SpanFeatureComponent (atomOwner ⟨7682,by decide⟩) 132 (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) (⟨17363969,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7682_0_0v (by simp) n7682_0_0t3
private theorem n7682_0_0j5 : SpanFeatureComponent (atomOwner ⟨7682,by decide⟩) 132 (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) (⟨17363969,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7682_0_0v (by simp) n7682_0_0t5
private theorem n7682_0_0j6 : SpanFeatureComponent (atomOwner ⟨7682,by decide⟩) 132 (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) (⟨17363969,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7682_0_0v (fun _ => activeSpan132) n7682_0_0t6
private theorem n7682_0_0j7 : SpanFeatureComponent (atomOwner ⟨7682,by decide⟩) 132 (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) (⟨17363969,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7682_0_0v (by simp) n7682_0_0t7
private theorem n7682_0_0j8 : SpanFeatureComponent (atomOwner ⟨7682,by decide⟩) 132 (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) (⟨17363969,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7682_0_0v (by simp) n7682_0_0t8
private theorem n7682_0_0j9 : SpanFeatureComponent (atomOwner ⟨7682,by decide⟩) 132 (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) (⟨17363969,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7682_0_0v (by simp) n7682_0_0t9
private theorem n7682_0_0j4 : SpanFeatureComponent (atomOwner ⟨7682,by decide⟩) 132 (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) (⟨17363969,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7682_valid endpointValue7683_valid endpointPass7682_4
private theorem n7682_0_0j10 : SpanFeatureComponent (atomOwner ⟨7682,by decide⟩) 132 (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) (⟨17363969,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7682_valid endpointValue7683_valid endpointPass7682_10
theorem atomReplay7682 : Numerics.SpanFeatureBounds (atomOwner ⟨7682,by decide⟩) (atomSpan ⟨7682,by decide⟩) (atomLeft ⟨7682,by decide⟩) (atomRight ⟨7682,by decide⟩) := by
  have hs : atomSpan ⟨7682,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7682,by decide⟩ = (⟨30004496533,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7682,by decide⟩ = (⟨17363969,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7682_0_0j0
  · exact n7682_0_0j1
  · exact n7682_0_0j2
  · exact n7682_0_0j3
  · exact n7682_0_0j4
  · exact n7682_0_0j5
  · exact n7682_0_0j6
  · exact n7682_0_0j7
  · exact n7682_0_0j8
  · exact n7682_0_0j9
  · exact n7682_0_0j10
private theorem n7683_0_0j0 : SpanFeatureComponent (atomOwner ⟨7683,by decide⟩) 132 (⟨17363969,26214400,by decide,by decide⟩ : ℚ) (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7683_0_0v (by simp) n7683_0_0t0
private theorem n7683_0_0j1 : SpanFeatureComponent (atomOwner ⟨7683,by decide⟩) 132 (⟨17363969,26214400,by decide,by decide⟩ : ℚ) (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7683_0_0v (by simp) n7683_0_0t1
private theorem n7683_0_0j2 : SpanFeatureComponent (atomOwner ⟨7683,by decide⟩) 132 (⟨17363969,26214400,by decide,by decide⟩ : ℚ) (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7683_0_0v (by simp) n7683_0_0t2
private theorem n7683_0_0j3 : SpanFeatureComponent (atomOwner ⟨7683,by decide⟩) 132 (⟨17363969,26214400,by decide,by decide⟩ : ℚ) (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7683_0_0v (by simp) n7683_0_0t3
private theorem n7683_0_0j5 : SpanFeatureComponent (atomOwner ⟨7683,by decide⟩) 132 (⟨17363969,26214400,by decide,by decide⟩ : ℚ) (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7683_0_0v (by simp) n7683_0_0t5
private theorem n7683_0_0j6 : SpanFeatureComponent (atomOwner ⟨7683,by decide⟩) 132 (⟨17363969,26214400,by decide,by decide⟩ : ℚ) (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7683_0_0v (fun _ => activeSpan132) n7683_0_0t6
private theorem n7683_0_0j7 : SpanFeatureComponent (atomOwner ⟨7683,by decide⟩) 132 (⟨17363969,26214400,by decide,by decide⟩ : ℚ) (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7683_0_0v (by simp) n7683_0_0t7
private theorem n7683_0_0j8 : SpanFeatureComponent (atomOwner ⟨7683,by decide⟩) 132 (⟨17363969,26214400,by decide,by decide⟩ : ℚ) (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7683_0_0v (by simp) n7683_0_0t8
private theorem n7683_0_0j9 : SpanFeatureComponent (atomOwner ⟨7683,by decide⟩) 132 (⟨17363969,26214400,by decide,by decide⟩ : ℚ) (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7683_0_0v (by simp) n7683_0_0t9
private theorem n7683_0_0j4 : SpanFeatureComponent (atomOwner ⟨7683,by decide⟩) 132 (⟨17363969,26214400,by decide,by decide⟩ : ℚ) (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7683_valid endpointValue7684_valid endpointPass7683_4
private theorem n7683_0_0j10 : SpanFeatureComponent (atomOwner ⟨7683,by decide⟩) 132 (⟨17363969,26214400,by decide,by decide⟩ : ℚ) (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7683_valid endpointValue7684_valid endpointPass7683_10
theorem atomReplay7683 : Numerics.SpanFeatureBounds (atomOwner ⟨7683,by decide⟩) (atomSpan ⟨7683,by decide⟩) (atomLeft ⟨7683,by decide⟩) (atomRight ⟨7683,by decide⟩) := by
  have hs : atomSpan ⟨7683,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7683,by decide⟩ = (⟨17363969,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7683,by decide⟩ = (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7683_0_0j0
  · exact n7683_0_0j1
  · exact n7683_0_0j2
  · exact n7683_0_0j3
  · exact n7683_0_0j4
  · exact n7683_0_0j5
  · exact n7683_0_0j6
  · exact n7683_0_0j7
  · exact n7683_0_0j8
  · exact n7683_0_0j9
  · exact n7683_0_0j10
private theorem n7684_0_0j0 : SpanFeatureComponent (atomOwner ⟨7684,by decide⟩) 132 (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7684_0_0v (by simp) n7684_0_0t0
private theorem n7684_0_0j1 : SpanFeatureComponent (atomOwner ⟨7684,by decide⟩) 132 (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7684_0_0v (by simp) n7684_0_0t1
private theorem n7684_0_0j2 : SpanFeatureComponent (atomOwner ⟨7684,by decide⟩) 132 (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7684_0_0v (by simp) n7684_0_0t2
private theorem n7684_0_0j3 : SpanFeatureComponent (atomOwner ⟨7684,by decide⟩) 132 (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7684_0_0v (by simp) n7684_0_0t3
private theorem n7684_0_0j5 : SpanFeatureComponent (atomOwner ⟨7684,by decide⟩) 132 (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7684_0_0v (by simp) n7684_0_0t5
private theorem n7684_0_0j6 : SpanFeatureComponent (atomOwner ⟨7684,by decide⟩) 132 (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7684_0_0v (fun _ => activeSpan132) n7684_0_0t6
private theorem n7684_0_0j7 : SpanFeatureComponent (atomOwner ⟨7684,by decide⟩) 132 (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7684_0_0v (by simp) n7684_0_0t7
private theorem n7684_0_0j8 : SpanFeatureComponent (atomOwner ⟨7684,by decide⟩) 132 (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7684_0_0v (by simp) n7684_0_0t8
private theorem n7684_0_0j9 : SpanFeatureComponent (atomOwner ⟨7684,by decide⟩) 132 (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7684_0_0v (by simp) n7684_0_0t9
private theorem n7684_0_0j4 : SpanFeatureComponent (atomOwner ⟨7684,by decide⟩) 132 (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7684_valid endpointValue7685_valid endpointPass7684_4
private theorem n7684_0_0j10 : SpanFeatureComponent (atomOwner ⟨7684,by decide⟩) 132 (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7684_valid endpointValue7685_valid endpointPass7684_10
theorem atomReplay7684 : Numerics.SpanFeatureBounds (atomOwner ⟨7684,by decide⟩) (atomSpan ⟨7684,by decide⟩) (atomLeft ⟨7684,by decide⟩) (atomRight ⟨7684,by decide⟩) := by
  have hs : atomSpan ⟨7684,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7684,by decide⟩ = (⟨30005380403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7684,by decide⟩ = (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7684_0_0j0
  · exact n7684_0_0j1
  · exact n7684_0_0j2
  · exact n7684_0_0j3
  · exact n7684_0_0j4
  · exact n7684_0_0j5
  · exact n7684_0_0j6
  · exact n7684_0_0j7
  · exact n7684_0_0j8
  · exact n7684_0_0j9
  · exact n7684_0_0j10
private theorem n7685_0_0j0 : SpanFeatureComponent (atomOwner ⟨7685,by decide⟩) 132 (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7685_0_0v (by simp) n7685_0_0t0
private theorem n7685_0_0j1 : SpanFeatureComponent (atomOwner ⟨7685,by decide⟩) 132 (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7685_0_0v (by simp) n7685_0_0t1
private theorem n7685_0_0j2 : SpanFeatureComponent (atomOwner ⟨7685,by decide⟩) 132 (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7685_0_0v (by simp) n7685_0_0t2
private theorem n7685_0_0j3 : SpanFeatureComponent (atomOwner ⟨7685,by decide⟩) 132 (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7685_0_0v (by simp) n7685_0_0t3
private theorem n7685_0_0j5 : SpanFeatureComponent (atomOwner ⟨7685,by decide⟩) 132 (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7685_0_0v (by simp) n7685_0_0t5
private theorem n7685_0_0j6 : SpanFeatureComponent (atomOwner ⟨7685,by decide⟩) 132 (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7685_0_0v (fun _ => activeSpan132) n7685_0_0t6
private theorem n7685_0_0j7 : SpanFeatureComponent (atomOwner ⟨7685,by decide⟩) 132 (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7685_0_0v (by simp) n7685_0_0t7
private theorem n7685_0_0j8 : SpanFeatureComponent (atomOwner ⟨7685,by decide⟩) 132 (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7685_0_0v (by simp) n7685_0_0t8
private theorem n7685_0_0j9 : SpanFeatureComponent (atomOwner ⟨7685,by decide⟩) 132 (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7685_0_0v (by simp) n7685_0_0t9
private theorem n7685_0_0j4 : SpanFeatureComponent (atomOwner ⟨7685,by decide⟩) 132 (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7685_valid endpointValue7686_valid endpointPass7685_4
private theorem n7685_0_0j10 : SpanFeatureComponent (atomOwner ⟨7685,by decide⟩) 132 (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7685_valid endpointValue7686_valid endpointPass7685_10
theorem atomReplay7685 : Numerics.SpanFeatureBounds (atomOwner ⟨7685,by decide⟩) (atomSpan ⟨7685,by decide⟩) (atomLeft ⟨7685,by decide⟩) (atomRight ⟨7685,by decide⟩) := by
  have hs : atomSpan ⟨7685,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7685,by decide⟩ = (⟨750145561,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7685,by decide⟩ = (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7685_0_0j0
  · exact n7685_0_0j1
  · exact n7685_0_0j2
  · exact n7685_0_0j3
  · exact n7685_0_0j4
  · exact n7685_0_0j5
  · exact n7685_0_0j6
  · exact n7685_0_0j7
  · exact n7685_0_0j8
  · exact n7685_0_0j9
  · exact n7685_0_0j10
private theorem n7686_0_0j0 : SpanFeatureComponent (atomOwner ⟨7686,by decide⟩) 132 (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) (⟨58606849,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7686_0_0v (by simp) n7686_0_0t0
private theorem n7686_0_0j1 : SpanFeatureComponent (atomOwner ⟨7686,by decide⟩) 132 (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) (⟨58606849,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7686_0_0v (by simp) n7686_0_0t1
private theorem n7686_0_0j2 : SpanFeatureComponent (atomOwner ⟨7686,by decide⟩) 132 (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) (⟨58606849,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7686_0_0v (by simp) n7686_0_0t2
private theorem n7686_0_0j3 : SpanFeatureComponent (atomOwner ⟨7686,by decide⟩) 132 (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) (⟨58606849,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7686_0_0v (by simp) n7686_0_0t3
private theorem n7686_0_0j5 : SpanFeatureComponent (atomOwner ⟨7686,by decide⟩) 132 (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) (⟨58606849,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7686_0_0v (by simp) n7686_0_0t5
private theorem n7686_0_0j6 : SpanFeatureComponent (atomOwner ⟨7686,by decide⟩) 132 (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) (⟨58606849,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7686_0_0v (fun _ => activeSpan132) n7686_0_0t6
private theorem n7686_0_0j7 : SpanFeatureComponent (atomOwner ⟨7686,by decide⟩) 132 (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) (⟨58606849,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7686_0_0v (by simp) n7686_0_0t7
private theorem n7686_0_0j8 : SpanFeatureComponent (atomOwner ⟨7686,by decide⟩) 132 (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) (⟨58606849,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7686_0_0v (by simp) n7686_0_0t8
private theorem n7686_0_0j9 : SpanFeatureComponent (atomOwner ⟨7686,by decide⟩) 132 (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) (⟨58606849,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7686_0_0v (by simp) n7686_0_0t9
private theorem n7686_0_0j4 : SpanFeatureComponent (atomOwner ⟨7686,by decide⟩) 132 (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) (⟨58606849,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7686_valid endpointValue7687_valid endpointPass7686_4
private theorem n7686_0_0j10 : SpanFeatureComponent (atomOwner ⟨7686,by decide⟩) 132 (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) (⟨58606849,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7686_valid endpointValue7687_valid endpointPass7686_10
theorem atomReplay7686 : Numerics.SpanFeatureBounds (atomOwner ⟨7686,by decide⟩) (atomSpan ⟨7686,by decide⟩) (atomLeft ⟨7686,by decide⟩) (atomRight ⟨7686,by decide⟩) := by
  have hs : atomSpan ⟨7686,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7686,by decide⟩ = (⟨1111343131,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7686,by decide⟩ = (⟨58606849,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7686_0_0j0
  · exact n7686_0_0j1
  · exact n7686_0_0j2
  · exact n7686_0_0j3
  · exact n7686_0_0j4
  · exact n7686_0_0j5
  · exact n7686_0_0j6
  · exact n7686_0_0j7
  · exact n7686_0_0j8
  · exact n7686_0_0j9
  · exact n7686_0_0j10
private theorem n7687_0_0j0 : SpanFeatureComponent (atomOwner ⟨7687,by decide⟩) 132 (⟨58606849,88473600,by decide,by decide⟩ : ℚ) (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7687_0_0v (by simp) n7687_0_0t0
private theorem n7687_0_0j1 : SpanFeatureComponent (atomOwner ⟨7687,by decide⟩) 132 (⟨58606849,88473600,by decide,by decide⟩ : ℚ) (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7687_0_0v (by simp) n7687_0_0t1
private theorem n7687_0_0j2 : SpanFeatureComponent (atomOwner ⟨7687,by decide⟩) 132 (⟨58606849,88473600,by decide,by decide⟩ : ℚ) (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7687_0_0v (by simp) n7687_0_0t2
private theorem n7687_0_0j3 : SpanFeatureComponent (atomOwner ⟨7687,by decide⟩) 132 (⟨58606849,88473600,by decide,by decide⟩ : ℚ) (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7687_0_0v (by simp) n7687_0_0t3
private theorem n7687_0_0j5 : SpanFeatureComponent (atomOwner ⟨7687,by decide⟩) 132 (⟨58606849,88473600,by decide,by decide⟩ : ℚ) (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7687_0_0v (by simp) n7687_0_0t5
private theorem n7687_0_0j6 : SpanFeatureComponent (atomOwner ⟨7687,by decide⟩) 132 (⟨58606849,88473600,by decide,by decide⟩ : ℚ) (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7687_0_0v (fun _ => activeSpan132) n7687_0_0t6
private theorem n7687_0_0j7 : SpanFeatureComponent (atomOwner ⟨7687,by decide⟩) 132 (⟨58606849,88473600,by decide,by decide⟩ : ℚ) (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7687_0_0v (by simp) n7687_0_0t7
private theorem n7687_0_0j8 : SpanFeatureComponent (atomOwner ⟨7687,by decide⟩) 132 (⟨58606849,88473600,by decide,by decide⟩ : ℚ) (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7687_0_0v (by simp) n7687_0_0t8
private theorem n7687_0_0j9 : SpanFeatureComponent (atomOwner ⟨7687,by decide⟩) 132 (⟨58606849,88473600,by decide,by decide⟩ : ℚ) (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7687_0_0v (by simp) n7687_0_0t9
private theorem n7687_0_0j4 : SpanFeatureComponent (atomOwner ⟨7687,by decide⟩) 132 (⟨58606849,88473600,by decide,by decide⟩ : ℚ) (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7687_valid endpointValue7688_valid endpointPass7687_4
private theorem n7687_0_0j10 : SpanFeatureComponent (atomOwner ⟨7687,by decide⟩) 132 (⟨58606849,88473600,by decide,by decide⟩ : ℚ) (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7687_valid endpointValue7688_valid endpointPass7687_10
theorem atomReplay7687 : Numerics.SpanFeatureBounds (atomOwner ⟨7687,by decide⟩) (atomSpan ⟨7687,by decide⟩) (atomLeft ⟨7687,by decide⟩) (atomRight ⟨7687,by decide⟩) := by
  have hs : atomSpan ⟨7687,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7687,by decide⟩ = (⟨58606849,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7687,by decide⟩ = (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7687_0_0j0
  · exact n7687_0_0j1
  · exact n7687_0_0j2
  · exact n7687_0_0j3
  · exact n7687_0_0j4
  · exact n7687_0_0j5
  · exact n7687_0_0j6
  · exact n7687_0_0j7
  · exact n7687_0_0j8
  · exact n7687_0_0j9
  · exact n7687_0_0j10
private theorem n7688_0_0j0 : SpanFeatureComponent (atomOwner ⟨7688,by decide⟩) 132 (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) (⟨138924033,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7688_0_0v (by simp) n7688_0_0t0
private theorem n7688_0_0j1 : SpanFeatureComponent (atomOwner ⟨7688,by decide⟩) 132 (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) (⟨138924033,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7688_0_0v (by simp) n7688_0_0t1
private theorem n7688_0_0j2 : SpanFeatureComponent (atomOwner ⟨7688,by decide⟩) 132 (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) (⟨138924033,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7688_0_0v (by simp) n7688_0_0t2
private theorem n7688_0_0j3 : SpanFeatureComponent (atomOwner ⟨7688,by decide⟩) 132 (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) (⟨138924033,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7688_0_0v (by simp) n7688_0_0t3
private theorem n7688_0_0j5 : SpanFeatureComponent (atomOwner ⟨7688,by decide⟩) 132 (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) (⟨138924033,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7688_0_0v (by simp) n7688_0_0t5
private theorem n7688_0_0j6 : SpanFeatureComponent (atomOwner ⟨7688,by decide⟩) 132 (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) (⟨138924033,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7688_0_0v (fun _ => activeSpan132) n7688_0_0t6
private theorem n7688_0_0j7 : SpanFeatureComponent (atomOwner ⟨7688,by decide⟩) 132 (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) (⟨138924033,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7688_0_0v (by simp) n7688_0_0t7
private theorem n7688_0_0j8 : SpanFeatureComponent (atomOwner ⟨7688,by decide⟩) 132 (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) (⟨138924033,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7688_0_0v (by simp) n7688_0_0t8
private theorem n7688_0_0j9 : SpanFeatureComponent (atomOwner ⟨7688,by decide⟩) 132 (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) (⟨138924033,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7688_0_0v (by simp) n7688_0_0t9
private theorem n7688_0_0j4 : SpanFeatureComponent (atomOwner ⟨7688,by decide⟩) 132 (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) (⟨138924033,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7688_valid endpointValue7689_valid endpointPass7688_4
private theorem n7688_0_0j10 : SpanFeatureComponent (atomOwner ⟨7688,by decide⟩) 132 (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) (⟨138924033,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7688_valid endpointValue7689_valid endpointPass7688_10
theorem atomReplay7688 : Numerics.SpanFeatureBounds (atomOwner ⟨7688,by decide⟩) (atomSpan ⟨7688,by decide⟩) (atomLeft ⟨7688,by decide⟩) (atomRight ⟨7688,by decide⟩) := by
  have hs : atomSpan ⟨7688,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7688,by decide⟩ = (⟨30007148887,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7688,by decide⟩ = (⟨138924033,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7688_0_0j0
  · exact n7688_0_0j1
  · exact n7688_0_0j2
  · exact n7688_0_0j3
  · exact n7688_0_0j4
  · exact n7688_0_0j5
  · exact n7688_0_0j6
  · exact n7688_0_0j7
  · exact n7688_0_0j8
  · exact n7688_0_0j9
  · exact n7688_0_0j10
private theorem n7689_0_0j0 : SpanFeatureComponent (atomOwner ⟨7689,by decide⟩) 132 (⟨138924033,209715200,by decide,by decide⟩ : ℚ) (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7689_0_0v (by simp) n7689_0_0t0
private theorem n7689_0_0j1 : SpanFeatureComponent (atomOwner ⟨7689,by decide⟩) 132 (⟨138924033,209715200,by decide,by decide⟩ : ℚ) (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7689_0_0v (by simp) n7689_0_0t1
private theorem n7689_0_0j2 : SpanFeatureComponent (atomOwner ⟨7689,by decide⟩) 132 (⟨138924033,209715200,by decide,by decide⟩ : ℚ) (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7689_0_0v (by simp) n7689_0_0t2
private theorem n7689_0_0j3 : SpanFeatureComponent (atomOwner ⟨7689,by decide⟩) 132 (⟨138924033,209715200,by decide,by decide⟩ : ℚ) (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7689_0_0v (by simp) n7689_0_0t3
private theorem n7689_0_0j5 : SpanFeatureComponent (atomOwner ⟨7689,by decide⟩) 132 (⟨138924033,209715200,by decide,by decide⟩ : ℚ) (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7689_0_0v (by simp) n7689_0_0t5
private theorem n7689_0_0j6 : SpanFeatureComponent (atomOwner ⟨7689,by decide⟩) 132 (⟨138924033,209715200,by decide,by decide⟩ : ℚ) (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7689_0_0v (fun _ => activeSpan132) n7689_0_0t6
private theorem n7689_0_0j7 : SpanFeatureComponent (atomOwner ⟨7689,by decide⟩) 132 (⟨138924033,209715200,by decide,by decide⟩ : ℚ) (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7689_0_0v (by simp) n7689_0_0t7
private theorem n7689_0_0j8 : SpanFeatureComponent (atomOwner ⟨7689,by decide⟩) 132 (⟨138924033,209715200,by decide,by decide⟩ : ℚ) (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7689_0_0v (by simp) n7689_0_0t8
private theorem n7689_0_0j9 : SpanFeatureComponent (atomOwner ⟨7689,by decide⟩) 132 (⟨138924033,209715200,by decide,by decide⟩ : ℚ) (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7689_0_0v (by simp) n7689_0_0t9
private theorem n7689_0_0j4 : SpanFeatureComponent (atomOwner ⟨7689,by decide⟩) 132 (⟨138924033,209715200,by decide,by decide⟩ : ℚ) (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7689_valid endpointValue7690_valid endpointPass7689_4
private theorem n7689_0_0j10 : SpanFeatureComponent (atomOwner ⟨7689,by decide⟩) 132 (⟨138924033,209715200,by decide,by decide⟩ : ℚ) (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7689_valid endpointValue7690_valid endpointPass7689_10
theorem atomReplay7689 : Numerics.SpanFeatureBounds (atomOwner ⟨7689,by decide⟩) (atomSpan ⟨7689,by decide⟩) (atomLeft ⟨7689,by decide⟩) (atomRight ⟨7689,by decide⟩) := by
  have hs : atomSpan ⟨7689,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7689,by decide⟩ = (⟨138924033,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7689,by decide⟩ = (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7689_0_0j0
  · exact n7689_0_0j1
  · exact n7689_0_0j2
  · exact n7689_0_0j3
  · exact n7689_0_0j4
  · exact n7689_0_0j5
  · exact n7689_0_0j6
  · exact n7689_0_0j7
  · exact n7689_0_0j8
  · exact n7689_0_0j9
  · exact n7689_0_0j10
private theorem n7690_0_0j0 : SpanFeatureComponent (atomOwner ⟨7690,by decide⟩) 132 (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) (⟨468882433,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7690_0_0v (by simp) n7690_0_0t0
private theorem n7690_0_0j1 : SpanFeatureComponent (atomOwner ⟨7690,by decide⟩) 132 (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) (⟨468882433,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7690_0_0v (by simp) n7690_0_0t1
private theorem n7690_0_0j2 : SpanFeatureComponent (atomOwner ⟨7690,by decide⟩) 132 (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) (⟨468882433,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7690_0_0v (by simp) n7690_0_0t2
private theorem n7690_0_0j3 : SpanFeatureComponent (atomOwner ⟨7690,by decide⟩) 132 (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) (⟨468882433,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7690_0_0v (by simp) n7690_0_0t3
private theorem n7690_0_0j5 : SpanFeatureComponent (atomOwner ⟨7690,by decide⟩) 132 (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) (⟨468882433,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7690_0_0v (by simp) n7690_0_0t5
private theorem n7690_0_0j6 : SpanFeatureComponent (atomOwner ⟨7690,by decide⟩) 132 (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) (⟨468882433,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7690_0_0v (fun _ => activeSpan132) n7690_0_0t6
private theorem n7690_0_0j7 : SpanFeatureComponent (atomOwner ⟨7690,by decide⟩) 132 (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) (⟨468882433,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7690_0_0v (by simp) n7690_0_0t7
private theorem n7690_0_0j8 : SpanFeatureComponent (atomOwner ⟨7690,by decide⟩) 132 (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) (⟨468882433,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7690_0_0v (by simp) n7690_0_0t8
private theorem n7690_0_0j9 : SpanFeatureComponent (atomOwner ⟨7690,by decide⟩) 132 (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) (⟨468882433,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7690_0_0v (by simp) n7690_0_0t9
private theorem n7690_0_0j4 : SpanFeatureComponent (atomOwner ⟨7690,by decide⟩) 132 (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) (⟨468882433,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7690_valid endpointValue7691_valid endpointPass7690_4
private theorem n7690_0_0j10 : SpanFeatureComponent (atomOwner ⟨7690,by decide⟩) 132 (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) (⟨468882433,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7690_valid endpointValue7691_valid endpointPass7690_10
theorem atomReplay7690 : Numerics.SpanFeatureBounds (atomOwner ⟨7690,by decide⟩) (atomSpan ⟨7690,by decide⟩) (atomLeft ⟨7690,by decide⟩) (atomRight ⟨7690,by decide⟩) := by
  have hs : atomSpan ⟨7690,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7690,by decide⟩ = (⟨6001606681,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7690,by decide⟩ = (⟨468882433,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7690_0_0j0
  · exact n7690_0_0j1
  · exact n7690_0_0j2
  · exact n7690_0_0j3
  · exact n7690_0_0j4
  · exact n7690_0_0j5
  · exact n7690_0_0j6
  · exact n7690_0_0j7
  · exact n7690_0_0j8
  · exact n7690_0_0j9
  · exact n7690_0_0j10
private theorem n7691_0_0j0 : SpanFeatureComponent (atomOwner ⟨7691,by decide⟩) 132 (⟨468882433,707788800,by decide,by decide⟩ : ℚ) (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7691_0_0v (by simp) n7691_0_0t0
private theorem n7691_0_0j1 : SpanFeatureComponent (atomOwner ⟨7691,by decide⟩) 132 (⟨468882433,707788800,by decide,by decide⟩ : ℚ) (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7691_0_0v (by simp) n7691_0_0t1
private theorem n7691_0_0j2 : SpanFeatureComponent (atomOwner ⟨7691,by decide⟩) 132 (⟨468882433,707788800,by decide,by decide⟩ : ℚ) (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7691_0_0v (by simp) n7691_0_0t2
private theorem n7691_0_0j3 : SpanFeatureComponent (atomOwner ⟨7691,by decide⟩) 132 (⟨468882433,707788800,by decide,by decide⟩ : ℚ) (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7691_0_0v (by simp) n7691_0_0t3
private theorem n7691_0_0j5 : SpanFeatureComponent (atomOwner ⟨7691,by decide⟩) 132 (⟨468882433,707788800,by decide,by decide⟩ : ℚ) (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7691_0_0v (by simp) n7691_0_0t5
private theorem n7691_0_0j6 : SpanFeatureComponent (atomOwner ⟨7691,by decide⟩) 132 (⟨468882433,707788800,by decide,by decide⟩ : ℚ) (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7691_0_0v (fun _ => activeSpan132) n7691_0_0t6
private theorem n7691_0_0j7 : SpanFeatureComponent (atomOwner ⟨7691,by decide⟩) 132 (⟨468882433,707788800,by decide,by decide⟩ : ℚ) (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7691_0_0v (by simp) n7691_0_0t7
private theorem n7691_0_0j8 : SpanFeatureComponent (atomOwner ⟨7691,by decide⟩) 132 (⟨468882433,707788800,by decide,by decide⟩ : ℚ) (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7691_0_0v (by simp) n7691_0_0t8
private theorem n7691_0_0j9 : SpanFeatureComponent (atomOwner ⟨7691,by decide⟩) 132 (⟨468882433,707788800,by decide,by decide⟩ : ℚ) (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7691_0_0v (by simp) n7691_0_0t9
private theorem n7691_0_0j4 : SpanFeatureComponent (atomOwner ⟨7691,by decide⟩) 132 (⟨468882433,707788800,by decide,by decide⟩ : ℚ) (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7691_valid endpointValue7692_valid endpointPass7691_4
private theorem n7691_0_0j10 : SpanFeatureComponent (atomOwner ⟨7691,by decide⟩) 132 (⟨468882433,707788800,by decide,by decide⟩ : ℚ) (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7691_valid endpointValue7692_valid endpointPass7691_10
theorem atomReplay7691 : Numerics.SpanFeatureBounds (atomOwner ⟨7691,by decide⟩) (atomSpan ⟨7691,by decide⟩) (atomLeft ⟨7691,by decide⟩) (atomRight ⟨7691,by decide⟩) := by
  have hs : atomSpan ⟨7691,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7691,by decide⟩ = (⟨468882433,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7691,by decide⟩ = (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7691_0_0j0
  · exact n7691_0_0j1
  · exact n7691_0_0j2
  · exact n7691_0_0j3
  · exact n7691_0_0j4
  · exact n7691_0_0j5
  · exact n7691_0_0j6
  · exact n7691_0_0j7
  · exact n7691_0_0j8
  · exact n7691_0_0j9
  · exact n7691_0_0j10
private theorem n7692_0_0j0 : SpanFeatureComponent (atomOwner ⟨7692,by decide⟩) 132 (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7692_0_0v (by simp) n7692_0_0t0
private theorem n7692_0_0j1 : SpanFeatureComponent (atomOwner ⟨7692,by decide⟩) 132 (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7692_0_0v (by simp) n7692_0_0t1
private theorem n7692_0_0j2 : SpanFeatureComponent (atomOwner ⟨7692,by decide⟩) 132 (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7692_0_0v (by simp) n7692_0_0t2
private theorem n7692_0_0j3 : SpanFeatureComponent (atomOwner ⟨7692,by decide⟩) 132 (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7692_0_0v (by simp) n7692_0_0t3
private theorem n7692_0_0j5 : SpanFeatureComponent (atomOwner ⟨7692,by decide⟩) 132 (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7692_0_0v (by simp) n7692_0_0t5
private theorem n7692_0_0j6 : SpanFeatureComponent (atomOwner ⟨7692,by decide⟩) 132 (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7692_0_0v (fun _ => activeSpan132) n7692_0_0t6
private theorem n7692_0_0j7 : SpanFeatureComponent (atomOwner ⟨7692,by decide⟩) 132 (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7692_0_0v (by simp) n7692_0_0t7
private theorem n7692_0_0j8 : SpanFeatureComponent (atomOwner ⟨7692,by decide⟩) 132 (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7692_0_0v (by simp) n7692_0_0t8
private theorem n7692_0_0j9 : SpanFeatureComponent (atomOwner ⟨7692,by decide⟩) 132 (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7692_0_0v (by simp) n7692_0_0t9
private theorem n7692_0_0j4 : SpanFeatureComponent (atomOwner ⟨7692,by decide⟩) 132 (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7692_valid endpointValue7693_valid endpointPass7692_4
private theorem n7692_0_0j10 : SpanFeatureComponent (atomOwner ⟨7692,by decide⟩) 132 (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7692_valid endpointValue7693_valid endpointPass7692_10
theorem atomReplay7692 : Numerics.SpanFeatureBounds (atomOwner ⟨7692,by decide⟩) (atomSpan ⟨7692,by decide⟩) (atomLeft ⟨7692,by decide⟩) (atomRight ⟨7692,by decide⟩) := by
  have hs : atomSpan ⟨7692,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7692,by decide⟩ = (⟨1111441409,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7692,by decide⟩ = (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7692_0_0j0
  · exact n7692_0_0j1
  · exact n7692_0_0j2
  · exact n7692_0_0j3
  · exact n7692_0_0j4
  · exact n7692_0_0j5
  · exact n7692_0_0j6
  · exact n7692_0_0j7
  · exact n7692_0_0j8
  · exact n7692_0_0j9
  · exact n7692_0_0j10
private theorem n7693_0_0j0 : SpanFeatureComponent (atomOwner ⟨7693,by decide⟩) 132 (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7693_0_0v (by simp) n7693_0_0t0
private theorem n7693_0_0j1 : SpanFeatureComponent (atomOwner ⟨7693,by decide⟩) 132 (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7693_0_0v (by simp) n7693_0_0t1
private theorem n7693_0_0j2 : SpanFeatureComponent (atomOwner ⟨7693,by decide⟩) 132 (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7693_0_0v (by simp) n7693_0_0t2
private theorem n7693_0_0j3 : SpanFeatureComponent (atomOwner ⟨7693,by decide⟩) 132 (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7693_0_0v (by simp) n7693_0_0t3
private theorem n7693_0_0j5 : SpanFeatureComponent (atomOwner ⟨7693,by decide⟩) 132 (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7693_0_0v (by simp) n7693_0_0t5
private theorem n7693_0_0j6 : SpanFeatureComponent (atomOwner ⟨7693,by decide⟩) 132 (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7693_0_0v (fun _ => activeSpan132) n7693_0_0t6
private theorem n7693_0_0j7 : SpanFeatureComponent (atomOwner ⟨7693,by decide⟩) 132 (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7693_0_0v (by simp) n7693_0_0t7
private theorem n7693_0_0j8 : SpanFeatureComponent (atomOwner ⟨7693,by decide⟩) 132 (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7693_0_0v (by simp) n7693_0_0t8
private theorem n7693_0_0j9 : SpanFeatureComponent (atomOwner ⟨7693,by decide⟩) 132 (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7693_0_0v (by simp) n7693_0_0t9
private theorem n7693_0_0j4 : SpanFeatureComponent (atomOwner ⟨7693,by decide⟩) 132 (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7693_valid endpointValue7694_valid endpointPass7693_4
private theorem n7693_0_0j10 : SpanFeatureComponent (atomOwner ⟨7693,by decide⟩) 132 (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7693_valid endpointValue7694_valid endpointPass7693_10
theorem atomReplay7693 : Numerics.SpanFeatureBounds (atomOwner ⟨7693,by decide⟩) (atomSpan ⟨7693,by decide⟩) (atomLeft ⟨7693,by decide⟩) (atomRight ⟨7693,by decide⟩) := by
  have hs : atomSpan ⟨7693,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7693,by decide⟩ = (⟨3751170049,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7693,by decide⟩ = (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7693_0_0j0
  · exact n7693_0_0j1
  · exact n7693_0_0j2
  · exact n7693_0_0j3
  · exact n7693_0_0j4
  · exact n7693_0_0j5
  · exact n7693_0_0j6
  · exact n7693_0_0j7
  · exact n7693_0_0j8
  · exact n7693_0_0j9
  · exact n7693_0_0j10
private theorem n7694_0_0j0 : SpanFeatureComponent (atomOwner ⟨7694,by decide⟩) 132 (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) (⟨53,80,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7694_0_0v (by simp) n7694_0_0t0
private theorem n7694_0_0j1 : SpanFeatureComponent (atomOwner ⟨7694,by decide⟩) 132 (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) (⟨53,80,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7694_0_0v (by simp) n7694_0_0t1
private theorem n7694_0_0j2 : SpanFeatureComponent (atomOwner ⟨7694,by decide⟩) 132 (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) (⟨53,80,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7694_0_0v (by simp) n7694_0_0t2
private theorem n7694_0_0j3 : SpanFeatureComponent (atomOwner ⟨7694,by decide⟩) 132 (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) (⟨53,80,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7694_0_0v (by simp) n7694_0_0t3
private theorem n7694_0_0j5 : SpanFeatureComponent (atomOwner ⟨7694,by decide⟩) 132 (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) (⟨53,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7694_0_0v (by simp) n7694_0_0t5
private theorem n7694_0_0j6 : SpanFeatureComponent (atomOwner ⟨7694,by decide⟩) 132 (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) (⟨53,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7694_0_0v (fun _ => activeSpan132) n7694_0_0t6
private theorem n7694_0_0j7 : SpanFeatureComponent (atomOwner ⟨7694,by decide⟩) 132 (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) (⟨53,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7694_0_0v (by simp) n7694_0_0t7
private theorem n7694_0_0j8 : SpanFeatureComponent (atomOwner ⟨7694,by decide⟩) 132 (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) (⟨53,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7694_0_0v (by simp) n7694_0_0t8
private theorem n7694_0_0j9 : SpanFeatureComponent (atomOwner ⟨7694,by decide⟩) 132 (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) (⟨53,80,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7694_0_0v (by simp) n7694_0_0t9
private theorem n7694_0_0j4 : SpanFeatureComponent (atomOwner ⟨7694,by decide⟩) 132 (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) (⟨53,80,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7694_valid endpointValue7695_valid endpointPass7694_4
private theorem n7694_0_0j10 : SpanFeatureComponent (atomOwner ⟨7694,by decide⟩) 132 (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) (⟨53,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7694_valid endpointValue7695_valid endpointPass7694_10
theorem atomReplay7694 : Numerics.SpanFeatureBounds (atomOwner ⟨7694,by decide⟩) (atomSpan ⟨7694,by decide⟩) (atomLeft ⟨7694,by decide⟩) (atomRight ⟨7694,by decide⟩) := by
  have hs : atomSpan ⟨7694,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7694,by decide⟩ = (⟨30009802753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7694,by decide⟩ = (⟨53,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7694_0_0j0
  · exact n7694_0_0j1
  · exact n7694_0_0j2
  · exact n7694_0_0j3
  · exact n7694_0_0j4
  · exact n7694_0_0j5
  · exact n7694_0_0j6
  · exact n7694_0_0j7
  · exact n7694_0_0j8
  · exact n7694_0_0j9
  · exact n7694_0_0j10
private theorem n7695_0_0j0 : SpanFeatureComponent (atomOwner ⟨7695,by decide⟩) 132 (⟨53,80,by decide,by decide⟩ : ℚ) (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7695_0_0v (by simp) n7695_0_0t0
private theorem n7695_0_0j1 : SpanFeatureComponent (atomOwner ⟨7695,by decide⟩) 132 (⟨53,80,by decide,by decide⟩ : ℚ) (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7695_0_0v (by simp) n7695_0_0t1
private theorem n7695_0_0j2 : SpanFeatureComponent (atomOwner ⟨7695,by decide⟩) 132 (⟨53,80,by decide,by decide⟩ : ℚ) (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7695_0_0v (by simp) n7695_0_0t2
private theorem n7695_0_0j3 : SpanFeatureComponent (atomOwner ⟨7695,by decide⟩) 132 (⟨53,80,by decide,by decide⟩ : ℚ) (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7695_0_0v (by simp) n7695_0_0t3
private theorem n7695_0_0j5 : SpanFeatureComponent (atomOwner ⟨7695,by decide⟩) 132 (⟨53,80,by decide,by decide⟩ : ℚ) (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7695_0_0v (by simp) n7695_0_0t5
private theorem n7695_0_0j6 : SpanFeatureComponent (atomOwner ⟨7695,by decide⟩) 132 (⟨53,80,by decide,by decide⟩ : ℚ) (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7695_0_0v (fun _ => activeSpan132) n7695_0_0t6
private theorem n7695_0_0j7 : SpanFeatureComponent (atomOwner ⟨7695,by decide⟩) 132 (⟨53,80,by decide,by decide⟩ : ℚ) (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7695_0_0v (by simp) n7695_0_0t7
private theorem n7695_0_0j8 : SpanFeatureComponent (atomOwner ⟨7695,by decide⟩) 132 (⟨53,80,by decide,by decide⟩ : ℚ) (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7695_0_0v (by simp) n7695_0_0t8
private theorem n7695_0_0j9 : SpanFeatureComponent (atomOwner ⟨7695,by decide⟩) 132 (⟨53,80,by decide,by decide⟩ : ℚ) (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7695_0_0v (by simp) n7695_0_0t9
private theorem n7695_0_0j4 : SpanFeatureComponent (atomOwner ⟨7695,by decide⟩) 132 (⟨53,80,by decide,by decide⟩ : ℚ) (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7695_valid endpointValue7696_valid endpointPass7695_4
private theorem n7695_0_0j10 : SpanFeatureComponent (atomOwner ⟨7695,by decide⟩) 132 (⟨53,80,by decide,by decide⟩ : ℚ) (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7695_valid endpointValue7696_valid endpointPass7695_10
theorem atomReplay7695 : Numerics.SpanFeatureBounds (atomOwner ⟨7695,by decide⟩) (atomSpan ⟨7695,by decide⟩) (atomLeft ⟨7695,by decide⟩) (atomRight ⟨7695,by decide⟩) := by
  have hs : atomSpan ⟨7695,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7695,by decide⟩ = (⟨53,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7695,by decide⟩ = (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7695_0_0j0
  · exact n7695_0_0j1
  · exact n7695_0_0j2
  · exact n7695_0_0j3
  · exact n7695_0_0j4
  · exact n7695_0_0j5
  · exact n7695_0_0j6
  · exact n7695_0_0j7
  · exact n7695_0_0j8
  · exact n7695_0_0j9
  · exact n7695_0_0j10
private theorem n7696_0_0j0 : SpanFeatureComponent (atomOwner ⟨7696,by decide⟩) 132 (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7696_0_0v (by simp) n7696_0_0t0
private theorem n7696_0_0j1 : SpanFeatureComponent (atomOwner ⟨7696,by decide⟩) 132 (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7696_0_0v (by simp) n7696_0_0t1
private theorem n7696_0_0j2 : SpanFeatureComponent (atomOwner ⟨7696,by decide⟩) 132 (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7696_0_0v (by simp) n7696_0_0t2
private theorem n7696_0_0j3 : SpanFeatureComponent (atomOwner ⟨7696,by decide⟩) 132 (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7696_0_0v (by simp) n7696_0_0t3
private theorem n7696_0_0j5 : SpanFeatureComponent (atomOwner ⟨7696,by decide⟩) 132 (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7696_0_0v (by simp) n7696_0_0t5
private theorem n7696_0_0j6 : SpanFeatureComponent (atomOwner ⟨7696,by decide⟩) 132 (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7696_0_0v (fun _ => activeSpan132) n7696_0_0t6
private theorem n7696_0_0j7 : SpanFeatureComponent (atomOwner ⟨7696,by decide⟩) 132 (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7696_0_0v (by simp) n7696_0_0t7
private theorem n7696_0_0j8 : SpanFeatureComponent (atomOwner ⟨7696,by decide⟩) 132 (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7696_0_0v (by simp) n7696_0_0t8
private theorem n7696_0_0j9 : SpanFeatureComponent (atomOwner ⟨7696,by decide⟩) 132 (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7696_0_0v (by simp) n7696_0_0t9
private theorem n7696_0_0j4 : SpanFeatureComponent (atomOwner ⟨7696,by decide⟩) 132 (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7696_valid endpointValue7697_valid endpointPass7696_4
private theorem n7696_0_0j10 : SpanFeatureComponent (atomOwner ⟨7696,by decide⟩) 132 (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7696_valid endpointValue7697_valid endpointPass7696_10
theorem atomReplay7696 : Numerics.SpanFeatureBounds (atomOwner ⟨7696,by decide⟩) (atomSpan ⟨7696,by decide⟩) (atomLeft ⟨7696,by decide⟩) (atomRight ⟨7696,by decide⟩) := by
  have hs : atomSpan ⟨7696,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7696,by decide⟩ = (⟨30010687487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7696,by decide⟩ = (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7696_0_0j0
  · exact n7696_0_0j1
  · exact n7696_0_0j2
  · exact n7696_0_0j3
  · exact n7696_0_0j4
  · exact n7696_0_0j5
  · exact n7696_0_0j6
  · exact n7696_0_0j7
  · exact n7696_0_0j8
  · exact n7696_0_0j9
  · exact n7696_0_0j10
private theorem n7697_0_0j0 : SpanFeatureComponent (atomOwner ⟨7697,by decide⟩) 132 (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7697_0_0v (by simp) n7697_0_0t0
private theorem n7697_0_0j1 : SpanFeatureComponent (atomOwner ⟨7697,by decide⟩) 132 (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7697_0_0v (by simp) n7697_0_0t1
private theorem n7697_0_0j2 : SpanFeatureComponent (atomOwner ⟨7697,by decide⟩) 132 (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7697_0_0v (by simp) n7697_0_0t2
private theorem n7697_0_0j3 : SpanFeatureComponent (atomOwner ⟨7697,by decide⟩) 132 (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7697_0_0v (by simp) n7697_0_0t3
private theorem n7697_0_0j5 : SpanFeatureComponent (atomOwner ⟨7697,by decide⟩) 132 (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7697_0_0v (by simp) n7697_0_0t5
private theorem n7697_0_0j6 : SpanFeatureComponent (atomOwner ⟨7697,by decide⟩) 132 (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7697_0_0v (fun _ => activeSpan132) n7697_0_0t6
private theorem n7697_0_0j7 : SpanFeatureComponent (atomOwner ⟨7697,by decide⟩) 132 (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7697_0_0v (by simp) n7697_0_0t7
private theorem n7697_0_0j8 : SpanFeatureComponent (atomOwner ⟨7697,by decide⟩) 132 (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7697_0_0v (by simp) n7697_0_0t8
private theorem n7697_0_0j9 : SpanFeatureComponent (atomOwner ⟨7697,by decide⟩) 132 (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7697_0_0v (by simp) n7697_0_0t9
private theorem n7697_0_0j4 : SpanFeatureComponent (atomOwner ⟨7697,by decide⟩) 132 (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7697_valid endpointValue7698_valid endpointPass7697_4
private theorem n7697_0_0j10 : SpanFeatureComponent (atomOwner ⟨7697,by decide⟩) 132 (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7697_valid endpointValue7698_valid endpointPass7697_10
theorem atomReplay7697 : Numerics.SpanFeatureBounds (atomOwner ⟨7697,by decide⟩) (atomSpan ⟨7697,by decide⟩) (atomLeft ⟨7697,by decide⟩) (atomRight ⟨7697,by decide⟩) := by
  have hs : atomSpan ⟨7697,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7697,by decide⟩ = (⟨3751391231,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7697,by decide⟩ = (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7697_0_0j0
  · exact n7697_0_0j1
  · exact n7697_0_0j2
  · exact n7697_0_0j3
  · exact n7697_0_0j4
  · exact n7697_0_0j5
  · exact n7697_0_0j6
  · exact n7697_0_0j7
  · exact n7697_0_0j8
  · exact n7697_0_0j9
  · exact n7697_0_0j10
private theorem n7698_0_0j0 : SpanFeatureComponent (atomOwner ⟨7698,by decide⟩) 132 (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) (⟨468937727,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7698_0_0v (by simp) n7698_0_0t0
private theorem n7698_0_0j1 : SpanFeatureComponent (atomOwner ⟨7698,by decide⟩) 132 (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) (⟨468937727,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7698_0_0v (by simp) n7698_0_0t1
private theorem n7698_0_0j2 : SpanFeatureComponent (atomOwner ⟨7698,by decide⟩) 132 (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) (⟨468937727,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7698_0_0v (by simp) n7698_0_0t2
private theorem n7698_0_0j3 : SpanFeatureComponent (atomOwner ⟨7698,by decide⟩) 132 (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) (⟨468937727,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7698_0_0v (by simp) n7698_0_0t3
private theorem n7698_0_0j5 : SpanFeatureComponent (atomOwner ⟨7698,by decide⟩) 132 (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) (⟨468937727,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7698_0_0v (by simp) n7698_0_0t5
private theorem n7698_0_0j6 : SpanFeatureComponent (atomOwner ⟨7698,by decide⟩) 132 (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) (⟨468937727,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7698_0_0v (fun _ => activeSpan132) n7698_0_0t6
private theorem n7698_0_0j7 : SpanFeatureComponent (atomOwner ⟨7698,by decide⟩) 132 (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) (⟨468937727,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7698_0_0v (by simp) n7698_0_0t7
private theorem n7698_0_0j8 : SpanFeatureComponent (atomOwner ⟨7698,by decide⟩) 132 (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) (⟨468937727,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7698_0_0v (by simp) n7698_0_0t8
private theorem n7698_0_0j9 : SpanFeatureComponent (atomOwner ⟨7698,by decide⟩) 132 (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) (⟨468937727,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7698_0_0v (by simp) n7698_0_0t9
private theorem n7698_0_0j4 : SpanFeatureComponent (atomOwner ⟨7698,by decide⟩) 132 (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) (⟨468937727,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7698_valid endpointValue7699_valid endpointPass7698_4
private theorem n7698_0_0j10 : SpanFeatureComponent (atomOwner ⟨7698,by decide⟩) 132 (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) (⟨468937727,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7698_valid endpointValue7699_valid endpointPass7698_10
theorem atomReplay7698 : Numerics.SpanFeatureBounds (atomOwner ⟨7698,by decide⟩) (atomSpan ⟨7698,by decide⟩) (atomLeft ⟨7698,by decide⟩) (atomRight ⟨7698,by decide⟩) := by
  have hs : atomSpan ⟨7698,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7698,by decide⟩ = (⟨1111539711,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7698,by decide⟩ = (⟨468937727,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7698_0_0j0
  · exact n7698_0_0j1
  · exact n7698_0_0j2
  · exact n7698_0_0j3
  · exact n7698_0_0j4
  · exact n7698_0_0j5
  · exact n7698_0_0j6
  · exact n7698_0_0j7
  · exact n7698_0_0j8
  · exact n7698_0_0j9
  · exact n7698_0_0j10
private theorem n7699_0_0j0 : SpanFeatureComponent (atomOwner ⟨7699,by decide⟩) 132 (⟨468937727,707788800,by decide,by decide⟩ : ℚ) (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7699_0_0v (by simp) n7699_0_0t0
private theorem n7699_0_0j1 : SpanFeatureComponent (atomOwner ⟨7699,by decide⟩) 132 (⟨468937727,707788800,by decide,by decide⟩ : ℚ) (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7699_0_0v (by simp) n7699_0_0t1
private theorem n7699_0_0j2 : SpanFeatureComponent (atomOwner ⟨7699,by decide⟩) 132 (⟨468937727,707788800,by decide,by decide⟩ : ℚ) (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7699_0_0v (by simp) n7699_0_0t2
private theorem n7699_0_0j3 : SpanFeatureComponent (atomOwner ⟨7699,by decide⟩) 132 (⟨468937727,707788800,by decide,by decide⟩ : ℚ) (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7699_0_0v (by simp) n7699_0_0t3
private theorem n7699_0_0j5 : SpanFeatureComponent (atomOwner ⟨7699,by decide⟩) 132 (⟨468937727,707788800,by decide,by decide⟩ : ℚ) (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7699_0_0v (by simp) n7699_0_0t5
private theorem n7699_0_0j6 : SpanFeatureComponent (atomOwner ⟨7699,by decide⟩) 132 (⟨468937727,707788800,by decide,by decide⟩ : ℚ) (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7699_0_0v (fun _ => activeSpan132) n7699_0_0t6
private theorem n7699_0_0j7 : SpanFeatureComponent (atomOwner ⟨7699,by decide⟩) 132 (⟨468937727,707788800,by decide,by decide⟩ : ℚ) (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7699_0_0v (by simp) n7699_0_0t7
private theorem n7699_0_0j8 : SpanFeatureComponent (atomOwner ⟨7699,by decide⟩) 132 (⟨468937727,707788800,by decide,by decide⟩ : ℚ) (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7699_0_0v (by simp) n7699_0_0t8
private theorem n7699_0_0j9 : SpanFeatureComponent (atomOwner ⟨7699,by decide⟩) 132 (⟨468937727,707788800,by decide,by decide⟩ : ℚ) (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7699_0_0v (by simp) n7699_0_0t9
private theorem n7699_0_0j4 : SpanFeatureComponent (atomOwner ⟨7699,by decide⟩) 132 (⟨468937727,707788800,by decide,by decide⟩ : ℚ) (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7699_valid endpointValue7700_valid endpointPass7699_4
private theorem n7699_0_0j10 : SpanFeatureComponent (atomOwner ⟨7699,by decide⟩) 132 (⟨468937727,707788800,by decide,by decide⟩ : ℚ) (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7699_valid endpointValue7700_valid endpointPass7699_10
theorem atomReplay7699 : Numerics.SpanFeatureBounds (atomOwner ⟨7699,by decide⟩) (atomSpan ⟨7699,by decide⟩) (atomLeft ⟨7699,by decide⟩) (atomRight ⟨7699,by decide⟩) := by
  have hs : atomSpan ⟨7699,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7699,by decide⟩ = (⟨468937727,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7699,by decide⟩ = (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7699_0_0j0
  · exact n7699_0_0j1
  · exact n7699_0_0j2
  · exact n7699_0_0j3
  · exact n7699_0_0j4
  · exact n7699_0_0j5
  · exact n7699_0_0j6
  · exact n7699_0_0j7
  · exact n7699_0_0j8
  · exact n7699_0_0j9
  · exact n7699_0_0j10
private theorem n7700_0_0j0 : SpanFeatureComponent (atomOwner ⟨7700,by decide⟩) 132 (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) (⟨138948607,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7700_0_0v (by simp) n7700_0_0t0
private theorem n7700_0_0j1 : SpanFeatureComponent (atomOwner ⟨7700,by decide⟩) 132 (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) (⟨138948607,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7700_0_0v (by simp) n7700_0_0t1
private theorem n7700_0_0j2 : SpanFeatureComponent (atomOwner ⟨7700,by decide⟩) 132 (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) (⟨138948607,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7700_0_0v (by simp) n7700_0_0t2
private theorem n7700_0_0j3 : SpanFeatureComponent (atomOwner ⟨7700,by decide⟩) 132 (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) (⟨138948607,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7700_0_0v (by simp) n7700_0_0t3
private theorem n7700_0_0j5 : SpanFeatureComponent (atomOwner ⟨7700,by decide⟩) 132 (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) (⟨138948607,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7700_0_0v (by simp) n7700_0_0t5
private theorem n7700_0_0j6 : SpanFeatureComponent (atomOwner ⟨7700,by decide⟩) 132 (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) (⟨138948607,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7700_0_0v (fun _ => activeSpan132) n7700_0_0t6
private theorem n7700_0_0j7 : SpanFeatureComponent (atomOwner ⟨7700,by decide⟩) 132 (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) (⟨138948607,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7700_0_0v (by simp) n7700_0_0t7
private theorem n7700_0_0j8 : SpanFeatureComponent (atomOwner ⟨7700,by decide⟩) 132 (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) (⟨138948607,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7700_0_0v (by simp) n7700_0_0t8
private theorem n7700_0_0j9 : SpanFeatureComponent (atomOwner ⟨7700,by decide⟩) 132 (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) (⟨138948607,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7700_0_0v (by simp) n7700_0_0t9
private theorem n7700_0_0j4 : SpanFeatureComponent (atomOwner ⟨7700,by decide⟩) 132 (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) (⟨138948607,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7700_valid endpointValue7701_valid endpointPass7700_4
private theorem n7700_0_0j10 : SpanFeatureComponent (atomOwner ⟨7700,by decide⟩) 132 (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) (⟨138948607,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7700_valid endpointValue7701_valid endpointPass7700_10
theorem atomReplay7700 : Numerics.SpanFeatureBounds (atomOwner ⟨7700,by decide⟩) (atomSpan ⟨7700,by decide⟩) (atomLeft ⟨7700,by decide⟩) (atomRight ⟨7700,by decide⟩) := by
  have hs : atomSpan ⟨7700,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7700,by decide⟩ = (⟨6002491367,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7700,by decide⟩ = (⟨138948607,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7700_0_0j0
  · exact n7700_0_0j1
  · exact n7700_0_0j2
  · exact n7700_0_0j3
  · exact n7700_0_0j4
  · exact n7700_0_0j5
  · exact n7700_0_0j6
  · exact n7700_0_0j7
  · exact n7700_0_0j8
  · exact n7700_0_0j9
  · exact n7700_0_0j10
private theorem n7701_0_0j0 : SpanFeatureComponent (atomOwner ⟨7701,by decide⟩) 132 (⟨138948607,209715200,by decide,by decide⟩ : ℚ) (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7701_0_0v (by simp) n7701_0_0t0
private theorem n7701_0_0j1 : SpanFeatureComponent (atomOwner ⟨7701,by decide⟩) 132 (⟨138948607,209715200,by decide,by decide⟩ : ℚ) (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7701_0_0v (by simp) n7701_0_0t1
private theorem n7701_0_0j2 : SpanFeatureComponent (atomOwner ⟨7701,by decide⟩) 132 (⟨138948607,209715200,by decide,by decide⟩ : ℚ) (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7701_0_0v (by simp) n7701_0_0t2
private theorem n7701_0_0j3 : SpanFeatureComponent (atomOwner ⟨7701,by decide⟩) 132 (⟨138948607,209715200,by decide,by decide⟩ : ℚ) (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7701_0_0v (by simp) n7701_0_0t3
private theorem n7701_0_0j5 : SpanFeatureComponent (atomOwner ⟨7701,by decide⟩) 132 (⟨138948607,209715200,by decide,by decide⟩ : ℚ) (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7701_0_0v (by simp) n7701_0_0t5
private theorem n7701_0_0j6 : SpanFeatureComponent (atomOwner ⟨7701,by decide⟩) 132 (⟨138948607,209715200,by decide,by decide⟩ : ℚ) (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7701_0_0v (fun _ => activeSpan132) n7701_0_0t6
private theorem n7701_0_0j7 : SpanFeatureComponent (atomOwner ⟨7701,by decide⟩) 132 (⟨138948607,209715200,by decide,by decide⟩ : ℚ) (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7701_0_0v (by simp) n7701_0_0t7
private theorem n7701_0_0j8 : SpanFeatureComponent (atomOwner ⟨7701,by decide⟩) 132 (⟨138948607,209715200,by decide,by decide⟩ : ℚ) (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7701_0_0v (by simp) n7701_0_0t8
private theorem n7701_0_0j9 : SpanFeatureComponent (atomOwner ⟨7701,by decide⟩) 132 (⟨138948607,209715200,by decide,by decide⟩ : ℚ) (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7701_0_0v (by simp) n7701_0_0t9
private theorem n7701_0_0j4 : SpanFeatureComponent (atomOwner ⟨7701,by decide⟩) 132 (⟨138948607,209715200,by decide,by decide⟩ : ℚ) (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7701_valid endpointValue7702_valid endpointPass7701_4
private theorem n7701_0_0j10 : SpanFeatureComponent (atomOwner ⟨7701,by decide⟩) 132 (⟨138948607,209715200,by decide,by decide⟩ : ℚ) (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7701_valid endpointValue7702_valid endpointPass7701_10
theorem atomReplay7701 : Numerics.SpanFeatureBounds (atomOwner ⟨7701,by decide⟩) (atomSpan ⟨7701,by decide⟩) (atomLeft ⟨7701,by decide⟩) (atomRight ⟨7701,by decide⟩) := by
  have hs : atomSpan ⟨7701,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7701,by decide⟩ = (⟨138948607,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7701,by decide⟩ = (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7701_0_0j0
  · exact n7701_0_0j1
  · exact n7701_0_0j2
  · exact n7701_0_0j3
  · exact n7701_0_0j4
  · exact n7701_0_0j5
  · exact n7701_0_0j6
  · exact n7701_0_0j7
  · exact n7701_0_0j8
  · exact n7701_0_0j9
  · exact n7701_0_0j10
private theorem n7702_0_0j0 : SpanFeatureComponent (atomOwner ⟨7702,by decide⟩) 132 (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) (⟨58620671,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7702_0_0v (by simp) n7702_0_0t0
private theorem n7702_0_0j1 : SpanFeatureComponent (atomOwner ⟨7702,by decide⟩) 132 (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) (⟨58620671,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7702_0_0v (by simp) n7702_0_0t1
private theorem n7702_0_0j2 : SpanFeatureComponent (atomOwner ⟨7702,by decide⟩) 132 (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) (⟨58620671,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7702_0_0v (by simp) n7702_0_0t2
private theorem n7702_0_0j3 : SpanFeatureComponent (atomOwner ⟨7702,by decide⟩) 132 (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) (⟨58620671,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7702_0_0v (by simp) n7702_0_0t3
private theorem n7702_0_0j5 : SpanFeatureComponent (atomOwner ⟨7702,by decide⟩) 132 (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) (⟨58620671,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7702_0_0v (by simp) n7702_0_0t5
private theorem n7702_0_0j6 : SpanFeatureComponent (atomOwner ⟨7702,by decide⟩) 132 (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) (⟨58620671,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7702_0_0v (fun _ => activeSpan132) n7702_0_0t6
private theorem n7702_0_0j7 : SpanFeatureComponent (atomOwner ⟨7702,by decide⟩) 132 (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) (⟨58620671,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7702_0_0v (by simp) n7702_0_0t7
private theorem n7702_0_0j8 : SpanFeatureComponent (atomOwner ⟨7702,by decide⟩) 132 (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) (⟨58620671,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7702_0_0v (by simp) n7702_0_0t8
private theorem n7702_0_0j9 : SpanFeatureComponent (atomOwner ⟨7702,by decide⟩) 132 (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) (⟨58620671,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7702_0_0v (by simp) n7702_0_0t9
private theorem n7702_0_0j4 : SpanFeatureComponent (atomOwner ⟨7702,by decide⟩) 132 (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) (⟨58620671,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7702_valid endpointValue7703_valid endpointPass7702_4
private theorem n7702_0_0j10 : SpanFeatureComponent (atomOwner ⟨7702,by decide⟩) 132 (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) (⟨58620671,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7702_valid endpointValue7703_valid endpointPass7702_10
theorem atomReplay7702 : Numerics.SpanFeatureBounds (atomOwner ⟨7702,by decide⟩) (atomSpan ⟨7702,by decide⟩) (atomLeft ⟨7702,by decide⟩) (atomRight ⟨7702,by decide⟩) := by
  have hs : atomSpan ⟨7702,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7702,by decide⟩ = (⟨30013341353,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7702,by decide⟩ = (⟨58620671,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7702_0_0j0
  · exact n7702_0_0j1
  · exact n7702_0_0j2
  · exact n7702_0_0j3
  · exact n7702_0_0j4
  · exact n7702_0_0j5
  · exact n7702_0_0j6
  · exact n7702_0_0j7
  · exact n7702_0_0j8
  · exact n7702_0_0j9
  · exact n7702_0_0j10
private theorem n7703_0_0j0 : SpanFeatureComponent (atomOwner ⟨7703,by decide⟩) 132 (⟨58620671,88473600,by decide,by decide⟩ : ℚ) (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7703_0_0v (by simp) n7703_0_0t0
private theorem n7703_0_0j1 : SpanFeatureComponent (atomOwner ⟨7703,by decide⟩) 132 (⟨58620671,88473600,by decide,by decide⟩ : ℚ) (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7703_0_0v (by simp) n7703_0_0t1
private theorem n7703_0_0j2 : SpanFeatureComponent (atomOwner ⟨7703,by decide⟩) 132 (⟨58620671,88473600,by decide,by decide⟩ : ℚ) (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7703_0_0v (by simp) n7703_0_0t2
private theorem n7703_0_0j3 : SpanFeatureComponent (atomOwner ⟨7703,by decide⟩) 132 (⟨58620671,88473600,by decide,by decide⟩ : ℚ) (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7703_0_0v (by simp) n7703_0_0t3
private theorem n7703_0_0j5 : SpanFeatureComponent (atomOwner ⟨7703,by decide⟩) 132 (⟨58620671,88473600,by decide,by decide⟩ : ℚ) (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7703_0_0v (by simp) n7703_0_0t5
private theorem n7703_0_0j6 : SpanFeatureComponent (atomOwner ⟨7703,by decide⟩) 132 (⟨58620671,88473600,by decide,by decide⟩ : ℚ) (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7703_0_0v (fun _ => activeSpan132) n7703_0_0t6
private theorem n7703_0_0j7 : SpanFeatureComponent (atomOwner ⟨7703,by decide⟩) 132 (⟨58620671,88473600,by decide,by decide⟩ : ℚ) (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7703_0_0v (by simp) n7703_0_0t7
private theorem n7703_0_0j8 : SpanFeatureComponent (atomOwner ⟨7703,by decide⟩) 132 (⟨58620671,88473600,by decide,by decide⟩ : ℚ) (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7703_0_0v (by simp) n7703_0_0t8
private theorem n7703_0_0j9 : SpanFeatureComponent (atomOwner ⟨7703,by decide⟩) 132 (⟨58620671,88473600,by decide,by decide⟩ : ℚ) (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7703_0_0v (by simp) n7703_0_0t9
private theorem n7703_0_0j4 : SpanFeatureComponent (atomOwner ⟨7703,by decide⟩) 132 (⟨58620671,88473600,by decide,by decide⟩ : ℚ) (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7703_valid endpointValue7704_valid endpointPass7703_4
private theorem n7703_0_0j10 : SpanFeatureComponent (atomOwner ⟨7703,by decide⟩) 132 (⟨58620671,88473600,by decide,by decide⟩ : ℚ) (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7703_valid endpointValue7704_valid endpointPass7703_10
theorem atomReplay7703 : Numerics.SpanFeatureBounds (atomOwner ⟨7703,by decide⟩) (atomSpan ⟨7703,by decide⟩) (atomLeft ⟨7703,by decide⟩) (atomRight ⟨7703,by decide⟩) := by
  have hs : atomSpan ⟨7703,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7703,by decide⟩ = (⟨58620671,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7703,by decide⟩ = (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7703_0_0j0
  · exact n7703_0_0j1
  · exact n7703_0_0j2
  · exact n7703_0_0j3
  · exact n7703_0_0j4
  · exact n7703_0_0j5
  · exact n7703_0_0j6
  · exact n7703_0_0j7
  · exact n7703_0_0j8
  · exact n7703_0_0j9
  · exact n7703_0_0j10
private theorem n7704_0_0j0 : SpanFeatureComponent (atomOwner ⟨7704,by decide⟩) 132 (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) (⟨150073339,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7704_0_0v (by simp) n7704_0_0t0
private theorem n7704_0_0j1 : SpanFeatureComponent (atomOwner ⟨7704,by decide⟩) 132 (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) (⟨150073339,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7704_0_0v (by simp) n7704_0_0t1
private theorem n7704_0_0j2 : SpanFeatureComponent (atomOwner ⟨7704,by decide⟩) 132 (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) (⟨150073339,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7704_0_0v (by simp) n7704_0_0t2
private theorem n7704_0_0j3 : SpanFeatureComponent (atomOwner ⟨7704,by decide⟩) 132 (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) (⟨150073339,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7704_0_0v (by simp) n7704_0_0t3
private theorem n7704_0_0j5 : SpanFeatureComponent (atomOwner ⟨7704,by decide⟩) 132 (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) (⟨150073339,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7704_0_0v (by simp) n7704_0_0t5
private theorem n7704_0_0j6 : SpanFeatureComponent (atomOwner ⟨7704,by decide⟩) 132 (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) (⟨150073339,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7704_0_0v (fun _ => activeSpan132) n7704_0_0t6
private theorem n7704_0_0j7 : SpanFeatureComponent (atomOwner ⟨7704,by decide⟩) 132 (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) (⟨150073339,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7704_0_0v (by simp) n7704_0_0t7
private theorem n7704_0_0j8 : SpanFeatureComponent (atomOwner ⟨7704,by decide⟩) 132 (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) (⟨150073339,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7704_0_0v (by simp) n7704_0_0t8
private theorem n7704_0_0j9 : SpanFeatureComponent (atomOwner ⟨7704,by decide⟩) 132 (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) (⟨150073339,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7704_0_0v (by simp) n7704_0_0t9
private theorem n7704_0_0j4 : SpanFeatureComponent (atomOwner ⟨7704,by decide⟩) 132 (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) (⟨150073339,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7704_valid endpointValue7705_valid endpointPass7704_4
private theorem n7704_0_0j10 : SpanFeatureComponent (atomOwner ⟨7704,by decide⟩) 132 (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) (⟨150073339,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7704_valid endpointValue7705_valid endpointPass7704_10
theorem atomReplay7704 : Numerics.SpanFeatureBounds (atomOwner ⟨7704,by decide⟩) (atomSpan ⟨7704,by decide⟩) (atomLeft ⟨7704,by decide⟩) (atomRight ⟨7704,by decide⟩) := by
  have hs : atomSpan ⟨7704,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7704,by decide⟩ = (⟨1111637989,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7704,by decide⟩ = (⟨150073339,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7704_0_0j0
  · exact n7704_0_0j1
  · exact n7704_0_0j2
  · exact n7704_0_0j3
  · exact n7704_0_0j4
  · exact n7704_0_0j5
  · exact n7704_0_0j6
  · exact n7704_0_0j7
  · exact n7704_0_0j8
  · exact n7704_0_0j9
  · exact n7704_0_0j10
private theorem n7705_0_0j0 : SpanFeatureComponent (atomOwner ⟨7705,by decide⟩) 132 (⟨150073339,226492416,by decide,by decide⟩ : ℚ) (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7705_0_0v (by simp) n7705_0_0t0
private theorem n7705_0_0j1 : SpanFeatureComponent (atomOwner ⟨7705,by decide⟩) 132 (⟨150073339,226492416,by decide,by decide⟩ : ℚ) (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7705_0_0v (by simp) n7705_0_0t1
private theorem n7705_0_0j2 : SpanFeatureComponent (atomOwner ⟨7705,by decide⟩) 132 (⟨150073339,226492416,by decide,by decide⟩ : ℚ) (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7705_0_0v (by simp) n7705_0_0t2
private theorem n7705_0_0j3 : SpanFeatureComponent (atomOwner ⟨7705,by decide⟩) 132 (⟨150073339,226492416,by decide,by decide⟩ : ℚ) (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7705_0_0v (by simp) n7705_0_0t3
private theorem n7705_0_0j5 : SpanFeatureComponent (atomOwner ⟨7705,by decide⟩) 132 (⟨150073339,226492416,by decide,by decide⟩ : ℚ) (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7705_0_0v (by simp) n7705_0_0t5
private theorem n7705_0_0j6 : SpanFeatureComponent (atomOwner ⟨7705,by decide⟩) 132 (⟨150073339,226492416,by decide,by decide⟩ : ℚ) (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7705_0_0v (fun _ => activeSpan132) n7705_0_0t6
private theorem n7705_0_0j7 : SpanFeatureComponent (atomOwner ⟨7705,by decide⟩) 132 (⟨150073339,226492416,by decide,by decide⟩ : ℚ) (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7705_0_0v (by simp) n7705_0_0t7
private theorem n7705_0_0j8 : SpanFeatureComponent (atomOwner ⟨7705,by decide⟩) 132 (⟨150073339,226492416,by decide,by decide⟩ : ℚ) (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7705_0_0v (by simp) n7705_0_0t8
private theorem n7705_0_0j9 : SpanFeatureComponent (atomOwner ⟨7705,by decide⟩) 132 (⟨150073339,226492416,by decide,by decide⟩ : ℚ) (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7705_0_0v (by simp) n7705_0_0t9
private theorem n7705_0_0j4 : SpanFeatureComponent (atomOwner ⟨7705,by decide⟩) 132 (⟨150073339,226492416,by decide,by decide⟩ : ℚ) (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7705_valid endpointValue7706_valid endpointPass7705_4
private theorem n7705_0_0j10 : SpanFeatureComponent (atomOwner ⟨7705,by decide⟩) 132 (⟨150073339,226492416,by decide,by decide⟩ : ℚ) (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7705_valid endpointValue7706_valid endpointPass7705_10
theorem atomReplay7705 : Numerics.SpanFeatureBounds (atomOwner ⟨7705,by decide⟩) (atomSpan ⟨7705,by decide⟩) (atomLeft ⟨7705,by decide⟩) (atomRight ⟨7705,by decide⟩) := by
  have hs : atomSpan ⟨7705,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7705,by decide⟩ = (⟨150073339,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7705,by decide⟩ = (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7705_0_0j0
  · exact n7705_0_0j1
  · exact n7705_0_0j2
  · exact n7705_0_0j3
  · exact n7705_0_0j4
  · exact n7705_0_0j5
  · exact n7705_0_0j6
  · exact n7705_0_0j7
  · exact n7705_0_0j8
  · exact n7705_0_0j9
  · exact n7705_0_0j10
private theorem n7706_0_0j0 : SpanFeatureComponent (atomOwner ⟨7706,by decide⟩) 132 (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) (⟨17370111,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7706_0_0v (by simp) n7706_0_0t0
private theorem n7706_0_0j1 : SpanFeatureComponent (atomOwner ⟨7706,by decide⟩) 132 (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) (⟨17370111,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7706_0_0v (by simp) n7706_0_0t1
private theorem n7706_0_0j2 : SpanFeatureComponent (atomOwner ⟨7706,by decide⟩) 132 (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) (⟨17370111,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7706_0_0v (by simp) n7706_0_0t2
private theorem n7706_0_0j3 : SpanFeatureComponent (atomOwner ⟨7706,by decide⟩) 132 (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) (⟨17370111,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7706_0_0v (by simp) n7706_0_0t3
private theorem n7706_0_0j5 : SpanFeatureComponent (atomOwner ⟨7706,by decide⟩) 132 (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) (⟨17370111,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7706_0_0v (by simp) n7706_0_0t5
private theorem n7706_0_0j6 : SpanFeatureComponent (atomOwner ⟨7706,by decide⟩) 132 (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) (⟨17370111,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7706_0_0v (fun _ => activeSpan132) n7706_0_0t6
private theorem n7706_0_0j7 : SpanFeatureComponent (atomOwner ⟨7706,by decide⟩) 132 (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) (⟨17370111,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7706_0_0v (by simp) n7706_0_0t7
private theorem n7706_0_0j8 : SpanFeatureComponent (atomOwner ⟨7706,by decide⟩) 132 (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) (⟨17370111,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7706_0_0v (by simp) n7706_0_0t8
private theorem n7706_0_0j9 : SpanFeatureComponent (atomOwner ⟨7706,by decide⟩) 132 (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) (⟨17370111,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7706_0_0v (by simp) n7706_0_0t9
private theorem n7706_0_0j4 : SpanFeatureComponent (atomOwner ⟨7706,by decide⟩) 132 (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) (⟨17370111,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7706_valid endpointValue7707_valid endpointPass7706_4
private theorem n7706_0_0j10 : SpanFeatureComponent (atomOwner ⟨7706,by decide⟩) 132 (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) (⟨17370111,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7706_valid endpointValue7707_valid endpointPass7706_10
theorem atomReplay7706 : Numerics.SpanFeatureBounds (atomOwner ⟨7706,by decide⟩) (atomSpan ⟨7706,by decide⟩) (atomLeft ⟨7706,by decide⟩) (atomRight ⟨7706,by decide⟩) := by
  have hs : atomSpan ⟨7706,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7706,by decide⟩ = (⟨30015109837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7706,by decide⟩ = (⟨17370111,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7706_0_0j0
  · exact n7706_0_0j1
  · exact n7706_0_0j2
  · exact n7706_0_0j3
  · exact n7706_0_0j4
  · exact n7706_0_0j5
  · exact n7706_0_0j6
  · exact n7706_0_0j7
  · exact n7706_0_0j8
  · exact n7706_0_0j9
  · exact n7706_0_0j10
private theorem n7707_0_0j0 : SpanFeatureComponent (atomOwner ⟨7707,by decide⟩) 132 (⟨17370111,26214400,by decide,by decide⟩ : ℚ) (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7707_0_0v (by simp) n7707_0_0t0
private theorem n7707_0_0j1 : SpanFeatureComponent (atomOwner ⟨7707,by decide⟩) 132 (⟨17370111,26214400,by decide,by decide⟩ : ℚ) (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7707_0_0v (by simp) n7707_0_0t1
private theorem n7707_0_0j2 : SpanFeatureComponent (atomOwner ⟨7707,by decide⟩) 132 (⟨17370111,26214400,by decide,by decide⟩ : ℚ) (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7707_0_0v (by simp) n7707_0_0t2
private theorem n7707_0_0j3 : SpanFeatureComponent (atomOwner ⟨7707,by decide⟩) 132 (⟨17370111,26214400,by decide,by decide⟩ : ℚ) (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7707_0_0v (by simp) n7707_0_0t3
private theorem n7707_0_0j5 : SpanFeatureComponent (atomOwner ⟨7707,by decide⟩) 132 (⟨17370111,26214400,by decide,by decide⟩ : ℚ) (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7707_0_0v (by simp) n7707_0_0t5
private theorem n7707_0_0j6 : SpanFeatureComponent (atomOwner ⟨7707,by decide⟩) 132 (⟨17370111,26214400,by decide,by decide⟩ : ℚ) (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7707_0_0v (fun _ => activeSpan132) n7707_0_0t6
private theorem n7707_0_0j7 : SpanFeatureComponent (atomOwner ⟨7707,by decide⟩) 132 (⟨17370111,26214400,by decide,by decide⟩ : ℚ) (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7707_0_0v (by simp) n7707_0_0t7
private theorem n7707_0_0j8 : SpanFeatureComponent (atomOwner ⟨7707,by decide⟩) 132 (⟨17370111,26214400,by decide,by decide⟩ : ℚ) (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7707_0_0v (by simp) n7707_0_0t8
private theorem n7707_0_0j9 : SpanFeatureComponent (atomOwner ⟨7707,by decide⟩) 132 (⟨17370111,26214400,by decide,by decide⟩ : ℚ) (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7707_0_0v (by simp) n7707_0_0t9
private theorem n7707_0_0j4 : SpanFeatureComponent (atomOwner ⟨7707,by decide⟩) 132 (⟨17370111,26214400,by decide,by decide⟩ : ℚ) (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7707_valid endpointValue7708_valid endpointPass7707_4
private theorem n7707_0_0j10 : SpanFeatureComponent (atomOwner ⟨7707,by decide⟩) 132 (⟨17370111,26214400,by decide,by decide⟩ : ℚ) (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7707_valid endpointValue7708_valid endpointPass7707_10
theorem atomReplay7707 : Numerics.SpanFeatureBounds (atomOwner ⟨7707,by decide⟩) (atomSpan ⟨7707,by decide⟩) (atomLeft ⟨7707,by decide⟩) (atomRight ⟨7707,by decide⟩) := by
  have hs : atomSpan ⟨7707,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7707,by decide⟩ = (⟨17370111,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7707,by decide⟩ = (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7707_0_0j0
  · exact n7707_0_0j1
  · exact n7707_0_0j2
  · exact n7707_0_0j3
  · exact n7707_0_0j4
  · exact n7707_0_0j5
  · exact n7707_0_0j6
  · exact n7707_0_0j7
  · exact n7707_0_0j8
  · exact n7707_0_0j9
  · exact n7707_0_0j10
private theorem n7708_0_0j0 : SpanFeatureComponent (atomOwner ⟨7708,by decide⟩) 132 (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7708_0_0v (by simp) n7708_0_0t0
private theorem n7708_0_0j1 : SpanFeatureComponent (atomOwner ⟨7708,by decide⟩) 132 (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7708_0_0v (by simp) n7708_0_0t1
private theorem n7708_0_0j2 : SpanFeatureComponent (atomOwner ⟨7708,by decide⟩) 132 (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7708_0_0v (by simp) n7708_0_0t2
private theorem n7708_0_0j3 : SpanFeatureComponent (atomOwner ⟨7708,by decide⟩) 132 (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7708_0_0v (by simp) n7708_0_0t3
private theorem n7708_0_0j5 : SpanFeatureComponent (atomOwner ⟨7708,by decide⟩) 132 (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7708_0_0v (by simp) n7708_0_0t5
private theorem n7708_0_0j6 : SpanFeatureComponent (atomOwner ⟨7708,by decide⟩) 132 (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7708_0_0v (fun _ => activeSpan132) n7708_0_0t6
private theorem n7708_0_0j7 : SpanFeatureComponent (atomOwner ⟨7708,by decide⟩) 132 (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7708_0_0v (by simp) n7708_0_0t7
private theorem n7708_0_0j8 : SpanFeatureComponent (atomOwner ⟨7708,by decide⟩) 132 (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7708_0_0v (by simp) n7708_0_0t8
private theorem n7708_0_0j9 : SpanFeatureComponent (atomOwner ⟨7708,by decide⟩) 132 (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7708_0_0v (by simp) n7708_0_0t9
private theorem n7708_0_0j4 : SpanFeatureComponent (atomOwner ⟨7708,by decide⟩) 132 (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7708_valid endpointValue7709_valid endpointPass7708_4
private theorem n7708_0_0j10 : SpanFeatureComponent (atomOwner ⟨7708,by decide⟩) 132 (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7708_valid endpointValue7709_valid endpointPass7708_10
theorem atomReplay7708 : Numerics.SpanFeatureBounds (atomOwner ⟨7708,by decide⟩) (atomSpan ⟨7708,by decide⟩) (atomLeft ⟨7708,by decide⟩) (atomRight ⟨7708,by decide⟩) := by
  have hs : atomSpan ⟨7708,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7708,by decide⟩ = (⟨30015993707,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7708,by decide⟩ = (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7708_0_0j0
  · exact n7708_0_0j1
  · exact n7708_0_0j2
  · exact n7708_0_0j3
  · exact n7708_0_0j4
  · exact n7708_0_0j5
  · exact n7708_0_0j6
  · exact n7708_0_0j7
  · exact n7708_0_0j8
  · exact n7708_0_0j9
  · exact n7708_0_0j10
private theorem n7709_0_0j0 : SpanFeatureComponent (atomOwner ⟨7709,by decide⟩) 132 (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) (⟨222347239,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7709_0_0v (by simp) n7709_0_0t0
private theorem n7709_0_0j1 : SpanFeatureComponent (atomOwner ⟨7709,by decide⟩) 132 (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) (⟨222347239,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7709_0_0v (by simp) n7709_0_0t1
private theorem n7709_0_0j2 : SpanFeatureComponent (atomOwner ⟨7709,by decide⟩) 132 (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) (⟨222347239,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7709_0_0v (by simp) n7709_0_0t2
private theorem n7709_0_0j3 : SpanFeatureComponent (atomOwner ⟨7709,by decide⟩) 132 (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) (⟨222347239,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7709_0_0v (by simp) n7709_0_0t3
private theorem n7709_0_0j5 : SpanFeatureComponent (atomOwner ⟨7709,by decide⟩) 132 (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) (⟨222347239,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7709_0_0v (by simp) n7709_0_0t5
private theorem n7709_0_0j6 : SpanFeatureComponent (atomOwner ⟨7709,by decide⟩) 132 (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) (⟨222347239,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7709_0_0v (fun _ => activeSpan132) n7709_0_0t6
private theorem n7709_0_0j7 : SpanFeatureComponent (atomOwner ⟨7709,by decide⟩) 132 (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) (⟨222347239,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7709_0_0v (by simp) n7709_0_0t7
private theorem n7709_0_0j8 : SpanFeatureComponent (atomOwner ⟨7709,by decide⟩) 132 (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) (⟨222347239,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7709_0_0v (by simp) n7709_0_0t8
private theorem n7709_0_0j9 : SpanFeatureComponent (atomOwner ⟨7709,by decide⟩) 132 (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) (⟨222347239,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7709_0_0v (by simp) n7709_0_0t9
private theorem n7709_0_0j4 : SpanFeatureComponent (atomOwner ⟨7709,by decide⟩) 132 (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) (⟨222347239,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7709_valid endpointValue7710_valid endpointPass7709_4
private theorem n7709_0_0j10 : SpanFeatureComponent (atomOwner ⟨7709,by decide⟩) 132 (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) (⟨222347239,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7709_valid endpointValue7710_valid endpointPass7709_10
theorem atomReplay7709 : Numerics.SpanFeatureBounds (atomOwner ⟨7709,by decide⟩) (atomSpan ⟨7709,by decide⟩) (atomLeft ⟨7709,by decide⟩) (atomRight ⟨7709,by decide⟩) := by
  have hs : atomSpan ⟨7709,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7709,by decide⟩ = (⟨3752054441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7709,by decide⟩ = (⟨222347239,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7709_0_0j0
  · exact n7709_0_0j1
  · exact n7709_0_0j2
  · exact n7709_0_0j3
  · exact n7709_0_0j4
  · exact n7709_0_0j5
  · exact n7709_0_0j6
  · exact n7709_0_0j7
  · exact n7709_0_0j8
  · exact n7709_0_0j9
  · exact n7709_0_0j10
private theorem n7710_0_0j0 : SpanFeatureComponent (atomOwner ⟨7710,by decide⟩) 132 (⟨222347239,335544320,by decide,by decide⟩ : ℚ) (⟨7328447,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7710_0_0v (by simp) n7710_0_0t0
private theorem n7710_0_0j1 : SpanFeatureComponent (atomOwner ⟨7710,by decide⟩) 132 (⟨222347239,335544320,by decide,by decide⟩ : ℚ) (⟨7328447,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7710_0_0v (by simp) n7710_0_0t1
private theorem n7710_0_0j2 : SpanFeatureComponent (atomOwner ⟨7710,by decide⟩) 132 (⟨222347239,335544320,by decide,by decide⟩ : ℚ) (⟨7328447,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7710_0_0v (by simp) n7710_0_0t2
private theorem n7710_0_0j3 : SpanFeatureComponent (atomOwner ⟨7710,by decide⟩) 132 (⟨222347239,335544320,by decide,by decide⟩ : ℚ) (⟨7328447,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7710_0_0v (by simp) n7710_0_0t3
private theorem n7710_0_0j5 : SpanFeatureComponent (atomOwner ⟨7710,by decide⟩) 132 (⟨222347239,335544320,by decide,by decide⟩ : ℚ) (⟨7328447,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7710_0_0v (by simp) n7710_0_0t5
private theorem n7710_0_0j6 : SpanFeatureComponent (atomOwner ⟨7710,by decide⟩) 132 (⟨222347239,335544320,by decide,by decide⟩ : ℚ) (⟨7328447,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7710_0_0v (fun _ => activeSpan132) n7710_0_0t6
private theorem n7710_0_0j7 : SpanFeatureComponent (atomOwner ⟨7710,by decide⟩) 132 (⟨222347239,335544320,by decide,by decide⟩ : ℚ) (⟨7328447,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7710_0_0v (by simp) n7710_0_0t7
private theorem n7710_0_0j8 : SpanFeatureComponent (atomOwner ⟨7710,by decide⟩) 132 (⟨222347239,335544320,by decide,by decide⟩ : ℚ) (⟨7328447,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7710_0_0v (by simp) n7710_0_0t8
private theorem n7710_0_0j9 : SpanFeatureComponent (atomOwner ⟨7710,by decide⟩) 132 (⟨222347239,335544320,by decide,by decide⟩ : ℚ) (⟨7328447,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7710_0_0v (by simp) n7710_0_0t9
private theorem n7710_0_0j4 : SpanFeatureComponent (atomOwner ⟨7710,by decide⟩) 132 (⟨222347239,335544320,by decide,by decide⟩ : ℚ) (⟨7328447,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7710_valid endpointValue7711_valid endpointPass7710_4
private theorem n7710_0_0j10 : SpanFeatureComponent (atomOwner ⟨7710,by decide⟩) 132 (⟨222347239,335544320,by decide,by decide⟩ : ℚ) (⟨7328447,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7710_valid endpointValue7711_valid endpointPass7710_10
theorem atomReplay7710 : Numerics.SpanFeatureBounds (atomOwner ⟨7710,by decide⟩) (atomSpan ⟨7710,by decide⟩) (atomLeft ⟨7710,by decide⟩) (atomRight ⟨7710,by decide⟩) := by
  have hs : atomSpan ⟨7710,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7710,by decide⟩ = (⟨222347239,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7710,by decide⟩ = (⟨7328447,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7710_0_0j0
  · exact n7710_0_0j1
  · exact n7710_0_0j2
  · exact n7710_0_0j3
  · exact n7710_0_0j4
  · exact n7710_0_0j5
  · exact n7710_0_0j6
  · exact n7710_0_0j7
  · exact n7710_0_0j8
  · exact n7710_0_0j9
  · exact n7710_0_0j10
private theorem n7711_0_0j0 : SpanFeatureComponent (atomOwner ⟨7711,by decide⟩) 132 (⟨7328447,11059200,by decide,by decide⟩ : ℚ) (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7711_0_0v (by simp) n7711_0_0t0
private theorem n7711_0_0j1 : SpanFeatureComponent (atomOwner ⟨7711,by decide⟩) 132 (⟨7328447,11059200,by decide,by decide⟩ : ℚ) (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7711_0_0v (by simp) n7711_0_0t1
private theorem n7711_0_0j2 : SpanFeatureComponent (atomOwner ⟨7711,by decide⟩) 132 (⟨7328447,11059200,by decide,by decide⟩ : ℚ) (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7711_0_0v (by simp) n7711_0_0t2
private theorem n7711_0_0j3 : SpanFeatureComponent (atomOwner ⟨7711,by decide⟩) 132 (⟨7328447,11059200,by decide,by decide⟩ : ℚ) (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7711_0_0v (by simp) n7711_0_0t3
private theorem n7711_0_0j5 : SpanFeatureComponent (atomOwner ⟨7711,by decide⟩) 132 (⟨7328447,11059200,by decide,by decide⟩ : ℚ) (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7711_0_0v (by simp) n7711_0_0t5
private theorem n7711_0_0j6 : SpanFeatureComponent (atomOwner ⟨7711,by decide⟩) 132 (⟨7328447,11059200,by decide,by decide⟩ : ℚ) (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7711_0_0v (fun _ => activeSpan132) n7711_0_0t6
private theorem n7711_0_0j7 : SpanFeatureComponent (atomOwner ⟨7711,by decide⟩) 132 (⟨7328447,11059200,by decide,by decide⟩ : ℚ) (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7711_0_0v (by simp) n7711_0_0t7
private theorem n7711_0_0j8 : SpanFeatureComponent (atomOwner ⟨7711,by decide⟩) 132 (⟨7328447,11059200,by decide,by decide⟩ : ℚ) (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7711_0_0v (by simp) n7711_0_0t8
private theorem n7711_0_0j9 : SpanFeatureComponent (atomOwner ⟨7711,by decide⟩) 132 (⟨7328447,11059200,by decide,by decide⟩ : ℚ) (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7711_0_0v (by simp) n7711_0_0t9
private theorem n7711_0_0j4 : SpanFeatureComponent (atomOwner ⟨7711,by decide⟩) 132 (⟨7328447,11059200,by decide,by decide⟩ : ℚ) (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7711_valid endpointValue7712_valid endpointPass7711_4
private theorem n7711_0_0j10 : SpanFeatureComponent (atomOwner ⟨7711,by decide⟩) 132 (⟨7328447,11059200,by decide,by decide⟩ : ℚ) (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7711_valid endpointValue7712_valid endpointPass7711_10
theorem atomReplay7711 : Numerics.SpanFeatureBounds (atomOwner ⟨7711,by decide⟩) (atomSpan ⟨7711,by decide⟩) (atomLeft ⟨7711,by decide⟩) (atomRight ⟨7711,by decide⟩) := by
  have hs : atomSpan ⟨7711,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7711,by decide⟩ = (⟨7328447,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7711,by decide⟩ = (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7711_0_0j0
  · exact n7711_0_0j1
  · exact n7711_0_0j2
  · exact n7711_0_0j3
  · exact n7711_0_0j4
  · exact n7711_0_0j5
  · exact n7711_0_0j6
  · exact n7711_0_0j7
  · exact n7711_0_0j8
  · exact n7711_0_0j9
  · exact n7711_0_0j10

theorem replayPart240 : CoversIndices AtomReplayed 7680 7712 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7680 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7680
  · intro h
    exact atomReplay7681
  · intro h
    exact atomReplay7682
  · intro h
    exact atomReplay7683
  · intro h
    exact atomReplay7684
  · intro h
    exact atomReplay7685
  · intro h
    exact atomReplay7686
  · intro h
    exact atomReplay7687
  · intro h
    exact atomReplay7688
  · intro h
    exact atomReplay7689
  · intro h
    exact atomReplay7690
  · intro h
    exact atomReplay7691
  · intro h
    exact atomReplay7692
  · intro h
    exact atomReplay7693
  · intro h
    exact atomReplay7694
  · intro h
    exact atomReplay7695
  · intro h
    exact atomReplay7696
  · intro h
    exact atomReplay7697
  · intro h
    exact atomReplay7698
  · intro h
    exact atomReplay7699
  · intro h
    exact atomReplay7700
  · intro h
    exact atomReplay7701
  · intro h
    exact atomReplay7702
  · intro h
    exact atomReplay7703
  · intro h
    exact atomReplay7704
  · intro h
    exact atomReplay7705
  · intro h
    exact atomReplay7706
  · intro h
    exact atomReplay7707
  · intro h
    exact atomReplay7708
  · intro h
    exact atomReplay7709
  · intro h
    exact atomReplay7710
  · intro h
    exact atomReplay7711
end Frankl.CertificateFeature
