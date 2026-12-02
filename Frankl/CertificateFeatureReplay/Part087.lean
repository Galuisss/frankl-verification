import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part087
import Frankl.CertificateFeatureReplay.Part085
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2784_0_0j0 : SpanFeatureComponent (atomOwner ⟨2784,by decide⟩) 124 (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2784_0_0v (by simp) n2784_0_0t0
private theorem n2784_0_0j1 : SpanFeatureComponent (atomOwner ⟨2784,by decide⟩) 124 (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2784_0_0v (by simp) n2784_0_0t1
private theorem n2784_0_0j2 : SpanFeatureComponent (atomOwner ⟨2784,by decide⟩) 124 (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2784_0_0v (by simp) n2784_0_0t2
private theorem n2784_0_0j3 : SpanFeatureComponent (atomOwner ⟨2784,by decide⟩) 124 (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2784_0_0v (by simp) n2784_0_0t3
private theorem n2784_0_0j5 : SpanFeatureComponent (atomOwner ⟨2784,by decide⟩) 124 (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2784_0_0v (by simp) n2784_0_0t5
private theorem n2784_0_0j6 : SpanFeatureComponent (atomOwner ⟨2784,by decide⟩) 124 (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2784_0_0v (fun _ => activeSpan124) n2784_0_0t6
private theorem n2784_0_0j7 : SpanFeatureComponent (atomOwner ⟨2784,by decide⟩) 124 (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2784_0_0v (by simp) n2784_0_0t7
private theorem n2784_0_0j8 : SpanFeatureComponent (atomOwner ⟨2784,by decide⟩) 124 (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2784_0_0v (by simp) n2784_0_0t8
private theorem n2784_0_0j9 : SpanFeatureComponent (atomOwner ⟨2784,by decide⟩) 124 (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2784_0_0v (by simp) n2784_0_0t9
private theorem n2784_0_0j4 : SpanFeatureComponent (atomOwner ⟨2784,by decide⟩) 124 (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2784_valid endpointValue2785_valid endpointPass2784_4
private theorem n2784_0_0j10 : SpanFeatureComponent (atomOwner ⟨2784,by decide⟩) 124 (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2784_valid endpointValue2785_valid endpointPass2784_10
theorem atomReplay2784 : Numerics.SpanFeatureBounds (atomOwner ⟨2784,by decide⟩) (atomSpan ⟨2784,by decide⟩) (atomLeft ⟨2784,by decide⟩) (atomRight ⟨2784,by decide⟩) := by
  have hs : atomSpan ⟨2784,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2784,by decide⟩ = (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2784,by decide⟩ = (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2784_0_0j0
  · exact n2784_0_0j1
  · exact n2784_0_0j2
  · exact n2784_0_0j3
  · exact n2784_0_0j4
  · exact n2784_0_0j5
  · exact n2784_0_0j6
  · exact n2784_0_0j7
  · exact n2784_0_0j8
  · exact n2784_0_0j9
  · exact n2784_0_0j10
private theorem n2785_0_0j0 : SpanFeatureComponent (atomOwner ⟨2785,by decide⟩) 124 (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) (⟨2043523,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2785_0_0v (by simp) n2785_0_0t0
private theorem n2785_0_0j1 : SpanFeatureComponent (atomOwner ⟨2785,by decide⟩) 124 (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) (⟨2043523,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2785_0_0v (by simp) n2785_0_0t1
private theorem n2785_0_0j2 : SpanFeatureComponent (atomOwner ⟨2785,by decide⟩) 124 (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) (⟨2043523,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2785_0_0v (by simp) n2785_0_0t2
private theorem n2785_0_0j3 : SpanFeatureComponent (atomOwner ⟨2785,by decide⟩) 124 (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) (⟨2043523,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2785_0_0v (by simp) n2785_0_0t3
private theorem n2785_0_0j5 : SpanFeatureComponent (atomOwner ⟨2785,by decide⟩) 124 (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) (⟨2043523,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2785_0_0v (by simp) n2785_0_0t5
private theorem n2785_0_0j6 : SpanFeatureComponent (atomOwner ⟨2785,by decide⟩) 124 (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) (⟨2043523,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2785_0_0v (fun _ => activeSpan124) n2785_0_0t6
private theorem n2785_0_0j7 : SpanFeatureComponent (atomOwner ⟨2785,by decide⟩) 124 (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) (⟨2043523,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2785_0_0v (by simp) n2785_0_0t7
private theorem n2785_0_0j8 : SpanFeatureComponent (atomOwner ⟨2785,by decide⟩) 124 (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) (⟨2043523,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2785_0_0v (by simp) n2785_0_0t8
private theorem n2785_0_0j9 : SpanFeatureComponent (atomOwner ⟨2785,by decide⟩) 124 (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) (⟨2043523,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2785_0_0v (by simp) n2785_0_0t9
private theorem n2785_0_0j4 : SpanFeatureComponent (atomOwner ⟨2785,by decide⟩) 124 (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) (⟨2043523,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2785_valid endpointValue2786_valid endpointPass2785_4
private theorem n2785_0_0j10 : SpanFeatureComponent (atomOwner ⟨2785,by decide⟩) 124 (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) (⟨2043523,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2785_valid endpointValue2786_valid endpointPass2785_10
theorem atomReplay2785 : Numerics.SpanFeatureBounds (atomOwner ⟨2785,by decide⟩) (atomSpan ⟨2785,by decide⟩) (atomLeft ⟨2785,by decide⟩) (atomRight ⟨2785,by decide⟩) := by
  have hs : atomSpan ⟨2785,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2785,by decide⟩ = (⟨1129970497,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2785,by decide⟩ = (⟨2043523,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2785_0_0j0
  · exact n2785_0_0j1
  · exact n2785_0_0j2
  · exact n2785_0_0j3
  · exact n2785_0_0j4
  · exact n2785_0_0j5
  · exact n2785_0_0j6
  · exact n2785_0_0j7
  · exact n2785_0_0j8
  · exact n2785_0_0j9
  · exact n2785_0_0j10
private theorem n2786_0_0j0 : SpanFeatureComponent (atomOwner ⟨2786,by decide⟩) 124 (⟨2043523,3276800,by decide,by decide⟩ : ℚ) (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2786_0_0v (by simp) n2786_0_0t0
private theorem n2786_0_0j1 : SpanFeatureComponent (atomOwner ⟨2786,by decide⟩) 124 (⟨2043523,3276800,by decide,by decide⟩ : ℚ) (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2786_0_0v (by simp) n2786_0_0t1
private theorem n2786_0_0j2 : SpanFeatureComponent (atomOwner ⟨2786,by decide⟩) 124 (⟨2043523,3276800,by decide,by decide⟩ : ℚ) (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2786_0_0v (by simp) n2786_0_0t2
private theorem n2786_0_0j3 : SpanFeatureComponent (atomOwner ⟨2786,by decide⟩) 124 (⟨2043523,3276800,by decide,by decide⟩ : ℚ) (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2786_0_0v (by simp) n2786_0_0t3
private theorem n2786_0_0j5 : SpanFeatureComponent (atomOwner ⟨2786,by decide⟩) 124 (⟨2043523,3276800,by decide,by decide⟩ : ℚ) (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2786_0_0v (by simp) n2786_0_0t5
private theorem n2786_0_0j6 : SpanFeatureComponent (atomOwner ⟨2786,by decide⟩) 124 (⟨2043523,3276800,by decide,by decide⟩ : ℚ) (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2786_0_0v (fun _ => activeSpan124) n2786_0_0t6
private theorem n2786_0_0j7 : SpanFeatureComponent (atomOwner ⟨2786,by decide⟩) 124 (⟨2043523,3276800,by decide,by decide⟩ : ℚ) (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2786_0_0v (by simp) n2786_0_0t7
private theorem n2786_0_0j8 : SpanFeatureComponent (atomOwner ⟨2786,by decide⟩) 124 (⟨2043523,3276800,by decide,by decide⟩ : ℚ) (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2786_0_0v (by simp) n2786_0_0t8
private theorem n2786_0_0j9 : SpanFeatureComponent (atomOwner ⟨2786,by decide⟩) 124 (⟨2043523,3276800,by decide,by decide⟩ : ℚ) (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2786_0_0v (by simp) n2786_0_0t9
private theorem n2786_0_0j4 : SpanFeatureComponent (atomOwner ⟨2786,by decide⟩) 124 (⟨2043523,3276800,by decide,by decide⟩ : ℚ) (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2786_valid endpointValue2787_valid endpointPass2786_4
private theorem n2786_0_0j10 : SpanFeatureComponent (atomOwner ⟨2786,by decide⟩) 124 (⟨2043523,3276800,by decide,by decide⟩ : ℚ) (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2786_valid endpointValue2787_valid endpointPass2786_10
theorem atomReplay2786 : Numerics.SpanFeatureBounds (atomOwner ⟨2786,by decide⟩) (atomSpan ⟨2786,by decide⟩) (atomLeft ⟨2786,by decide⟩) (atomRight ⟨2786,by decide⟩) := by
  have hs : atomSpan ⟨2786,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2786,by decide⟩ = (⟨2043523,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2786,by decide⟩ = (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2786_0_0j0
  · exact n2786_0_0j1
  · exact n2786_0_0j2
  · exact n2786_0_0j3
  · exact n2786_0_0j4
  · exact n2786_0_0j5
  · exact n2786_0_0j6
  · exact n2786_0_0j7
  · exact n2786_0_0j8
  · exact n2786_0_0j9
  · exact n2786_0_0j10
private theorem n2787_0_0j0 : SpanFeatureComponent (atomOwner ⟨2787,by decide⟩) 124 (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2787_0_0v (by simp) n2787_0_0t0
private theorem n2787_0_0j1 : SpanFeatureComponent (atomOwner ⟨2787,by decide⟩) 124 (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2787_0_0v (by simp) n2787_0_0t1
private theorem n2787_0_0j2 : SpanFeatureComponent (atomOwner ⟨2787,by decide⟩) 124 (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2787_0_0v (by simp) n2787_0_0t2
private theorem n2787_0_0j3 : SpanFeatureComponent (atomOwner ⟨2787,by decide⟩) 124 (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2787_0_0v (by simp) n2787_0_0t3
private theorem n2787_0_0j5 : SpanFeatureComponent (atomOwner ⟨2787,by decide⟩) 124 (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2787_0_0v (by simp) n2787_0_0t5
private theorem n2787_0_0j6 : SpanFeatureComponent (atomOwner ⟨2787,by decide⟩) 124 (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2787_0_0v (fun _ => activeSpan124) n2787_0_0t6
private theorem n2787_0_0j7 : SpanFeatureComponent (atomOwner ⟨2787,by decide⟩) 124 (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2787_0_0v (by simp) n2787_0_0t7
private theorem n2787_0_0j8 : SpanFeatureComponent (atomOwner ⟨2787,by decide⟩) 124 (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2787_0_0v (by simp) n2787_0_0t8
private theorem n2787_0_0j9 : SpanFeatureComponent (atomOwner ⟨2787,by decide⟩) 124 (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2787_0_0v (by simp) n2787_0_0t9
private theorem n2787_0_0j4 : SpanFeatureComponent (atomOwner ⟨2787,by decide⟩) 124 (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2787_valid endpointValue2788_valid endpointPass2787_4
private theorem n2787_0_0j10 : SpanFeatureComponent (atomOwner ⟨2787,by decide⟩) 124 (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2787_valid endpointValue2788_valid endpointPass2787_10
theorem atomReplay2787 : Numerics.SpanFeatureBounds (atomOwner ⟨2787,by decide⟩) (atomSpan ⟨2787,by decide⟩) (atomLeft ⟨2787,by decide⟩) (atomRight ⟨2787,by decide⟩) := by
  have hs : atomSpan ⟨2787,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2787,by decide⟩ = (⟨28250060759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2787,by decide⟩ = (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2787_0_0j0
  · exact n2787_0_0j1
  · exact n2787_0_0j2
  · exact n2787_0_0j3
  · exact n2787_0_0j4
  · exact n2787_0_0j5
  · exact n2787_0_0j6
  · exact n2787_0_0j7
  · exact n2787_0_0j8
  · exact n2787_0_0j9
  · exact n2787_0_0j10
private theorem n2788_0_0j0 : SpanFeatureComponent (atomOwner ⟨2788,by decide⟩) 124 (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2788_0_0v (by simp) n2788_0_0t0
private theorem n2788_0_0j1 : SpanFeatureComponent (atomOwner ⟨2788,by decide⟩) 124 (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2788_0_0v (by simp) n2788_0_0t1
private theorem n2788_0_0j2 : SpanFeatureComponent (atomOwner ⟨2788,by decide⟩) 124 (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2788_0_0v (by simp) n2788_0_0t2
private theorem n2788_0_0j3 : SpanFeatureComponent (atomOwner ⟨2788,by decide⟩) 124 (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2788_0_0v (by simp) n2788_0_0t3
private theorem n2788_0_0j5 : SpanFeatureComponent (atomOwner ⟨2788,by decide⟩) 124 (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2788_0_0v (by simp) n2788_0_0t5
private theorem n2788_0_0j6 : SpanFeatureComponent (atomOwner ⟨2788,by decide⟩) 124 (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2788_0_0v (fun _ => activeSpan124) n2788_0_0t6
private theorem n2788_0_0j7 : SpanFeatureComponent (atomOwner ⟨2788,by decide⟩) 124 (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2788_0_0v (by simp) n2788_0_0t7
private theorem n2788_0_0j8 : SpanFeatureComponent (atomOwner ⟨2788,by decide⟩) 124 (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2788_0_0v (by simp) n2788_0_0t8
private theorem n2788_0_0j9 : SpanFeatureComponent (atomOwner ⟨2788,by decide⟩) 124 (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2788_0_0v (by simp) n2788_0_0t9
private theorem n2788_0_0j4 : SpanFeatureComponent (atomOwner ⟨2788,by decide⟩) 124 (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2788_valid endpointValue2789_valid endpointPass2788_4
private theorem n2788_0_0j10 : SpanFeatureComponent (atomOwner ⟨2788,by decide⟩) 124 (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2788_valid endpointValue2789_valid endpointPass2788_10
theorem atomReplay2788 : Numerics.SpanFeatureBounds (atomOwner ⟨2788,by decide⟩) (atomSpan ⟨2788,by decide⟩) (atomLeft ⟨2788,by decide⟩) (atomRight ⟨2788,by decide⟩) := by
  have hs : atomSpan ⟨2788,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2788,by decide⟩ = (⟨706261471,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2788,by decide⟩ = (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2788_0_0j0
  · exact n2788_0_0j1
  · exact n2788_0_0j2
  · exact n2788_0_0j3
  · exact n2788_0_0j4
  · exact n2788_0_0j5
  · exact n2788_0_0j6
  · exact n2788_0_0j7
  · exact n2788_0_0j8
  · exact n2788_0_0j9
  · exact n2788_0_0j10
private theorem n2789_0_0j0 : SpanFeatureComponent (atomOwner ⟨2789,by decide⟩) 124 (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) (⟨17657033,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2789_0_0v (by simp) n2789_0_0t0
private theorem n2789_0_0j1 : SpanFeatureComponent (atomOwner ⟨2789,by decide⟩) 124 (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) (⟨17657033,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2789_0_0v (by simp) n2789_0_0t1
private theorem n2789_0_0j2 : SpanFeatureComponent (atomOwner ⟨2789,by decide⟩) 124 (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) (⟨17657033,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2789_0_0v (by simp) n2789_0_0t2
private theorem n2789_0_0j3 : SpanFeatureComponent (atomOwner ⟨2789,by decide⟩) 124 (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) (⟨17657033,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2789_0_0v (by simp) n2789_0_0t3
private theorem n2789_0_0j5 : SpanFeatureComponent (atomOwner ⟨2789,by decide⟩) 124 (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) (⟨17657033,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2789_0_0v (by simp) n2789_0_0t5
private theorem n2789_0_0j6 : SpanFeatureComponent (atomOwner ⟨2789,by decide⟩) 124 (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) (⟨17657033,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2789_0_0v (fun _ => activeSpan124) n2789_0_0t6
private theorem n2789_0_0j7 : SpanFeatureComponent (atomOwner ⟨2789,by decide⟩) 124 (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) (⟨17657033,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2789_0_0v (by simp) n2789_0_0t7
private theorem n2789_0_0j8 : SpanFeatureComponent (atomOwner ⟨2789,by decide⟩) 124 (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) (⟨17657033,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2789_0_0v (by simp) n2789_0_0t8
private theorem n2789_0_0j9 : SpanFeatureComponent (atomOwner ⟨2789,by decide⟩) 124 (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) (⟨17657033,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2789_0_0v (by simp) n2789_0_0t9
private theorem n2789_0_0j4 : SpanFeatureComponent (atomOwner ⟨2789,by decide⟩) 124 (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) (⟨17657033,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2789_valid endpointValue2790_valid endpointPass2789_4
private theorem n2789_0_0j10 : SpanFeatureComponent (atomOwner ⟨2789,by decide⟩) 124 (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) (⟨17657033,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2789_valid endpointValue2790_valid endpointPass2789_10
theorem atomReplay2789 : Numerics.SpanFeatureBounds (atomOwner ⟨2789,by decide⟩) (atomSpan ⟨2789,by decide⟩) (atomLeft ⟨2789,by decide⟩) (atomRight ⟨2789,by decide⟩) := by
  have hs : atomSpan ⟨2789,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2789,by decide⟩ = (⟨1046328007,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2789,by decide⟩ = (⟨17657033,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2789_0_0j0
  · exact n2789_0_0j1
  · exact n2789_0_0j2
  · exact n2789_0_0j3
  · exact n2789_0_0j4
  · exact n2789_0_0j5
  · exact n2789_0_0j6
  · exact n2789_0_0j7
  · exact n2789_0_0j8
  · exact n2789_0_0j9
  · exact n2789_0_0j10
private theorem n2790_0_0j0 : SpanFeatureComponent (atomOwner ⟨2790,by decide⟩) 124 (⟨17657033,28311552,by decide,by decide⟩ : ℚ) (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2790_0_0v (by simp) n2790_0_0t0
private theorem n2790_0_0j1 : SpanFeatureComponent (atomOwner ⟨2790,by decide⟩) 124 (⟨17657033,28311552,by decide,by decide⟩ : ℚ) (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2790_0_0v (by simp) n2790_0_0t1
private theorem n2790_0_0j2 : SpanFeatureComponent (atomOwner ⟨2790,by decide⟩) 124 (⟨17657033,28311552,by decide,by decide⟩ : ℚ) (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2790_0_0v (by simp) n2790_0_0t2
private theorem n2790_0_0j3 : SpanFeatureComponent (atomOwner ⟨2790,by decide⟩) 124 (⟨17657033,28311552,by decide,by decide⟩ : ℚ) (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2790_0_0v (by simp) n2790_0_0t3
private theorem n2790_0_0j5 : SpanFeatureComponent (atomOwner ⟨2790,by decide⟩) 124 (⟨17657033,28311552,by decide,by decide⟩ : ℚ) (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2790_0_0v (by simp) n2790_0_0t5
private theorem n2790_0_0j6 : SpanFeatureComponent (atomOwner ⟨2790,by decide⟩) 124 (⟨17657033,28311552,by decide,by decide⟩ : ℚ) (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2790_0_0v (fun _ => activeSpan124) n2790_0_0t6
private theorem n2790_0_0j7 : SpanFeatureComponent (atomOwner ⟨2790,by decide⟩) 124 (⟨17657033,28311552,by decide,by decide⟩ : ℚ) (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2790_0_0v (by simp) n2790_0_0t7
private theorem n2790_0_0j8 : SpanFeatureComponent (atomOwner ⟨2790,by decide⟩) 124 (⟨17657033,28311552,by decide,by decide⟩ : ℚ) (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2790_0_0v (by simp) n2790_0_0t8
private theorem n2790_0_0j9 : SpanFeatureComponent (atomOwner ⟨2790,by decide⟩) 124 (⟨17657033,28311552,by decide,by decide⟩ : ℚ) (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2790_0_0v (by simp) n2790_0_0t9
private theorem n2790_0_0j4 : SpanFeatureComponent (atomOwner ⟨2790,by decide⟩) 124 (⟨17657033,28311552,by decide,by decide⟩ : ℚ) (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2790_valid endpointValue2791_valid endpointPass2790_4
private theorem n2790_0_0j10 : SpanFeatureComponent (atomOwner ⟨2790,by decide⟩) 124 (⟨17657033,28311552,by decide,by decide⟩ : ℚ) (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2790_valid endpointValue2791_valid endpointPass2790_10
theorem atomReplay2790 : Numerics.SpanFeatureBounds (atomOwner ⟨2790,by decide⟩) (atomSpan ⟨2790,by decide⟩) (atomLeft ⟨2790,by decide⟩) (atomRight ⟨2790,by decide⟩) := by
  have hs : atomSpan ⟨2790,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2790,by decide⟩ = (⟨17657033,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2790,by decide⟩ = (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2790_0_0j0
  · exact n2790_0_0j1
  · exact n2790_0_0j2
  · exact n2790_0_0j3
  · exact n2790_0_0j4
  · exact n2790_0_0j5
  · exact n2790_0_0j6
  · exact n2790_0_0j7
  · exact n2790_0_0j8
  · exact n2790_0_0j9
  · exact n2790_0_0j10
private theorem n2791_0_0j0 : SpanFeatureComponent (atomOwner ⟨2791,by decide⟩) 124 (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) (⟨130796499,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2791_0_0v (by simp) n2791_0_0t0
private theorem n2791_0_0j1 : SpanFeatureComponent (atomOwner ⟨2791,by decide⟩) 124 (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) (⟨130796499,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2791_0_0v (by simp) n2791_0_0t1
private theorem n2791_0_0j2 : SpanFeatureComponent (atomOwner ⟨2791,by decide⟩) 124 (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) (⟨130796499,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2791_0_0v (by simp) n2791_0_0t2
private theorem n2791_0_0j3 : SpanFeatureComponent (atomOwner ⟨2791,by decide⟩) 124 (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) (⟨130796499,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2791_0_0v (by simp) n2791_0_0t3
private theorem n2791_0_0j5 : SpanFeatureComponent (atomOwner ⟨2791,by decide⟩) 124 (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) (⟨130796499,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2791_0_0v (by simp) n2791_0_0t5
private theorem n2791_0_0j6 : SpanFeatureComponent (atomOwner ⟨2791,by decide⟩) 124 (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) (⟨130796499,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2791_0_0v (fun _ => activeSpan124) n2791_0_0t6
private theorem n2791_0_0j7 : SpanFeatureComponent (atomOwner ⟨2791,by decide⟩) 124 (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) (⟨130796499,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2791_0_0v (by simp) n2791_0_0t7
private theorem n2791_0_0j8 : SpanFeatureComponent (atomOwner ⟨2791,by decide⟩) 124 (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) (⟨130796499,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2791_0_0v (by simp) n2791_0_0t8
private theorem n2791_0_0j9 : SpanFeatureComponent (atomOwner ⟨2791,by decide⟩) 124 (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) (⟨130796499,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2791_0_0v (by simp) n2791_0_0t9
private theorem n2791_0_0j4 : SpanFeatureComponent (atomOwner ⟨2791,by decide⟩) 124 (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) (⟨130796499,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2791_valid endpointValue2792_valid endpointPass2791_4
private theorem n2791_0_0j10 : SpanFeatureComponent (atomOwner ⟨2791,by decide⟩) 124 (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) (⟨130796499,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2791_valid endpointValue2792_valid endpointPass2791_10
theorem atomReplay2791 : Numerics.SpanFeatureBounds (atomOwner ⟨2791,by decide⟩) (atomSpan ⟨2791,by decide⟩) (atomLeft ⟨2791,by decide⟩) (atomRight ⟨2791,by decide⟩) := by
  have hs : atomSpan ⟨2791,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2791,by decide⟩ = (⟨28251648667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2791,by decide⟩ = (⟨130796499,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2791_0_0j0
  · exact n2791_0_0j1
  · exact n2791_0_0j2
  · exact n2791_0_0j3
  · exact n2791_0_0j4
  · exact n2791_0_0j5
  · exact n2791_0_0j6
  · exact n2791_0_0j7
  · exact n2791_0_0j8
  · exact n2791_0_0j9
  · exact n2791_0_0j10
private theorem n2792_0_0j0 : SpanFeatureComponent (atomOwner ⟨2792,by decide⟩) 124 (⟨130796499,209715200,by decide,by decide⟩ : ℚ) (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2792_0_0v (by simp) n2792_0_0t0
private theorem n2792_0_0j1 : SpanFeatureComponent (atomOwner ⟨2792,by decide⟩) 124 (⟨130796499,209715200,by decide,by decide⟩ : ℚ) (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2792_0_0v (by simp) n2792_0_0t1
private theorem n2792_0_0j2 : SpanFeatureComponent (atomOwner ⟨2792,by decide⟩) 124 (⟨130796499,209715200,by decide,by decide⟩ : ℚ) (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2792_0_0v (by simp) n2792_0_0t2
private theorem n2792_0_0j3 : SpanFeatureComponent (atomOwner ⟨2792,by decide⟩) 124 (⟨130796499,209715200,by decide,by decide⟩ : ℚ) (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2792_0_0v (by simp) n2792_0_0t3
private theorem n2792_0_0j5 : SpanFeatureComponent (atomOwner ⟨2792,by decide⟩) 124 (⟨130796499,209715200,by decide,by decide⟩ : ℚ) (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2792_0_0v (by simp) n2792_0_0t5
private theorem n2792_0_0j6 : SpanFeatureComponent (atomOwner ⟨2792,by decide⟩) 124 (⟨130796499,209715200,by decide,by decide⟩ : ℚ) (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2792_0_0v (fun _ => activeSpan124) n2792_0_0t6
private theorem n2792_0_0j7 : SpanFeatureComponent (atomOwner ⟨2792,by decide⟩) 124 (⟨130796499,209715200,by decide,by decide⟩ : ℚ) (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2792_0_0v (by simp) n2792_0_0t7
private theorem n2792_0_0j8 : SpanFeatureComponent (atomOwner ⟨2792,by decide⟩) 124 (⟨130796499,209715200,by decide,by decide⟩ : ℚ) (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2792_0_0v (by simp) n2792_0_0t8
private theorem n2792_0_0j9 : SpanFeatureComponent (atomOwner ⟨2792,by decide⟩) 124 (⟨130796499,209715200,by decide,by decide⟩ : ℚ) (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2792_0_0v (by simp) n2792_0_0t9
private theorem n2792_0_0j4 : SpanFeatureComponent (atomOwner ⟨2792,by decide⟩) 124 (⟨130796499,209715200,by decide,by decide⟩ : ℚ) (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2792_valid endpointValue2793_valid endpointPass2792_4
private theorem n2792_0_0j10 : SpanFeatureComponent (atomOwner ⟨2792,by decide⟩) 124 (⟨130796499,209715200,by decide,by decide⟩ : ℚ) (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2792_valid endpointValue2793_valid endpointPass2792_10
theorem atomReplay2792 : Numerics.SpanFeatureBounds (atomOwner ⟨2792,by decide⟩) (atomSpan ⟨2792,by decide⟩) (atomLeft ⟨2792,by decide⟩) (atomRight ⟨2792,by decide⟩) := by
  have hs : atomSpan ⟨2792,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2792,by decide⟩ = (⟨130796499,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2792,by decide⟩ = (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2792_0_0j0
  · exact n2792_0_0j1
  · exact n2792_0_0j2
  · exact n2792_0_0j3
  · exact n2792_0_0j4
  · exact n2792_0_0j5
  · exact n2792_0_0j6
  · exact n2792_0_0j7
  · exact n2792_0_0j8
  · exact n2792_0_0j9
  · exact n2792_0_0j10
private theorem n2793_0_0j0 : SpanFeatureComponent (atomOwner ⟨2793,by decide⟩) 124 (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) (⟨421,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2793_0_0v (by simp) n2793_0_0t0
private theorem n2793_0_0j1 : SpanFeatureComponent (atomOwner ⟨2793,by decide⟩) 124 (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) (⟨421,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2793_0_0v (by simp) n2793_0_0t1
private theorem n2793_0_0j2 : SpanFeatureComponent (atomOwner ⟨2793,by decide⟩) 124 (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) (⟨421,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2793_0_0v (by simp) n2793_0_0t2
private theorem n2793_0_0j3 : SpanFeatureComponent (atomOwner ⟨2793,by decide⟩) 124 (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) (⟨421,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2793_0_0v (by simp) n2793_0_0t3
private theorem n2793_0_0j5 : SpanFeatureComponent (atomOwner ⟨2793,by decide⟩) 124 (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) (⟨421,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2793_0_0v (by simp) n2793_0_0t5
private theorem n2793_0_0j6 : SpanFeatureComponent (atomOwner ⟨2793,by decide⟩) 124 (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) (⟨421,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2793_0_0v (fun _ => activeSpan124) n2793_0_0t6
private theorem n2793_0_0j7 : SpanFeatureComponent (atomOwner ⟨2793,by decide⟩) 124 (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) (⟨421,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2793_0_0v (by simp) n2793_0_0t7
private theorem n2793_0_0j8 : SpanFeatureComponent (atomOwner ⟨2793,by decide⟩) 124 (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) (⟨421,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2793_0_0v (by simp) n2793_0_0t8
private theorem n2793_0_0j9 : SpanFeatureComponent (atomOwner ⟨2793,by decide⟩) 124 (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) (⟨421,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2793_0_0v (by simp) n2793_0_0t9
private theorem n2793_0_0j4 : SpanFeatureComponent (atomOwner ⟨2793,by decide⟩) 124 (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) (⟨421,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2793_valid endpointValue2794_valid endpointPass2793_4
private theorem n2793_0_0j10 : SpanFeatureComponent (atomOwner ⟨2793,by decide⟩) 124 (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) (⟨421,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2793_valid endpointValue2794_valid endpointPass2793_10
theorem atomReplay2793 : Numerics.SpanFeatureBounds (atomOwner ⟨2793,by decide⟩) (atomSpan ⟨2793,by decide⟩) (atomLeft ⟨2793,by decide⟩) (atomRight ⟨2793,by decide⟩) := by
  have hs : atomSpan ⟨2793,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2793,by decide⟩ = (⟨5650487629,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2793,by decide⟩ = (⟨421,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2793_0_0j0
  · exact n2793_0_0j1
  · exact n2793_0_0j2
  · exact n2793_0_0j3
  · exact n2793_0_0j4
  · exact n2793_0_0j5
  · exact n2793_0_0j6
  · exact n2793_0_0j7
  · exact n2793_0_0j8
  · exact n2793_0_0j9
  · exact n2793_0_0j10
private theorem n2794_0_0j0 : SpanFeatureComponent (atomOwner ⟨2794,by decide⟩) 124 (⟨421,675,by decide,by decide⟩ : ℚ) (⟨41856629,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2794_0_0v (by simp) n2794_0_0t0
private theorem n2794_0_0j1 : SpanFeatureComponent (atomOwner ⟨2794,by decide⟩) 124 (⟨421,675,by decide,by decide⟩ : ℚ) (⟨41856629,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2794_0_0v (by simp) n2794_0_0t1
private theorem n2794_0_0j2 : SpanFeatureComponent (atomOwner ⟨2794,by decide⟩) 124 (⟨421,675,by decide,by decide⟩ : ℚ) (⟨41856629,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2794_0_0v (by simp) n2794_0_0t2
private theorem n2794_0_0j3 : SpanFeatureComponent (atomOwner ⟨2794,by decide⟩) 124 (⟨421,675,by decide,by decide⟩ : ℚ) (⟨41856629,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2794_0_0v (by simp) n2794_0_0t3
private theorem n2794_0_0j5 : SpanFeatureComponent (atomOwner ⟨2794,by decide⟩) 124 (⟨421,675,by decide,by decide⟩ : ℚ) (⟨41856629,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2794_0_0v (by simp) n2794_0_0t5
private theorem n2794_0_0j6 : SpanFeatureComponent (atomOwner ⟨2794,by decide⟩) 124 (⟨421,675,by decide,by decide⟩ : ℚ) (⟨41856629,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2794_0_0v (fun _ => activeSpan124) n2794_0_0t6
private theorem n2794_0_0j7 : SpanFeatureComponent (atomOwner ⟨2794,by decide⟩) 124 (⟨421,675,by decide,by decide⟩ : ℚ) (⟨41856629,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2794_0_0v (by simp) n2794_0_0t7
private theorem n2794_0_0j8 : SpanFeatureComponent (atomOwner ⟨2794,by decide⟩) 124 (⟨421,675,by decide,by decide⟩ : ℚ) (⟨41856629,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2794_0_0v (by simp) n2794_0_0t8
private theorem n2794_0_0j9 : SpanFeatureComponent (atomOwner ⟨2794,by decide⟩) 124 (⟨421,675,by decide,by decide⟩ : ℚ) (⟨41856629,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2794_0_0v (by simp) n2794_0_0t9
private theorem n2794_0_0j4 : SpanFeatureComponent (atomOwner ⟨2794,by decide⟩) 124 (⟨421,675,by decide,by decide⟩ : ℚ) (⟨41856629,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2794_valid endpointValue2795_valid endpointPass2794_4
private theorem n2794_0_0j10 : SpanFeatureComponent (atomOwner ⟨2794,by decide⟩) 124 (⟨421,675,by decide,by decide⟩ : ℚ) (⟨41856629,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2794_valid endpointValue2795_valid endpointPass2794_10
theorem atomReplay2794 : Numerics.SpanFeatureBounds (atomOwner ⟨2794,by decide⟩) (atomSpan ⟨2794,by decide⟩) (atomLeft ⟨2794,by decide⟩) (atomRight ⟨2794,by decide⟩) := by
  have hs : atomSpan ⟨2794,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2794,by decide⟩ = (⟨421,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2794,by decide⟩ = (⟨41856629,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2794_0_0j0
  · exact n2794_0_0j1
  · exact n2794_0_0j2
  · exact n2794_0_0j3
  · exact n2794_0_0j4
  · exact n2794_0_0j5
  · exact n2794_0_0j6
  · exact n2794_0_0j7
  · exact n2794_0_0j8
  · exact n2794_0_0j9
  · exact n2794_0_0j10
private theorem n2795_0_0j0 : SpanFeatureComponent (atomOwner ⟨2795,by decide⟩) 124 (⟨41856629,67108864,by decide,by decide⟩ : ℚ) (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2795_0_0v (by simp) n2795_0_0t0
private theorem n2795_0_0j1 : SpanFeatureComponent (atomOwner ⟨2795,by decide⟩) 124 (⟨41856629,67108864,by decide,by decide⟩ : ℚ) (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2795_0_0v (by simp) n2795_0_0t1
private theorem n2795_0_0j2 : SpanFeatureComponent (atomOwner ⟨2795,by decide⟩) 124 (⟨41856629,67108864,by decide,by decide⟩ : ℚ) (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2795_0_0v (by simp) n2795_0_0t2
private theorem n2795_0_0j3 : SpanFeatureComponent (atomOwner ⟨2795,by decide⟩) 124 (⟨41856629,67108864,by decide,by decide⟩ : ℚ) (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2795_0_0v (by simp) n2795_0_0t3
private theorem n2795_0_0j5 : SpanFeatureComponent (atomOwner ⟨2795,by decide⟩) 124 (⟨41856629,67108864,by decide,by decide⟩ : ℚ) (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2795_0_0v (by simp) n2795_0_0t5
private theorem n2795_0_0j6 : SpanFeatureComponent (atomOwner ⟨2795,by decide⟩) 124 (⟨41856629,67108864,by decide,by decide⟩ : ℚ) (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2795_0_0v (fun _ => activeSpan124) n2795_0_0t6
private theorem n2795_0_0j7 : SpanFeatureComponent (atomOwner ⟨2795,by decide⟩) 124 (⟨41856629,67108864,by decide,by decide⟩ : ℚ) (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2795_0_0v (by simp) n2795_0_0t7
private theorem n2795_0_0j8 : SpanFeatureComponent (atomOwner ⟨2795,by decide⟩) 124 (⟨41856629,67108864,by decide,by decide⟩ : ℚ) (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2795_0_0v (by simp) n2795_0_0t8
private theorem n2795_0_0j9 : SpanFeatureComponent (atomOwner ⟨2795,by decide⟩) 124 (⟨41856629,67108864,by decide,by decide⟩ : ℚ) (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2795_0_0v (by simp) n2795_0_0t9
private theorem n2795_0_0j4 : SpanFeatureComponent (atomOwner ⟨2795,by decide⟩) 124 (⟨41856629,67108864,by decide,by decide⟩ : ℚ) (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2795_valid endpointValue2796_valid endpointPass2795_4
private theorem n2795_0_0j10 : SpanFeatureComponent (atomOwner ⟨2795,by decide⟩) 124 (⟨41856629,67108864,by decide,by decide⟩ : ℚ) (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2795_valid endpointValue2796_valid endpointPass2795_10
theorem atomReplay2795 : Numerics.SpanFeatureBounds (atomOwner ⟨2795,by decide⟩) (atomSpan ⟨2795,by decide⟩) (atomLeft ⟨2795,by decide⟩) (atomRight ⟨2795,by decide⟩) := by
  have hs : atomSpan ⟨2795,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2795,by decide⟩ = (⟨41856629,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2795,by decide⟩ = (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2795_0_0j0
  · exact n2795_0_0j1
  · exact n2795_0_0j2
  · exact n2795_0_0j3
  · exact n2795_0_0j4
  · exact n2795_0_0j5
  · exact n2795_0_0j6
  · exact n2795_0_0j7
  · exact n2795_0_0j8
  · exact n2795_0_0j9
  · exact n2795_0_0j10
private theorem n2796_0_0j0 : SpanFeatureComponent (atomOwner ⟨2796,by decide⟩) 124 (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2796_0_0v (by simp) n2796_0_0t0
private theorem n2796_0_0j1 : SpanFeatureComponent (atomOwner ⟨2796,by decide⟩) 124 (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2796_0_0v (by simp) n2796_0_0t1
private theorem n2796_0_0j2 : SpanFeatureComponent (atomOwner ⟨2796,by decide⟩) 124 (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2796_0_0v (by simp) n2796_0_0t2
private theorem n2796_0_0j3 : SpanFeatureComponent (atomOwner ⟨2796,by decide⟩) 124 (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2796_0_0v (by simp) n2796_0_0t3
private theorem n2796_0_0j5 : SpanFeatureComponent (atomOwner ⟨2796,by decide⟩) 124 (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2796_0_0v (by simp) n2796_0_0t5
private theorem n2796_0_0j6 : SpanFeatureComponent (atomOwner ⟨2796,by decide⟩) 124 (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2796_0_0v (fun _ => activeSpan124) n2796_0_0t6
private theorem n2796_0_0j7 : SpanFeatureComponent (atomOwner ⟨2796,by decide⟩) 124 (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2796_0_0v (by simp) n2796_0_0t7
private theorem n2796_0_0j8 : SpanFeatureComponent (atomOwner ⟨2796,by decide⟩) 124 (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2796_0_0v (by simp) n2796_0_0t8
private theorem n2796_0_0j9 : SpanFeatureComponent (atomOwner ⟨2796,by decide⟩) 124 (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2796_0_0v (by simp) n2796_0_0t9
private theorem n2796_0_0j4 : SpanFeatureComponent (atomOwner ⟨2796,by decide⟩) 124 (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2796_valid endpointValue2797_valid endpointPass2796_4
private theorem n2796_0_0j10 : SpanFeatureComponent (atomOwner ⟨2796,by decide⟩) 124 (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2796_valid endpointValue2797_valid endpointPass2796_10
theorem atomReplay2796 : Numerics.SpanFeatureBounds (atomOwner ⟨2796,by decide⟩) (atomSpan ⟨2796,by decide⟩) (atomLeft ⟨2796,by decide⟩) (atomRight ⟨2796,by decide⟩) := by
  have hs : atomSpan ⟨2796,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2796,by decide⟩ = (⟨3531702079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2796,by decide⟩ = (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2796_0_0j0
  · exact n2796_0_0j1
  · exact n2796_0_0j2
  · exact n2796_0_0j3
  · exact n2796_0_0j4
  · exact n2796_0_0j5
  · exact n2796_0_0j6
  · exact n2796_0_0j7
  · exact n2796_0_0j8
  · exact n2796_0_0j9
  · exact n2796_0_0j10
private theorem n2797_0_0j0 : SpanFeatureComponent (atomOwner ⟨2797,by decide⟩) 124 (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) (⟨654037,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2797_0_0v (by simp) n2797_0_0t0
private theorem n2797_0_0j1 : SpanFeatureComponent (atomOwner ⟨2797,by decide⟩) 124 (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) (⟨654037,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2797_0_0v (by simp) n2797_0_0t1
private theorem n2797_0_0j2 : SpanFeatureComponent (atomOwner ⟨2797,by decide⟩) 124 (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) (⟨654037,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2797_0_0v (by simp) n2797_0_0t2
private theorem n2797_0_0j3 : SpanFeatureComponent (atomOwner ⟨2797,by decide⟩) 124 (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) (⟨654037,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2797_0_0v (by simp) n2797_0_0t3
private theorem n2797_0_0j5 : SpanFeatureComponent (atomOwner ⟨2797,by decide⟩) 124 (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) (⟨654037,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2797_0_0v (by simp) n2797_0_0t5
private theorem n2797_0_0j6 : SpanFeatureComponent (atomOwner ⟨2797,by decide⟩) 124 (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) (⟨654037,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2797_0_0v (fun _ => activeSpan124) n2797_0_0t6
private theorem n2797_0_0j7 : SpanFeatureComponent (atomOwner ⟨2797,by decide⟩) 124 (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) (⟨654037,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2797_0_0v (by simp) n2797_0_0t7
private theorem n2797_0_0j8 : SpanFeatureComponent (atomOwner ⟨2797,by decide⟩) 124 (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) (⟨654037,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2797_0_0v (by simp) n2797_0_0t8
private theorem n2797_0_0j9 : SpanFeatureComponent (atomOwner ⟨2797,by decide⟩) 124 (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) (⟨654037,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2797_0_0v (by simp) n2797_0_0t9
private theorem n2797_0_0j4 : SpanFeatureComponent (atomOwner ⟨2797,by decide⟩) 124 (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) (⟨654037,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2797_valid endpointValue2798_valid endpointPass2797_4
private theorem n2797_0_0j10 : SpanFeatureComponent (atomOwner ⟨2797,by decide⟩) 124 (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) (⟨654037,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2797_valid endpointValue2798_valid endpointPass2797_10
theorem atomReplay2797 : Numerics.SpanFeatureBounds (atomOwner ⟨2797,by decide⟩) (atomSpan ⟨2797,by decide⟩) (atomLeft ⟨2797,by decide⟩) (atomRight ⟨2797,by decide⟩) := by
  have hs : atomSpan ⟨2797,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2797,by decide⟩ = (⟨28254007909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2797,by decide⟩ = (⟨654037,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2797_0_0j0
  · exact n2797_0_0j1
  · exact n2797_0_0j2
  · exact n2797_0_0j3
  · exact n2797_0_0j4
  · exact n2797_0_0j5
  · exact n2797_0_0j6
  · exact n2797_0_0j7
  · exact n2797_0_0j8
  · exact n2797_0_0j9
  · exact n2797_0_0j10
private theorem n2798_0_0j0 : SpanFeatureComponent (atomOwner ⟨2798,by decide⟩) 124 (⟨654037,1048576,by decide,by decide⟩ : ℚ) (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2798_0_0v (by simp) n2798_0_0t0
private theorem n2798_0_0j1 : SpanFeatureComponent (atomOwner ⟨2798,by decide⟩) 124 (⟨654037,1048576,by decide,by decide⟩ : ℚ) (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2798_0_0v (by simp) n2798_0_0t1
private theorem n2798_0_0j2 : SpanFeatureComponent (atomOwner ⟨2798,by decide⟩) 124 (⟨654037,1048576,by decide,by decide⟩ : ℚ) (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2798_0_0v (by simp) n2798_0_0t2
private theorem n2798_0_0j3 : SpanFeatureComponent (atomOwner ⟨2798,by decide⟩) 124 (⟨654037,1048576,by decide,by decide⟩ : ℚ) (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2798_0_0v (by simp) n2798_0_0t3
private theorem n2798_0_0j5 : SpanFeatureComponent (atomOwner ⟨2798,by decide⟩) 124 (⟨654037,1048576,by decide,by decide⟩ : ℚ) (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2798_0_0v (by simp) n2798_0_0t5
private theorem n2798_0_0j6 : SpanFeatureComponent (atomOwner ⟨2798,by decide⟩) 124 (⟨654037,1048576,by decide,by decide⟩ : ℚ) (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2798_0_0v (fun _ => activeSpan124) n2798_0_0t6
private theorem n2798_0_0j7 : SpanFeatureComponent (atomOwner ⟨2798,by decide⟩) 124 (⟨654037,1048576,by decide,by decide⟩ : ℚ) (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2798_0_0v (by simp) n2798_0_0t7
private theorem n2798_0_0j8 : SpanFeatureComponent (atomOwner ⟨2798,by decide⟩) 124 (⟨654037,1048576,by decide,by decide⟩ : ℚ) (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2798_0_0v (by simp) n2798_0_0t8
private theorem n2798_0_0j9 : SpanFeatureComponent (atomOwner ⟨2798,by decide⟩) 124 (⟨654037,1048576,by decide,by decide⟩ : ℚ) (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2798_0_0v (by simp) n2798_0_0t9
private theorem n2798_0_0j4 : SpanFeatureComponent (atomOwner ⟨2798,by decide⟩) 124 (⟨654037,1048576,by decide,by decide⟩ : ℚ) (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2798_valid endpointValue2799_valid endpointPass2798_4
private theorem n2798_0_0j10 : SpanFeatureComponent (atomOwner ⟨2798,by decide⟩) 124 (⟨654037,1048576,by decide,by decide⟩ : ℚ) (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2798_valid endpointValue2799_valid endpointPass2798_10
theorem atomReplay2798 : Numerics.SpanFeatureBounds (atomOwner ⟨2798,by decide⟩) (atomSpan ⟨2798,by decide⟩) (atomLeft ⟨2798,by decide⟩) (atomRight ⟨2798,by decide⟩) := by
  have hs : atomSpan ⟨2798,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2798,by decide⟩ = (⟨654037,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2798,by decide⟩ = (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2798_0_0j0
  · exact n2798_0_0j1
  · exact n2798_0_0j2
  · exact n2798_0_0j3
  · exact n2798_0_0j4
  · exact n2798_0_0j5
  · exact n2798_0_0j6
  · exact n2798_0_0j7
  · exact n2798_0_0j8
  · exact n2798_0_0j9
  · exact n2798_0_0j10
private theorem n2799_0_0j0 : SpanFeatureComponent (atomOwner ⟨2799,by decide⟩) 124 (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) (⟨141275885,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2799_0_0v (by simp) n2799_0_0t0
private theorem n2799_0_0j1 : SpanFeatureComponent (atomOwner ⟨2799,by decide⟩) 124 (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) (⟨141275885,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2799_0_0v (by simp) n2799_0_0t1
private theorem n2799_0_0j2 : SpanFeatureComponent (atomOwner ⟨2799,by decide⟩) 124 (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) (⟨141275885,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2799_0_0v (by simp) n2799_0_0t2
private theorem n2799_0_0j3 : SpanFeatureComponent (atomOwner ⟨2799,by decide⟩) 124 (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) (⟨141275885,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2799_0_0v (by simp) n2799_0_0t3
private theorem n2799_0_0j5 : SpanFeatureComponent (atomOwner ⟨2799,by decide⟩) 124 (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) (⟨141275885,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2799_0_0v (by simp) n2799_0_0t5
private theorem n2799_0_0j6 : SpanFeatureComponent (atomOwner ⟨2799,by decide⟩) 124 (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) (⟨141275885,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2799_0_0v (fun _ => activeSpan124) n2799_0_0t6
private theorem n2799_0_0j7 : SpanFeatureComponent (atomOwner ⟨2799,by decide⟩) 124 (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) (⟨141275885,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2799_0_0v (by simp) n2799_0_0t7
private theorem n2799_0_0j8 : SpanFeatureComponent (atomOwner ⟨2799,by decide⟩) 124 (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) (⟨141275885,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2799_0_0v (by simp) n2799_0_0t8
private theorem n2799_0_0j9 : SpanFeatureComponent (atomOwner ⟨2799,by decide⟩) 124 (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) (⟨141275885,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2799_0_0v (by simp) n2799_0_0t9
private theorem n2799_0_0j4 : SpanFeatureComponent (atomOwner ⟨2799,by decide⟩) 124 (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) (⟨141275885,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2799_valid endpointValue2800_valid endpointPass2799_4
private theorem n2799_0_0j10 : SpanFeatureComponent (atomOwner ⟨2799,by decide⟩) 124 (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) (⟨141275885,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2799_valid endpointValue2800_valid endpointPass2799_10
theorem atomReplay2799 : Numerics.SpanFeatureBounds (atomOwner ⟨2799,by decide⟩) (atomSpan ⟨2799,by decide⟩) (atomLeft ⟨2799,by decide⟩) (atomRight ⟨2799,by decide⟩) := by
  have hs : atomSpan ⟨2799,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2799,by decide⟩ = (⟨28254788099,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2799,by decide⟩ = (⟨141275885,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2799_0_0j0
  · exact n2799_0_0j1
  · exact n2799_0_0j2
  · exact n2799_0_0j3
  · exact n2799_0_0j4
  · exact n2799_0_0j5
  · exact n2799_0_0j6
  · exact n2799_0_0j7
  · exact n2799_0_0j8
  · exact n2799_0_0j9
  · exact n2799_0_0j10
private theorem n2800_0_0j0 : SpanFeatureComponent (atomOwner ⟨2800,by decide⟩) 124 (⟨141275885,226492416,by decide,by decide⟩ : ℚ) (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2800_0_0v (by simp) n2800_0_0t0
private theorem n2800_0_0j1 : SpanFeatureComponent (atomOwner ⟨2800,by decide⟩) 124 (⟨141275885,226492416,by decide,by decide⟩ : ℚ) (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2800_0_0v (by simp) n2800_0_0t1
private theorem n2800_0_0j2 : SpanFeatureComponent (atomOwner ⟨2800,by decide⟩) 124 (⟨141275885,226492416,by decide,by decide⟩ : ℚ) (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2800_0_0v (by simp) n2800_0_0t2
private theorem n2800_0_0j3 : SpanFeatureComponent (atomOwner ⟨2800,by decide⟩) 124 (⟨141275885,226492416,by decide,by decide⟩ : ℚ) (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2800_0_0v (by simp) n2800_0_0t3
private theorem n2800_0_0j5 : SpanFeatureComponent (atomOwner ⟨2800,by decide⟩) 124 (⟨141275885,226492416,by decide,by decide⟩ : ℚ) (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2800_0_0v (by simp) n2800_0_0t5
private theorem n2800_0_0j6 : SpanFeatureComponent (atomOwner ⟨2800,by decide⟩) 124 (⟨141275885,226492416,by decide,by decide⟩ : ℚ) (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2800_0_0v (fun _ => activeSpan124) n2800_0_0t6
private theorem n2800_0_0j7 : SpanFeatureComponent (atomOwner ⟨2800,by decide⟩) 124 (⟨141275885,226492416,by decide,by decide⟩ : ℚ) (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2800_0_0v (by simp) n2800_0_0t7
private theorem n2800_0_0j8 : SpanFeatureComponent (atomOwner ⟨2800,by decide⟩) 124 (⟨141275885,226492416,by decide,by decide⟩ : ℚ) (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2800_0_0v (by simp) n2800_0_0t8
private theorem n2800_0_0j9 : SpanFeatureComponent (atomOwner ⟨2800,by decide⟩) 124 (⟨141275885,226492416,by decide,by decide⟩ : ℚ) (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2800_0_0v (by simp) n2800_0_0t9
private theorem n2800_0_0j4 : SpanFeatureComponent (atomOwner ⟨2800,by decide⟩) 124 (⟨141275885,226492416,by decide,by decide⟩ : ℚ) (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2800_valid endpointValue2801_valid endpointPass2800_4
private theorem n2800_0_0j10 : SpanFeatureComponent (atomOwner ⟨2800,by decide⟩) 124 (⟨141275885,226492416,by decide,by decide⟩ : ℚ) (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2800_valid endpointValue2801_valid endpointPass2800_10
theorem atomReplay2800 : Numerics.SpanFeatureBounds (atomOwner ⟨2800,by decide⟩) (atomSpan ⟨2800,by decide⟩) (atomLeft ⟨2800,by decide⟩) (atomRight ⟨2800,by decide⟩) := by
  have hs : atomSpan ⟨2800,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2800,by decide⟩ = (⟨141275885,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2800,by decide⟩ = (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2800_0_0j0
  · exact n2800_0_0j1
  · exact n2800_0_0j2
  · exact n2800_0_0j3
  · exact n2800_0_0j4
  · exact n2800_0_0j5
  · exact n2800_0_0j6
  · exact n2800_0_0j7
  · exact n2800_0_0j8
  · exact n2800_0_0j9
  · exact n2800_0_0j10
private theorem n2801_0_0j0 : SpanFeatureComponent (atomOwner ⟨2801,by decide⟩) 124 (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) (⟨55187407,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2801_0_0v (by simp) n2801_0_0t0
private theorem n2801_0_0j1 : SpanFeatureComponent (atomOwner ⟨2801,by decide⟩) 124 (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) (⟨55187407,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2801_0_0v (by simp) n2801_0_0t1
private theorem n2801_0_0j2 : SpanFeatureComponent (atomOwner ⟨2801,by decide⟩) 124 (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) (⟨55187407,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2801_0_0v (by simp) n2801_0_0t2
private theorem n2801_0_0j3 : SpanFeatureComponent (atomOwner ⟨2801,by decide⟩) 124 (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) (⟨55187407,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2801_0_0v (by simp) n2801_0_0t3
private theorem n2801_0_0j5 : SpanFeatureComponent (atomOwner ⟨2801,by decide⟩) 124 (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) (⟨55187407,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2801_0_0v (by simp) n2801_0_0t5
private theorem n2801_0_0j6 : SpanFeatureComponent (atomOwner ⟨2801,by decide⟩) 124 (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) (⟨55187407,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2801_0_0v (fun _ => activeSpan124) n2801_0_0t6
private theorem n2801_0_0j7 : SpanFeatureComponent (atomOwner ⟨2801,by decide⟩) 124 (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) (⟨55187407,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2801_0_0v (by simp) n2801_0_0t7
private theorem n2801_0_0j8 : SpanFeatureComponent (atomOwner ⟨2801,by decide⟩) 124 (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) (⟨55187407,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2801_0_0v (by simp) n2801_0_0t8
private theorem n2801_0_0j9 : SpanFeatureComponent (atomOwner ⟨2801,by decide⟩) 124 (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) (⟨55187407,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2801_0_0v (by simp) n2801_0_0t9
private theorem n2801_0_0j4 : SpanFeatureComponent (atomOwner ⟨2801,by decide⟩) 124 (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) (⟨55187407,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2801_valid endpointValue2802_valid endpointPass2801_4
private theorem n2801_0_0j10 : SpanFeatureComponent (atomOwner ⟨2801,by decide⟩) 124 (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) (⟨55187407,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2801_valid endpointValue2802_valid endpointPass2801_10
theorem atomReplay2801 : Numerics.SpanFeatureBounds (atomOwner ⟨2801,by decide⟩) (atomSpan ⟨2801,by decide⟩) (atomLeft ⟨2801,by decide⟩) (atomRight ⟨2801,by decide⟩) := by
  have hs : atomSpan ⟨2801,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2801,by decide⟩ = (⟨1046502411,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2801,by decide⟩ = (⟨55187407,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2801_0_0j0
  · exact n2801_0_0j1
  · exact n2801_0_0j2
  · exact n2801_0_0j3
  · exact n2801_0_0j4
  · exact n2801_0_0j5
  · exact n2801_0_0j6
  · exact n2801_0_0j7
  · exact n2801_0_0j8
  · exact n2801_0_0j9
  · exact n2801_0_0j10
private theorem n2802_0_0j0 : SpanFeatureComponent (atomOwner ⟨2802,by decide⟩) 124 (⟨55187407,88473600,by decide,by decide⟩ : ℚ) (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2802_0_0v (by simp) n2802_0_0t0
private theorem n2802_0_0j1 : SpanFeatureComponent (atomOwner ⟨2802,by decide⟩) 124 (⟨55187407,88473600,by decide,by decide⟩ : ℚ) (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2802_0_0v (by simp) n2802_0_0t1
private theorem n2802_0_0j2 : SpanFeatureComponent (atomOwner ⟨2802,by decide⟩) 124 (⟨55187407,88473600,by decide,by decide⟩ : ℚ) (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2802_0_0v (by simp) n2802_0_0t2
private theorem n2802_0_0j3 : SpanFeatureComponent (atomOwner ⟨2802,by decide⟩) 124 (⟨55187407,88473600,by decide,by decide⟩ : ℚ) (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2802_0_0v (by simp) n2802_0_0t3
private theorem n2802_0_0j5 : SpanFeatureComponent (atomOwner ⟨2802,by decide⟩) 124 (⟨55187407,88473600,by decide,by decide⟩ : ℚ) (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2802_0_0v (by simp) n2802_0_0t5
private theorem n2802_0_0j6 : SpanFeatureComponent (atomOwner ⟨2802,by decide⟩) 124 (⟨55187407,88473600,by decide,by decide⟩ : ℚ) (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2802_0_0v (fun _ => activeSpan124) n2802_0_0t6
private theorem n2802_0_0j7 : SpanFeatureComponent (atomOwner ⟨2802,by decide⟩) 124 (⟨55187407,88473600,by decide,by decide⟩ : ℚ) (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2802_0_0v (by simp) n2802_0_0t7
private theorem n2802_0_0j8 : SpanFeatureComponent (atomOwner ⟨2802,by decide⟩) 124 (⟨55187407,88473600,by decide,by decide⟩ : ℚ) (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2802_0_0v (by simp) n2802_0_0t8
private theorem n2802_0_0j9 : SpanFeatureComponent (atomOwner ⟨2802,by decide⟩) 124 (⟨55187407,88473600,by decide,by decide⟩ : ℚ) (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2802_0_0v (by simp) n2802_0_0t9
private theorem n2802_0_0j4 : SpanFeatureComponent (atomOwner ⟨2802,by decide⟩) 124 (⟨55187407,88473600,by decide,by decide⟩ : ℚ) (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2802_valid endpointValue2803_valid endpointPass2802_4
private theorem n2802_0_0j10 : SpanFeatureComponent (atomOwner ⟨2802,by decide⟩) 124 (⟨55187407,88473600,by decide,by decide⟩ : ℚ) (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2802_valid endpointValue2803_valid endpointPass2802_10
theorem atomReplay2802 : Numerics.SpanFeatureBounds (atomOwner ⟨2802,by decide⟩) (atomSpan ⟨2802,by decide⟩) (atomLeft ⟨2802,by decide⟩) (atomRight ⟨2802,by decide⟩) := by
  have hs : atomSpan ⟨2802,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2802,by decide⟩ = (⟨55187407,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2802,by decide⟩ = (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2802_0_0j0
  · exact n2802_0_0j1
  · exact n2802_0_0j2
  · exact n2802_0_0j3
  · exact n2802_0_0j4
  · exact n2802_0_0j5
  · exact n2802_0_0j6
  · exact n2802_0_0j7
  · exact n2802_0_0j8
  · exact n2802_0_0j9
  · exact n2802_0_0j10
private theorem n2803_0_0j0 : SpanFeatureComponent (atomOwner ⟨2803,by decide⟩) 124 (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) (⟨130818169,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2803_0_0v (by simp) n2803_0_0t0
private theorem n2803_0_0j1 : SpanFeatureComponent (atomOwner ⟨2803,by decide⟩) 124 (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) (⟨130818169,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2803_0_0v (by simp) n2803_0_0t1
private theorem n2803_0_0j2 : SpanFeatureComponent (atomOwner ⟨2803,by decide⟩) 124 (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) (⟨130818169,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2803_0_0v (by simp) n2803_0_0t2
private theorem n2803_0_0j3 : SpanFeatureComponent (atomOwner ⟨2803,by decide⟩) 124 (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) (⟨130818169,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2803_0_0v (by simp) n2803_0_0t3
private theorem n2803_0_0j5 : SpanFeatureComponent (atomOwner ⟨2803,by decide⟩) 124 (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) (⟨130818169,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2803_0_0v (by simp) n2803_0_0t5
private theorem n2803_0_0j6 : SpanFeatureComponent (atomOwner ⟨2803,by decide⟩) 124 (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) (⟨130818169,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2803_0_0v (fun _ => activeSpan124) n2803_0_0t6
private theorem n2803_0_0j7 : SpanFeatureComponent (atomOwner ⟨2803,by decide⟩) 124 (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) (⟨130818169,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2803_0_0v (by simp) n2803_0_0t7
private theorem n2803_0_0j8 : SpanFeatureComponent (atomOwner ⟨2803,by decide⟩) 124 (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) (⟨130818169,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2803_0_0v (by simp) n2803_0_0t8
private theorem n2803_0_0j9 : SpanFeatureComponent (atomOwner ⟨2803,by decide⟩) 124 (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) (⟨130818169,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2803_0_0v (by simp) n2803_0_0t9
private theorem n2803_0_0j4 : SpanFeatureComponent (atomOwner ⟨2803,by decide⟩) 124 (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) (⟨130818169,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2803_valid endpointValue2804_valid endpointPass2803_4
private theorem n2803_0_0j10 : SpanFeatureComponent (atomOwner ⟨2803,by decide⟩) 124 (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) (⟨130818169,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2803_valid endpointValue2804_valid endpointPass2803_10
theorem atomReplay2803 : Numerics.SpanFeatureBounds (atomOwner ⟨2803,by decide⟩) (atomSpan ⟨2803,by decide⟩) (atomLeft ⟨2803,by decide⟩) (atomRight ⟨2803,by decide⟩) := by
  have hs : atomSpan ⟨2803,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2803,by decide⟩ = (⟨5651267771,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2803,by decide⟩ = (⟨130818169,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2803_0_0j0
  · exact n2803_0_0j1
  · exact n2803_0_0j2
  · exact n2803_0_0j3
  · exact n2803_0_0j4
  · exact n2803_0_0j5
  · exact n2803_0_0j6
  · exact n2803_0_0j7
  · exact n2803_0_0j8
  · exact n2803_0_0j9
  · exact n2803_0_0j10
private theorem n2804_0_0j0 : SpanFeatureComponent (atomOwner ⟨2804,by decide⟩) 124 (⟨130818169,209715200,by decide,by decide⟩ : ℚ) (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2804_0_0v (by simp) n2804_0_0t0
private theorem n2804_0_0j1 : SpanFeatureComponent (atomOwner ⟨2804,by decide⟩) 124 (⟨130818169,209715200,by decide,by decide⟩ : ℚ) (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2804_0_0v (by simp) n2804_0_0t1
private theorem n2804_0_0j2 : SpanFeatureComponent (atomOwner ⟨2804,by decide⟩) 124 (⟨130818169,209715200,by decide,by decide⟩ : ℚ) (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2804_0_0v (by simp) n2804_0_0t2
private theorem n2804_0_0j3 : SpanFeatureComponent (atomOwner ⟨2804,by decide⟩) 124 (⟨130818169,209715200,by decide,by decide⟩ : ℚ) (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2804_0_0v (by simp) n2804_0_0t3
private theorem n2804_0_0j5 : SpanFeatureComponent (atomOwner ⟨2804,by decide⟩) 124 (⟨130818169,209715200,by decide,by decide⟩ : ℚ) (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2804_0_0v (by simp) n2804_0_0t5
private theorem n2804_0_0j6 : SpanFeatureComponent (atomOwner ⟨2804,by decide⟩) 124 (⟨130818169,209715200,by decide,by decide⟩ : ℚ) (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2804_0_0v (fun _ => activeSpan124) n2804_0_0t6
private theorem n2804_0_0j7 : SpanFeatureComponent (atomOwner ⟨2804,by decide⟩) 124 (⟨130818169,209715200,by decide,by decide⟩ : ℚ) (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2804_0_0v (by simp) n2804_0_0t7
private theorem n2804_0_0j8 : SpanFeatureComponent (atomOwner ⟨2804,by decide⟩) 124 (⟨130818169,209715200,by decide,by decide⟩ : ℚ) (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2804_0_0v (by simp) n2804_0_0t8
private theorem n2804_0_0j9 : SpanFeatureComponent (atomOwner ⟨2804,by decide⟩) 124 (⟨130818169,209715200,by decide,by decide⟩ : ℚ) (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2804_0_0v (by simp) n2804_0_0t9
private theorem n2804_0_0j4 : SpanFeatureComponent (atomOwner ⟨2804,by decide⟩) 124 (⟨130818169,209715200,by decide,by decide⟩ : ℚ) (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2804_valid endpointValue2805_valid endpointPass2804_4
private theorem n2804_0_0j10 : SpanFeatureComponent (atomOwner ⟨2804,by decide⟩) 124 (⟨130818169,209715200,by decide,by decide⟩ : ℚ) (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2804_valid endpointValue2805_valid endpointPass2804_10
theorem atomReplay2804 : Numerics.SpanFeatureBounds (atomOwner ⟨2804,by decide⟩) (atomSpan ⟨2804,by decide⟩) (atomLeft ⟨2804,by decide⟩) (atomRight ⟨2804,by decide⟩) := by
  have hs : atomSpan ⟨2804,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2804,by decide⟩ = (⟨130818169,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2804,by decide⟩ = (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2804_0_0j0
  · exact n2804_0_0j1
  · exact n2804_0_0j2
  · exact n2804_0_0j3
  · exact n2804_0_0j4
  · exact n2804_0_0j5
  · exact n2804_0_0j6
  · exact n2804_0_0j7
  · exact n2804_0_0j8
  · exact n2804_0_0j9
  · exact n2804_0_0j10
private theorem n2805_0_0j0 : SpanFeatureComponent (atomOwner ⟨2805,by decide⟩) 124 (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) (⟨441523333,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2805_0_0v (by simp) n2805_0_0t0
private theorem n2805_0_0j1 : SpanFeatureComponent (atomOwner ⟨2805,by decide⟩) 124 (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) (⟨441523333,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2805_0_0v (by simp) n2805_0_0t1
private theorem n2805_0_0j2 : SpanFeatureComponent (atomOwner ⟨2805,by decide⟩) 124 (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) (⟨441523333,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2805_0_0v (by simp) n2805_0_0t2
private theorem n2805_0_0j3 : SpanFeatureComponent (atomOwner ⟨2805,by decide⟩) 124 (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) (⟨441523333,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2805_0_0v (by simp) n2805_0_0t3
private theorem n2805_0_0j5 : SpanFeatureComponent (atomOwner ⟨2805,by decide⟩) 124 (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) (⟨441523333,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2805_0_0v (by simp) n2805_0_0t5
private theorem n2805_0_0j6 : SpanFeatureComponent (atomOwner ⟨2805,by decide⟩) 124 (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) (⟨441523333,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2805_0_0v (fun _ => activeSpan124) n2805_0_0t6
private theorem n2805_0_0j7 : SpanFeatureComponent (atomOwner ⟨2805,by decide⟩) 124 (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) (⟨441523333,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2805_0_0v (by simp) n2805_0_0t7
private theorem n2805_0_0j8 : SpanFeatureComponent (atomOwner ⟨2805,by decide⟩) 124 (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) (⟨441523333,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2805_0_0v (by simp) n2805_0_0t8
private theorem n2805_0_0j9 : SpanFeatureComponent (atomOwner ⟨2805,by decide⟩) 124 (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) (⟨441523333,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2805_0_0v (by simp) n2805_0_0t9
private theorem n2805_0_0j4 : SpanFeatureComponent (atomOwner ⟨2805,by decide⟩) 124 (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) (⟨441523333,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2805_valid endpointValue2806_valid endpointPass2805_4
private theorem n2805_0_0j10 : SpanFeatureComponent (atomOwner ⟨2805,by decide⟩) 124 (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) (⟨441523333,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2805_valid endpointValue2806_valid endpointPass2805_10
theorem atomReplay2805 : Numerics.SpanFeatureBounds (atomOwner ⟨2805,by decide⟩) (atomSpan ⟨2805,by decide⟩) (atomLeft ⟨2805,by decide⟩) (atomRight ⟨2805,by decide⟩) := by
  have hs : atomSpan ⟨2805,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2805,by decide⟩ = (⟨1130284373,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2805,by decide⟩ = (⟨441523333,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2805_0_0j0
  · exact n2805_0_0j1
  · exact n2805_0_0j2
  · exact n2805_0_0j3
  · exact n2805_0_0j4
  · exact n2805_0_0j5
  · exact n2805_0_0j6
  · exact n2805_0_0j7
  · exact n2805_0_0j8
  · exact n2805_0_0j9
  · exact n2805_0_0j10
private theorem n2806_0_0j0 : SpanFeatureComponent (atomOwner ⟨2806,by decide⟩) 124 (⟨441523333,707788800,by decide,by decide⟩ : ℚ) (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2806_0_0v (by simp) n2806_0_0t0
private theorem n2806_0_0j1 : SpanFeatureComponent (atomOwner ⟨2806,by decide⟩) 124 (⟨441523333,707788800,by decide,by decide⟩ : ℚ) (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2806_0_0v (by simp) n2806_0_0t1
private theorem n2806_0_0j2 : SpanFeatureComponent (atomOwner ⟨2806,by decide⟩) 124 (⟨441523333,707788800,by decide,by decide⟩ : ℚ) (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2806_0_0v (by simp) n2806_0_0t2
private theorem n2806_0_0j3 : SpanFeatureComponent (atomOwner ⟨2806,by decide⟩) 124 (⟨441523333,707788800,by decide,by decide⟩ : ℚ) (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2806_0_0v (by simp) n2806_0_0t3
private theorem n2806_0_0j5 : SpanFeatureComponent (atomOwner ⟨2806,by decide⟩) 124 (⟨441523333,707788800,by decide,by decide⟩ : ℚ) (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2806_0_0v (by simp) n2806_0_0t5
private theorem n2806_0_0j6 : SpanFeatureComponent (atomOwner ⟨2806,by decide⟩) 124 (⟨441523333,707788800,by decide,by decide⟩ : ℚ) (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2806_0_0v (fun _ => activeSpan124) n2806_0_0t6
private theorem n2806_0_0j7 : SpanFeatureComponent (atomOwner ⟨2806,by decide⟩) 124 (⟨441523333,707788800,by decide,by decide⟩ : ℚ) (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2806_0_0v (by simp) n2806_0_0t7
private theorem n2806_0_0j8 : SpanFeatureComponent (atomOwner ⟨2806,by decide⟩) 124 (⟨441523333,707788800,by decide,by decide⟩ : ℚ) (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2806_0_0v (by simp) n2806_0_0t8
private theorem n2806_0_0j9 : SpanFeatureComponent (atomOwner ⟨2806,by decide⟩) 124 (⟨441523333,707788800,by decide,by decide⟩ : ℚ) (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2806_0_0v (by simp) n2806_0_0t9
private theorem n2806_0_0j4 : SpanFeatureComponent (atomOwner ⟨2806,by decide⟩) 124 (⟨441523333,707788800,by decide,by decide⟩ : ℚ) (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2806_valid endpointValue2807_valid endpointPass2806_4
private theorem n2806_0_0j10 : SpanFeatureComponent (atomOwner ⟨2806,by decide⟩) 124 (⟨441523333,707788800,by decide,by decide⟩ : ℚ) (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2806_valid endpointValue2807_valid endpointPass2806_10
theorem atomReplay2806 : Numerics.SpanFeatureBounds (atomOwner ⟨2806,by decide⟩) (atomSpan ⟨2806,by decide⟩) (atomLeft ⟨2806,by decide⟩) (atomRight ⟨2806,by decide⟩) := by
  have hs : atomSpan ⟨2806,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2806,by decide⟩ = (⟨441523333,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2806,by decide⟩ = (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2806_0_0j0
  · exact n2806_0_0j1
  · exact n2806_0_0j2
  · exact n2806_0_0j3
  · exact n2806_0_0j4
  · exact n2806_0_0j5
  · exact n2806_0_0j6
  · exact n2806_0_0j7
  · exact n2806_0_0j8
  · exact n2806_0_0j9
  · exact n2806_0_0j10
private theorem n2807_0_0j0 : SpanFeatureComponent (atomOwner ⟨2807,by decide⟩) 124 (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2807_0_0v (by simp) n2807_0_0t0
private theorem n2807_0_0j1 : SpanFeatureComponent (atomOwner ⟨2807,by decide⟩) 124 (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2807_0_0v (by simp) n2807_0_0t1
private theorem n2807_0_0j2 : SpanFeatureComponent (atomOwner ⟨2807,by decide⟩) 124 (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2807_0_0v (by simp) n2807_0_0t2
private theorem n2807_0_0j3 : SpanFeatureComponent (atomOwner ⟨2807,by decide⟩) 124 (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2807_0_0v (by simp) n2807_0_0t3
private theorem n2807_0_0j5 : SpanFeatureComponent (atomOwner ⟨2807,by decide⟩) 124 (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2807_0_0v (by simp) n2807_0_0t5
private theorem n2807_0_0j6 : SpanFeatureComponent (atomOwner ⟨2807,by decide⟩) 124 (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2807_0_0v (fun _ => activeSpan124) n2807_0_0t6
private theorem n2807_0_0j7 : SpanFeatureComponent (atomOwner ⟨2807,by decide⟩) 124 (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2807_0_0v (by simp) n2807_0_0t7
private theorem n2807_0_0j8 : SpanFeatureComponent (atomOwner ⟨2807,by decide⟩) 124 (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2807_0_0v (by simp) n2807_0_0t8
private theorem n2807_0_0j9 : SpanFeatureComponent (atomOwner ⟨2807,by decide⟩) 124 (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2807_0_0v (by simp) n2807_0_0t9
private theorem n2807_0_0j4 : SpanFeatureComponent (atomOwner ⟨2807,by decide⟩) 124 (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2807_valid endpointValue2808_valid endpointPass2807_4
private theorem n2807_0_0j10 : SpanFeatureComponent (atomOwner ⟨2807,by decide⟩) 124 (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2807_valid endpointValue2808_valid endpointPass2807_10
theorem atomReplay2807 : Numerics.SpanFeatureBounds (atomOwner ⟨2807,by decide⟩) (atomSpan ⟨2807,by decide⟩) (atomLeft ⟨2807,by decide⟩) (atomRight ⟨2807,by decide⟩) := by
  have hs : atomSpan ⟨2807,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2807,by decide⟩ = (⟨1046588017,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2807,by decide⟩ = (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2807_0_0j0
  · exact n2807_0_0j1
  · exact n2807_0_0j2
  · exact n2807_0_0j3
  · exact n2807_0_0j4
  · exact n2807_0_0j5
  · exact n2807_0_0j6
  · exact n2807_0_0j7
  · exact n2807_0_0j8
  · exact n2807_0_0j9
  · exact n2807_0_0j10
private theorem n2808_0_0j0 : SpanFeatureComponent (atomOwner ⟨2808,by decide⟩) 124 (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2808_0_0v (by simp) n2808_0_0t0
private theorem n2808_0_0j1 : SpanFeatureComponent (atomOwner ⟨2808,by decide⟩) 124 (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2808_0_0v (by simp) n2808_0_0t1
private theorem n2808_0_0j2 : SpanFeatureComponent (atomOwner ⟨2808,by decide⟩) 124 (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2808_0_0v (by simp) n2808_0_0t2
private theorem n2808_0_0j3 : SpanFeatureComponent (atomOwner ⟨2808,by decide⟩) 124 (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2808_0_0v (by simp) n2808_0_0t3
private theorem n2808_0_0j5 : SpanFeatureComponent (atomOwner ⟨2808,by decide⟩) 124 (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2808_0_0v (by simp) n2808_0_0t5
private theorem n2808_0_0j6 : SpanFeatureComponent (atomOwner ⟨2808,by decide⟩) 124 (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2808_0_0v (fun _ => activeSpan124) n2808_0_0t6
private theorem n2808_0_0j7 : SpanFeatureComponent (atomOwner ⟨2808,by decide⟩) 124 (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2808_0_0v (by simp) n2808_0_0t7
private theorem n2808_0_0j8 : SpanFeatureComponent (atomOwner ⟨2808,by decide⟩) 124 (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2808_0_0v (by simp) n2808_0_0t8
private theorem n2808_0_0j9 : SpanFeatureComponent (atomOwner ⟨2808,by decide⟩) 124 (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2808_0_0v (by simp) n2808_0_0t9
private theorem n2808_0_0j4 : SpanFeatureComponent (atomOwner ⟨2808,by decide⟩) 124 (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2808_valid endpointValue2809_valid endpointPass2808_4
private theorem n2808_0_0j10 : SpanFeatureComponent (atomOwner ⟨2808,by decide⟩) 124 (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2808_valid endpointValue2809_valid endpointPass2808_10
theorem atomReplay2808 : Numerics.SpanFeatureBounds (atomOwner ⟨2808,by decide⟩) (atomSpan ⟨2808,by decide⟩) (atomLeft ⟨2808,by decide⟩) (atomRight ⟨2808,by decide⟩) := by
  have hs : atomSpan ⟨2808,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2808,by decide⟩ = (⟨706456469,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2808,by decide⟩ = (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2808_0_0j0
  · exact n2808_0_0j1
  · exact n2808_0_0j2
  · exact n2808_0_0j3
  · exact n2808_0_0j4
  · exact n2808_0_0j5
  · exact n2808_0_0j6
  · exact n2808_0_0j7
  · exact n2808_0_0j8
  · exact n2808_0_0j9
  · exact n2808_0_0j10
private theorem n2809_0_0j0 : SpanFeatureComponent (atomOwner ⟨2809,by decide⟩) 124 (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) (⟨10221,16384,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2809_0_0v (by simp) n2809_0_0t0
private theorem n2809_0_0j1 : SpanFeatureComponent (atomOwner ⟨2809,by decide⟩) 124 (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) (⟨10221,16384,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2809_0_0v (by simp) n2809_0_0t1
private theorem n2809_0_0j2 : SpanFeatureComponent (atomOwner ⟨2809,by decide⟩) 124 (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) (⟨10221,16384,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2809_0_0v (by simp) n2809_0_0t2
private theorem n2809_0_0j3 : SpanFeatureComponent (atomOwner ⟨2809,by decide⟩) 124 (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) (⟨10221,16384,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2809_0_0v (by simp) n2809_0_0t3
private theorem n2809_0_0j5 : SpanFeatureComponent (atomOwner ⟨2809,by decide⟩) 124 (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) (⟨10221,16384,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2809_0_0v (by simp) n2809_0_0t5
private theorem n2809_0_0j6 : SpanFeatureComponent (atomOwner ⟨2809,by decide⟩) 124 (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) (⟨10221,16384,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2809_0_0v (fun _ => activeSpan124) n2809_0_0t6
private theorem n2809_0_0j7 : SpanFeatureComponent (atomOwner ⟨2809,by decide⟩) 124 (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) (⟨10221,16384,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2809_0_0v (by simp) n2809_0_0t7
private theorem n2809_0_0j8 : SpanFeatureComponent (atomOwner ⟨2809,by decide⟩) 124 (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) (⟨10221,16384,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2809_0_0v (by simp) n2809_0_0t8
private theorem n2809_0_0j9 : SpanFeatureComponent (atomOwner ⟨2809,by decide⟩) 124 (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) (⟨10221,16384,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2809_0_0v (by simp) n2809_0_0t9
private theorem n2809_0_0j4 : SpanFeatureComponent (atomOwner ⟨2809,by decide⟩) 124 (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) (⟨10221,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2809_valid endpointValue2810_valid endpointPass2809_4
private theorem n2809_0_0j10 : SpanFeatureComponent (atomOwner ⟨2809,by decide⟩) 124 (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) (⟨10221,16384,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2809_valid endpointValue2810_valid endpointPass2809_10
theorem atomReplay2809 : Numerics.SpanFeatureBounds (atomOwner ⟨2809,by decide⟩) (atomSpan ⟨2809,by decide⟩) (atomLeft ⟨2809,by decide⟩) (atomRight ⟨2809,by decide⟩) := by
  have hs : atomSpan ⟨2809,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2809,by decide⟩ = (⟨28258640209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2809,by decide⟩ = (⟨10221,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2809_0_0j0
  · exact n2809_0_0j1
  · exact n2809_0_0j2
  · exact n2809_0_0j3
  · exact n2809_0_0j4
  · exact n2809_0_0j5
  · exact n2809_0_0j6
  · exact n2809_0_0j7
  · exact n2809_0_0j8
  · exact n2809_0_0j9
  · exact n2809_0_0j10
private theorem n2810_0_0j0 : SpanFeatureComponent (atomOwner ⟨2810,by decide⟩) 124 (⟨10221,16384,by decide,by decide⟩ : ℚ) (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2810_0_0v (by simp) n2810_0_0t0
private theorem n2810_0_0j1 : SpanFeatureComponent (atomOwner ⟨2810,by decide⟩) 124 (⟨10221,16384,by decide,by decide⟩ : ℚ) (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2810_0_0v (by simp) n2810_0_0t1
private theorem n2810_0_0j2 : SpanFeatureComponent (atomOwner ⟨2810,by decide⟩) 124 (⟨10221,16384,by decide,by decide⟩ : ℚ) (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2810_0_0v (by simp) n2810_0_0t2
private theorem n2810_0_0j3 : SpanFeatureComponent (atomOwner ⟨2810,by decide⟩) 124 (⟨10221,16384,by decide,by decide⟩ : ℚ) (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2810_0_0v (by simp) n2810_0_0t3
private theorem n2810_0_0j5 : SpanFeatureComponent (atomOwner ⟨2810,by decide⟩) 124 (⟨10221,16384,by decide,by decide⟩ : ℚ) (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2810_0_0v (by simp) n2810_0_0t5
private theorem n2810_0_0j6 : SpanFeatureComponent (atomOwner ⟨2810,by decide⟩) 124 (⟨10221,16384,by decide,by decide⟩ : ℚ) (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2810_0_0v (fun _ => activeSpan124) n2810_0_0t6
private theorem n2810_0_0j7 : SpanFeatureComponent (atomOwner ⟨2810,by decide⟩) 124 (⟨10221,16384,by decide,by decide⟩ : ℚ) (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2810_0_0v (by simp) n2810_0_0t7
private theorem n2810_0_0j8 : SpanFeatureComponent (atomOwner ⟨2810,by decide⟩) 124 (⟨10221,16384,by decide,by decide⟩ : ℚ) (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2810_0_0v (by simp) n2810_0_0t8
private theorem n2810_0_0j9 : SpanFeatureComponent (atomOwner ⟨2810,by decide⟩) 124 (⟨10221,16384,by decide,by decide⟩ : ℚ) (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2810_0_0v (by simp) n2810_0_0t9
private theorem n2810_0_0j4 : SpanFeatureComponent (atomOwner ⟨2810,by decide⟩) 124 (⟨10221,16384,by decide,by decide⟩ : ℚ) (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2810_valid endpointValue2811_valid endpointPass2810_4
private theorem n2810_0_0j10 : SpanFeatureComponent (atomOwner ⟨2810,by decide⟩) 124 (⟨10221,16384,by decide,by decide⟩ : ℚ) (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2810_valid endpointValue2811_valid endpointPass2810_10
theorem atomReplay2810 : Numerics.SpanFeatureBounds (atomOwner ⟨2810,by decide⟩) (atomSpan ⟨2810,by decide⟩) (atomLeft ⟨2810,by decide⟩) (atomRight ⟨2810,by decide⟩) := by
  have hs : atomSpan ⟨2810,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2810,by decide⟩ = (⟨10221,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2810,by decide⟩ = (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2810_0_0j0
  · exact n2810_0_0j1
  · exact n2810_0_0j2
  · exact n2810_0_0j3
  · exact n2810_0_0j4
  · exact n2810_0_0j5
  · exact n2810_0_0j6
  · exact n2810_0_0j7
  · exact n2810_0_0j8
  · exact n2810_0_0j9
  · exact n2810_0_0j10
private theorem n2811_0_0j0 : SpanFeatureComponent (atomOwner ⟨2811,by decide⟩) 124 (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2811_0_0v (by simp) n2811_0_0t0
private theorem n2811_0_0j1 : SpanFeatureComponent (atomOwner ⟨2811,by decide⟩) 124 (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2811_0_0v (by simp) n2811_0_0t1
private theorem n2811_0_0j2 : SpanFeatureComponent (atomOwner ⟨2811,by decide⟩) 124 (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2811_0_0v (by simp) n2811_0_0t2
private theorem n2811_0_0j3 : SpanFeatureComponent (atomOwner ⟨2811,by decide⟩) 124 (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2811_0_0v (by simp) n2811_0_0t3
private theorem n2811_0_0j5 : SpanFeatureComponent (atomOwner ⟨2811,by decide⟩) 124 (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2811_0_0v (by simp) n2811_0_0t5
private theorem n2811_0_0j6 : SpanFeatureComponent (atomOwner ⟨2811,by decide⟩) 124 (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2811_0_0v (fun _ => activeSpan124) n2811_0_0t6
private theorem n2811_0_0j7 : SpanFeatureComponent (atomOwner ⟨2811,by decide⟩) 124 (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2811_0_0v (by simp) n2811_0_0t7
private theorem n2811_0_0j8 : SpanFeatureComponent (atomOwner ⟨2811,by decide⟩) 124 (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2811_0_0v (by simp) n2811_0_0t8
private theorem n2811_0_0j9 : SpanFeatureComponent (atomOwner ⟨2811,by decide⟩) 124 (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2811_0_0v (by simp) n2811_0_0t9
private theorem n2811_0_0j4 : SpanFeatureComponent (atomOwner ⟨2811,by decide⟩) 124 (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2811_valid endpointValue2812_valid endpointPass2811_4
private theorem n2811_0_0j10 : SpanFeatureComponent (atomOwner ⟨2811,by decide⟩) 124 (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2811_valid endpointValue2812_valid endpointPass2811_10
theorem atomReplay2811 : Numerics.SpanFeatureBounds (atomOwner ⟨2811,by decide⟩) (atomSpan ⟨2811,by decide⟩) (atomLeft ⟨2811,by decide⟩) (atomRight ⟨2811,by decide⟩) := by
  have hs : atomSpan ⟨2811,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2811,by decide⟩ = (⟨28259400527,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2811,by decide⟩ = (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2811_0_0j0
  · exact n2811_0_0j1
  · exact n2811_0_0j2
  · exact n2811_0_0j3
  · exact n2811_0_0j4
  · exact n2811_0_0j5
  · exact n2811_0_0j6
  · exact n2811_0_0j7
  · exact n2811_0_0j8
  · exact n2811_0_0j9
  · exact n2811_0_0j10
private theorem n2812_0_0j0 : SpanFeatureComponent (atomOwner ⟨2812,by decide⟩) 124 (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) (⟨209334499,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2812_0_0v (by simp) n2812_0_0t0
private theorem n2812_0_0j1 : SpanFeatureComponent (atomOwner ⟨2812,by decide⟩) 124 (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) (⟨209334499,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2812_0_0v (by simp) n2812_0_0t1
private theorem n2812_0_0j2 : SpanFeatureComponent (atomOwner ⟨2812,by decide⟩) 124 (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) (⟨209334499,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2812_0_0v (by simp) n2812_0_0t2
private theorem n2812_0_0j3 : SpanFeatureComponent (atomOwner ⟨2812,by decide⟩) 124 (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) (⟨209334499,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2812_0_0v (by simp) n2812_0_0t3
private theorem n2812_0_0j5 : SpanFeatureComponent (atomOwner ⟨2812,by decide⟩) 124 (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) (⟨209334499,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2812_0_0v (by simp) n2812_0_0t5
private theorem n2812_0_0j6 : SpanFeatureComponent (atomOwner ⟨2812,by decide⟩) 124 (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) (⟨209334499,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2812_0_0v (fun _ => activeSpan124) n2812_0_0t6
private theorem n2812_0_0j7 : SpanFeatureComponent (atomOwner ⟨2812,by decide⟩) 124 (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) (⟨209334499,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2812_0_0v (by simp) n2812_0_0t7
private theorem n2812_0_0j8 : SpanFeatureComponent (atomOwner ⟨2812,by decide⟩) 124 (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) (⟨209334499,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2812_0_0v (by simp) n2812_0_0t8
private theorem n2812_0_0j9 : SpanFeatureComponent (atomOwner ⟨2812,by decide⟩) 124 (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) (⟨209334499,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2812_0_0v (by simp) n2812_0_0t9
private theorem n2812_0_0j4 : SpanFeatureComponent (atomOwner ⟨2812,by decide⟩) 124 (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) (⟨209334499,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2812_valid endpointValue2813_valid endpointPass2812_4
private theorem n2812_0_0j10 : SpanFeatureComponent (atomOwner ⟨2812,by decide⟩) 124 (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) (⟨209334499,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2812_valid endpointValue2813_valid endpointPass2812_10
theorem atomReplay2812 : Numerics.SpanFeatureBounds (atomOwner ⟨2812,by decide⟩) (atomSpan ⟨2812,by decide⟩) (atomLeft ⟨2812,by decide⟩) (atomRight ⟨2812,by decide⟩) := by
  have hs : atomSpan ⟨2812,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2812,by decide⟩ = (⟨3532472423,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2812,by decide⟩ = (⟨209334499,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2812_0_0j0
  · exact n2812_0_0j1
  · exact n2812_0_0j2
  · exact n2812_0_0j3
  · exact n2812_0_0j4
  · exact n2812_0_0j5
  · exact n2812_0_0j6
  · exact n2812_0_0j7
  · exact n2812_0_0j8
  · exact n2812_0_0j9
  · exact n2812_0_0j10
private theorem n2813_0_0j0 : SpanFeatureComponent (atomOwner ⟨2813,by decide⟩) 124 (⟨209334499,335544320,by decide,by decide⟩ : ℚ) (⟨441570851,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2813_0_0v (by simp) n2813_0_0t0
private theorem n2813_0_0j1 : SpanFeatureComponent (atomOwner ⟨2813,by decide⟩) 124 (⟨209334499,335544320,by decide,by decide⟩ : ℚ) (⟨441570851,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2813_0_0v (by simp) n2813_0_0t1
private theorem n2813_0_0j2 : SpanFeatureComponent (atomOwner ⟨2813,by decide⟩) 124 (⟨209334499,335544320,by decide,by decide⟩ : ℚ) (⟨441570851,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2813_0_0v (by simp) n2813_0_0t2
private theorem n2813_0_0j3 : SpanFeatureComponent (atomOwner ⟨2813,by decide⟩) 124 (⟨209334499,335544320,by decide,by decide⟩ : ℚ) (⟨441570851,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2813_0_0v (by simp) n2813_0_0t3
private theorem n2813_0_0j5 : SpanFeatureComponent (atomOwner ⟨2813,by decide⟩) 124 (⟨209334499,335544320,by decide,by decide⟩ : ℚ) (⟨441570851,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2813_0_0v (by simp) n2813_0_0t5
private theorem n2813_0_0j6 : SpanFeatureComponent (atomOwner ⟨2813,by decide⟩) 124 (⟨209334499,335544320,by decide,by decide⟩ : ℚ) (⟨441570851,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2813_0_0v (fun _ => activeSpan124) n2813_0_0t6
private theorem n2813_0_0j7 : SpanFeatureComponent (atomOwner ⟨2813,by decide⟩) 124 (⟨209334499,335544320,by decide,by decide⟩ : ℚ) (⟨441570851,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2813_0_0v (by simp) n2813_0_0t7
private theorem n2813_0_0j8 : SpanFeatureComponent (atomOwner ⟨2813,by decide⟩) 124 (⟨209334499,335544320,by decide,by decide⟩ : ℚ) (⟨441570851,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2813_0_0v (by simp) n2813_0_0t8
private theorem n2813_0_0j9 : SpanFeatureComponent (atomOwner ⟨2813,by decide⟩) 124 (⟨209334499,335544320,by decide,by decide⟩ : ℚ) (⟨441570851,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2813_0_0v (by simp) n2813_0_0t9
private theorem n2813_0_0j4 : SpanFeatureComponent (atomOwner ⟨2813,by decide⟩) 124 (⟨209334499,335544320,by decide,by decide⟩ : ℚ) (⟨441570851,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2813_valid endpointValue2814_valid endpointPass2813_4
private theorem n2813_0_0j10 : SpanFeatureComponent (atomOwner ⟨2813,by decide⟩) 124 (⟨209334499,335544320,by decide,by decide⟩ : ℚ) (⟨441570851,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2813_valid endpointValue2814_valid endpointPass2813_10
theorem atomReplay2813 : Numerics.SpanFeatureBounds (atomOwner ⟨2813,by decide⟩) (atomSpan ⟨2813,by decide⟩) (atomLeft ⟨2813,by decide⟩) (atomRight ⟨2813,by decide⟩) := by
  have hs : atomSpan ⟨2813,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2813,by decide⟩ = (⟨209334499,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2813,by decide⟩ = (⟨441570851,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2813_0_0j0
  · exact n2813_0_0j1
  · exact n2813_0_0j2
  · exact n2813_0_0j3
  · exact n2813_0_0j4
  · exact n2813_0_0j5
  · exact n2813_0_0j6
  · exact n2813_0_0j7
  · exact n2813_0_0j8
  · exact n2813_0_0j9
  · exact n2813_0_0j10
private theorem n2814_0_0j0 : SpanFeatureComponent (atomOwner ⟨2814,by decide⟩) 124 (⟨441570851,707788800,by decide,by decide⟩ : ℚ) (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2814_0_0v (by simp) n2814_0_0t0
private theorem n2814_0_0j1 : SpanFeatureComponent (atomOwner ⟨2814,by decide⟩) 124 (⟨441570851,707788800,by decide,by decide⟩ : ℚ) (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2814_0_0v (by simp) n2814_0_0t1
private theorem n2814_0_0j2 : SpanFeatureComponent (atomOwner ⟨2814,by decide⟩) 124 (⟨441570851,707788800,by decide,by decide⟩ : ℚ) (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2814_0_0v (by simp) n2814_0_0t2
private theorem n2814_0_0j3 : SpanFeatureComponent (atomOwner ⟨2814,by decide⟩) 124 (⟨441570851,707788800,by decide,by decide⟩ : ℚ) (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2814_0_0v (by simp) n2814_0_0t3
private theorem n2814_0_0j5 : SpanFeatureComponent (atomOwner ⟨2814,by decide⟩) 124 (⟨441570851,707788800,by decide,by decide⟩ : ℚ) (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2814_0_0v (by simp) n2814_0_0t5
private theorem n2814_0_0j6 : SpanFeatureComponent (atomOwner ⟨2814,by decide⟩) 124 (⟨441570851,707788800,by decide,by decide⟩ : ℚ) (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2814_0_0v (fun _ => activeSpan124) n2814_0_0t6
private theorem n2814_0_0j7 : SpanFeatureComponent (atomOwner ⟨2814,by decide⟩) 124 (⟨441570851,707788800,by decide,by decide⟩ : ℚ) (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2814_0_0v (by simp) n2814_0_0t7
private theorem n2814_0_0j8 : SpanFeatureComponent (atomOwner ⟨2814,by decide⟩) 124 (⟨441570851,707788800,by decide,by decide⟩ : ℚ) (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2814_0_0v (by simp) n2814_0_0t8
private theorem n2814_0_0j9 : SpanFeatureComponent (atomOwner ⟨2814,by decide⟩) 124 (⟨441570851,707788800,by decide,by decide⟩ : ℚ) (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2814_0_0v (by simp) n2814_0_0t9
private theorem n2814_0_0j4 : SpanFeatureComponent (atomOwner ⟨2814,by decide⟩) 124 (⟨441570851,707788800,by decide,by decide⟩ : ℚ) (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2814_valid endpointValue2815_valid endpointPass2814_4
private theorem n2814_0_0j10 : SpanFeatureComponent (atomOwner ⟨2814,by decide⟩) 124 (⟨441570851,707788800,by decide,by decide⟩ : ℚ) (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2814_valid endpointValue2815_valid endpointPass2814_10
theorem atomReplay2814 : Numerics.SpanFeatureBounds (atomOwner ⟨2814,by decide⟩) (atomSpan ⟨2814,by decide⟩) (atomLeft ⟨2814,by decide⟩) (atomRight ⟨2814,by decide⟩) := by
  have hs : atomSpan ⟨2814,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2814,by decide⟩ = (⟨441570851,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2814,by decide⟩ = (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2814_0_0j0
  · exact n2814_0_0j1
  · exact n2814_0_0j2
  · exact n2814_0_0j3
  · exact n2814_0_0j4
  · exact n2814_0_0j5
  · exact n2814_0_0j6
  · exact n2814_0_0j7
  · exact n2814_0_0j8
  · exact n2814_0_0j9
  · exact n2814_0_0j10
private theorem n2815_0_0j0 : SpanFeatureComponent (atomOwner ⟨2815,by decide⟩) 124 (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) (⟨130839287,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2815_0_0v (by simp) n2815_0_0t0
private theorem n2815_0_0j1 : SpanFeatureComponent (atomOwner ⟨2815,by decide⟩) 124 (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) (⟨130839287,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2815_0_0v (by simp) n2815_0_0t1
private theorem n2815_0_0j2 : SpanFeatureComponent (atomOwner ⟨2815,by decide⟩) 124 (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) (⟨130839287,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2815_0_0v (by simp) n2815_0_0t2
private theorem n2815_0_0j3 : SpanFeatureComponent (atomOwner ⟨2815,by decide⟩) 124 (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) (⟨130839287,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2815_0_0v (by simp) n2815_0_0t3
private theorem n2815_0_0j5 : SpanFeatureComponent (atomOwner ⟨2815,by decide⟩) 124 (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) (⟨130839287,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2815_0_0v (by simp) n2815_0_0t5
private theorem n2815_0_0j6 : SpanFeatureComponent (atomOwner ⟨2815,by decide⟩) 124 (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) (⟨130839287,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2815_0_0v (fun _ => activeSpan124) n2815_0_0t6
private theorem n2815_0_0j7 : SpanFeatureComponent (atomOwner ⟨2815,by decide⟩) 124 (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) (⟨130839287,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2815_0_0v (by simp) n2815_0_0t7
private theorem n2815_0_0j8 : SpanFeatureComponent (atomOwner ⟨2815,by decide⟩) 124 (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) (⟨130839287,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2815_0_0v (by simp) n2815_0_0t8
private theorem n2815_0_0j9 : SpanFeatureComponent (atomOwner ⟨2815,by decide⟩) 124 (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) (⟨130839287,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2815_0_0v (by simp) n2815_0_0t9
private theorem n2815_0_0j4 : SpanFeatureComponent (atomOwner ⟨2815,by decide⟩) 124 (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) (⟨130839287,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2815_valid endpointValue2816_valid endpointPass2815_4
private theorem n2815_0_0j10 : SpanFeatureComponent (atomOwner ⟨2815,by decide⟩) 124 (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) (⟨130839287,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2815_valid endpointValue2816_valid endpointPass2815_10
theorem atomReplay2815 : Numerics.SpanFeatureBounds (atomOwner ⟨2815,by decide⟩) (atomSpan ⟨2815,by decide⟩) (atomLeft ⟨2815,by decide⟩) (atomRight ⟨2815,by decide⟩) := by
  have hs : atomSpan ⟨2815,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2815,by decide⟩ = (⟨1130436427,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2815,by decide⟩ = (⟨130839287,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2815_0_0j0
  · exact n2815_0_0j1
  · exact n2815_0_0j2
  · exact n2815_0_0j3
  · exact n2815_0_0j4
  · exact n2815_0_0j5
  · exact n2815_0_0j6
  · exact n2815_0_0j7
  · exact n2815_0_0j8
  · exact n2815_0_0j9
  · exact n2815_0_0j10

theorem replayPart87 : CoversIndices AtomReplayed 2784 2816 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2784 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2784
  · intro h
    exact atomReplay2785
  · intro h
    exact atomReplay2786
  · intro h
    exact atomReplay2787
  · intro h
    exact atomReplay2788
  · intro h
    exact atomReplay2789
  · intro h
    exact atomReplay2790
  · intro h
    exact atomReplay2791
  · intro h
    exact atomReplay2792
  · intro h
    exact atomReplay2793
  · intro h
    exact atomReplay2794
  · intro h
    exact atomReplay2795
  · intro h
    exact atomReplay2796
  · intro h
    exact atomReplay2797
  · intro h
    exact atomReplay2798
  · intro h
    exact atomReplay2799
  · intro h
    exact atomReplay2800
  · intro h
    exact atomReplay2801
  · intro h
    exact atomReplay2802
  · intro h
    exact atomReplay2803
  · intro h
    exact atomReplay2804
  · intro h
    exact atomReplay2805
  · intro h
    exact atomReplay2806
  · intro h
    exact atomReplay2807
  · intro h
    exact atomReplay2808
  · intro h
    exact atomReplay2809
  · intro h
    exact atomReplay2810
  · intro h
    exact atomReplay2811
  · intro h
    exact atomReplay2812
  · intro h
    exact atomReplay2813
  · intro h
    exact atomReplay2814
  · intro h
    exact atomReplay2815
end Frankl.CertificateFeature
