import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part318
import Frankl.CertificateFeatureReplay.Part316
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10176_0_0j0 : SpanFeatureComponent (atomOwner ⟨10176,by decide⟩) 136 (⟨17938639,26214400,by decide,by decide⟩ : ℚ) (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10176_0_0v (by simp) n10176_0_0t0
private theorem n10176_0_0j1 : SpanFeatureComponent (atomOwner ⟨10176,by decide⟩) 136 (⟨17938639,26214400,by decide,by decide⟩ : ℚ) (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10176_0_0v (by simp) n10176_0_0t1
private theorem n10176_0_0j2 : SpanFeatureComponent (atomOwner ⟨10176,by decide⟩) 136 (⟨17938639,26214400,by decide,by decide⟩ : ℚ) (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10176_0_0v (by simp) n10176_0_0t2
private theorem n10176_0_0j3 : SpanFeatureComponent (atomOwner ⟨10176,by decide⟩) 136 (⟨17938639,26214400,by decide,by decide⟩ : ℚ) (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10176_0_0v (by simp) n10176_0_0t3
private theorem n10176_0_0j5 : SpanFeatureComponent (atomOwner ⟨10176,by decide⟩) 136 (⟨17938639,26214400,by decide,by decide⟩ : ℚ) (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10176_0_0v (by simp) n10176_0_0t5
private theorem n10176_0_0j6 : SpanFeatureComponent (atomOwner ⟨10176,by decide⟩) 136 (⟨17938639,26214400,by decide,by decide⟩ : ℚ) (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10176_0_0v (fun _ => activeSpan136) n10176_0_0t6
private theorem n10176_0_0j7 : SpanFeatureComponent (atomOwner ⟨10176,by decide⟩) 136 (⟨17938639,26214400,by decide,by decide⟩ : ℚ) (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10176_0_0v (by simp) n10176_0_0t7
private theorem n10176_0_0j8 : SpanFeatureComponent (atomOwner ⟨10176,by decide⟩) 136 (⟨17938639,26214400,by decide,by decide⟩ : ℚ) (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10176_0_0v (by simp) n10176_0_0t8
private theorem n10176_0_0j9 : SpanFeatureComponent (atomOwner ⟨10176,by decide⟩) 136 (⟨17938639,26214400,by decide,by decide⟩ : ℚ) (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10176_0_0v (by simp) n10176_0_0t9
private theorem n10176_0_0j4 : SpanFeatureComponent (atomOwner ⟨10176,by decide⟩) 136 (⟨17938639,26214400,by decide,by decide⟩ : ℚ) (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10176_valid endpointValue10177_valid endpointPass10176_4
private theorem n10176_0_0j10 : SpanFeatureComponent (atomOwner ⟨10176,by decide⟩) 136 (⟨17938639,26214400,by decide,by decide⟩ : ℚ) (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10176_valid endpointValue10177_valid endpointPass10176_10
theorem atomReplay10176 : Numerics.SpanFeatureBounds (atomOwner ⟨10176,by decide⟩) (atomSpan ⟨10176,by decide⟩) (atomLeft ⟨10176,by decide⟩) (atomRight ⟨10176,by decide⟩) := by
  have hs : atomSpan ⟨10176,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10176,by decide⟩ = (⟨17938639,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10176,by decide⟩ = (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10176_0_0j0
  · exact n10176_0_0j1
  · exact n10176_0_0j2
  · exact n10176_0_0j3
  · exact n10176_0_0j4
  · exact n10176_0_0j5
  · exact n10176_0_0j6
  · exact n10176_0_0j7
  · exact n10176_0_0j8
  · exact n10176_0_0j9
  · exact n10176_0_0j10
private theorem n10177_0_0j0 : SpanFeatureComponent (atomOwner ⟨10177,by decide⟩) 136 (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10177_0_0v (by simp) n10177_0_0t0
private theorem n10177_0_0j1 : SpanFeatureComponent (atomOwner ⟨10177,by decide⟩) 136 (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10177_0_0v (by simp) n10177_0_0t1
private theorem n10177_0_0j2 : SpanFeatureComponent (atomOwner ⟨10177,by decide⟩) 136 (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10177_0_0v (by simp) n10177_0_0t2
private theorem n10177_0_0j3 : SpanFeatureComponent (atomOwner ⟨10177,by decide⟩) 136 (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10177_0_0v (by simp) n10177_0_0t3
private theorem n10177_0_0j5 : SpanFeatureComponent (atomOwner ⟨10177,by decide⟩) 136 (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10177_0_0v (by simp) n10177_0_0t5
private theorem n10177_0_0j6 : SpanFeatureComponent (atomOwner ⟨10177,by decide⟩) 136 (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10177_0_0v (fun _ => activeSpan136) n10177_0_0t6
private theorem n10177_0_0j7 : SpanFeatureComponent (atomOwner ⟨10177,by decide⟩) 136 (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10177_0_0v (by simp) n10177_0_0t7
private theorem n10177_0_0j8 : SpanFeatureComponent (atomOwner ⟨10177,by decide⟩) 136 (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10177_0_0v (by simp) n10177_0_0t8
private theorem n10177_0_0j9 : SpanFeatureComponent (atomOwner ⟨10177,by decide⟩) 136 (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10177_0_0v (by simp) n10177_0_0t9
private theorem n10177_0_0j4 : SpanFeatureComponent (atomOwner ⟨10177,by decide⟩) 136 (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10177_valid endpointValue10178_valid endpointPass10177_4
private theorem n10177_0_0j10 : SpanFeatureComponent (atomOwner ⟨10177,by decide⟩) 136 (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10177_valid endpointValue10178_valid endpointPass10177_10
theorem atomReplay10177 : Numerics.SpanFeatureBounds (atomOwner ⟨10177,by decide⟩) (atomSpan ⟨10177,by decide⟩) (atomLeft ⟨10177,by decide⟩) (atomRight ⟨10177,by decide⟩) := by
  have hs : atomSpan ⟨10177,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10177,by decide⟩ = (⟨30998285099,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10177,by decide⟩ = (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10177_0_0j0
  · exact n10177_0_0j1
  · exact n10177_0_0j2
  · exact n10177_0_0j3
  · exact n10177_0_0j4
  · exact n10177_0_0j5
  · exact n10177_0_0j6
  · exact n10177_0_0j7
  · exact n10177_0_0j8
  · exact n10177_0_0j9
  · exact n10177_0_0j10
private theorem n10178_0_0j0 : SpanFeatureComponent (atomOwner ⟨10178,by decide⟩) 136 (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10178_0_0v (by simp) n10178_0_0t0
private theorem n10178_0_0j1 : SpanFeatureComponent (atomOwner ⟨10178,by decide⟩) 136 (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10178_0_0v (by simp) n10178_0_0t1
private theorem n10178_0_0j2 : SpanFeatureComponent (atomOwner ⟨10178,by decide⟩) 136 (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10178_0_0v (by simp) n10178_0_0t2
private theorem n10178_0_0j3 : SpanFeatureComponent (atomOwner ⟨10178,by decide⟩) 136 (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10178_0_0v (by simp) n10178_0_0t3
private theorem n10178_0_0j5 : SpanFeatureComponent (atomOwner ⟨10178,by decide⟩) 136 (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10178_0_0v (by simp) n10178_0_0t5
private theorem n10178_0_0j6 : SpanFeatureComponent (atomOwner ⟨10178,by decide⟩) 136 (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10178_0_0v (fun _ => activeSpan136) n10178_0_0t6
private theorem n10178_0_0j7 : SpanFeatureComponent (atomOwner ⟨10178,by decide⟩) 136 (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10178_0_0v (by simp) n10178_0_0t7
private theorem n10178_0_0j8 : SpanFeatureComponent (atomOwner ⟨10178,by decide⟩) 136 (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10178_0_0v (by simp) n10178_0_0t8
private theorem n10178_0_0j9 : SpanFeatureComponent (atomOwner ⟨10178,by decide⟩) 136 (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10178_0_0v (by simp) n10178_0_0t9
private theorem n10178_0_0j4 : SpanFeatureComponent (atomOwner ⟨10178,by decide⟩) 136 (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10178_valid endpointValue10179_valid endpointPass10178_4
private theorem n10178_0_0j10 : SpanFeatureComponent (atomOwner ⟨10178,by decide⟩) 136 (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10178_valid endpointValue10179_valid endpointPass10178_10
theorem atomReplay10178 : Numerics.SpanFeatureBounds (atomOwner ⟨10178,by decide⟩) (atomSpan ⟨10178,by decide⟩) (atomLeft ⟨10178,by decide⟩) (atomRight ⟨10178,by decide⟩) := by
  have hs : atomSpan ⟨10178,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10178,by decide⟩ = (⟨3874825097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10178,by decide⟩ = (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10178_0_0j0
  · exact n10178_0_0j1
  · exact n10178_0_0j2
  · exact n10178_0_0j3
  · exact n10178_0_0j4
  · exact n10178_0_0j5
  · exact n10178_0_0j6
  · exact n10178_0_0j7
  · exact n10178_0_0j8
  · exact n10178_0_0j9
  · exact n10178_0_0j10
private theorem n10179_0_0j0 : SpanFeatureComponent (atomOwner ⟨10179,by decide⟩) 136 (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) (⟨7568171,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10179_0_0v (by simp) n10179_0_0t0
private theorem n10179_0_0j1 : SpanFeatureComponent (atomOwner ⟨10179,by decide⟩) 136 (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) (⟨7568171,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10179_0_0v (by simp) n10179_0_0t1
private theorem n10179_0_0j2 : SpanFeatureComponent (atomOwner ⟨10179,by decide⟩) 136 (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) (⟨7568171,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10179_0_0v (by simp) n10179_0_0t2
private theorem n10179_0_0j3 : SpanFeatureComponent (atomOwner ⟨10179,by decide⟩) 136 (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) (⟨7568171,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10179_0_0v (by simp) n10179_0_0t3
private theorem n10179_0_0j5 : SpanFeatureComponent (atomOwner ⟨10179,by decide⟩) 136 (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) (⟨7568171,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10179_0_0v (by simp) n10179_0_0t5
private theorem n10179_0_0j6 : SpanFeatureComponent (atomOwner ⟨10179,by decide⟩) 136 (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) (⟨7568171,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10179_0_0v (fun _ => activeSpan136) n10179_0_0t6
private theorem n10179_0_0j7 : SpanFeatureComponent (atomOwner ⟨10179,by decide⟩) 136 (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) (⟨7568171,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10179_0_0v (by simp) n10179_0_0t7
private theorem n10179_0_0j8 : SpanFeatureComponent (atomOwner ⟨10179,by decide⟩) 136 (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) (⟨7568171,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10179_0_0v (by simp) n10179_0_0t8
private theorem n10179_0_0j9 : SpanFeatureComponent (atomOwner ⟨10179,by decide⟩) 136 (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) (⟨7568171,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10179_0_0v (by simp) n10179_0_0t9
private theorem n10179_0_0j4 : SpanFeatureComponent (atomOwner ⟨10179,by decide⟩) 136 (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) (⟨7568171,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10179_valid endpointValue10180_valid endpointPass10179_4
private theorem n10179_0_0j10 : SpanFeatureComponent (atomOwner ⟨10179,by decide⟩) 136 (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) (⟨7568171,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10179_valid endpointValue10180_valid endpointPass10179_10
theorem atomReplay10179 : Numerics.SpanFeatureBounds (atomOwner ⟨10179,by decide⟩) (atomSpan ⟨10179,by decide⟩) (atomLeft ⟨10179,by decide⟩) (atomRight ⟨10179,by decide⟩) := by
  have hs : atomSpan ⟨10179,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10179,by decide⟩ = (⟨1148107971,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10179,by decide⟩ = (⟨7568171,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10179_0_0j0
  · exact n10179_0_0j1
  · exact n10179_0_0j2
  · exact n10179_0_0j3
  · exact n10179_0_0j4
  · exact n10179_0_0j5
  · exact n10179_0_0j6
  · exact n10179_0_0j7
  · exact n10179_0_0j8
  · exact n10179_0_0j9
  · exact n10179_0_0j10
private theorem n10180_0_0j0 : SpanFeatureComponent (atomOwner ⟨10180,by decide⟩) 136 (⟨7568171,11059200,by decide,by decide⟩ : ℚ) (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10180_0_0v (by simp) n10180_0_0t0
private theorem n10180_0_0j1 : SpanFeatureComponent (atomOwner ⟨10180,by decide⟩) 136 (⟨7568171,11059200,by decide,by decide⟩ : ℚ) (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10180_0_0v (by simp) n10180_0_0t1
private theorem n10180_0_0j2 : SpanFeatureComponent (atomOwner ⟨10180,by decide⟩) 136 (⟨7568171,11059200,by decide,by decide⟩ : ℚ) (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10180_0_0v (by simp) n10180_0_0t2
private theorem n10180_0_0j3 : SpanFeatureComponent (atomOwner ⟨10180,by decide⟩) 136 (⟨7568171,11059200,by decide,by decide⟩ : ℚ) (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10180_0_0v (by simp) n10180_0_0t3
private theorem n10180_0_0j5 : SpanFeatureComponent (atomOwner ⟨10180,by decide⟩) 136 (⟨7568171,11059200,by decide,by decide⟩ : ℚ) (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10180_0_0v (by simp) n10180_0_0t5
private theorem n10180_0_0j6 : SpanFeatureComponent (atomOwner ⟨10180,by decide⟩) 136 (⟨7568171,11059200,by decide,by decide⟩ : ℚ) (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10180_0_0v (fun _ => activeSpan136) n10180_0_0t6
private theorem n10180_0_0j7 : SpanFeatureComponent (atomOwner ⟨10180,by decide⟩) 136 (⟨7568171,11059200,by decide,by decide⟩ : ℚ) (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10180_0_0v (by simp) n10180_0_0t7
private theorem n10180_0_0j8 : SpanFeatureComponent (atomOwner ⟨10180,by decide⟩) 136 (⟨7568171,11059200,by decide,by decide⟩ : ℚ) (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10180_0_0v (by simp) n10180_0_0t8
private theorem n10180_0_0j9 : SpanFeatureComponent (atomOwner ⟨10180,by decide⟩) 136 (⟨7568171,11059200,by decide,by decide⟩ : ℚ) (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10180_0_0v (by simp) n10180_0_0t9
private theorem n10180_0_0j4 : SpanFeatureComponent (atomOwner ⟨10180,by decide⟩) 136 (⟨7568171,11059200,by decide,by decide⟩ : ℚ) (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10180_valid endpointValue10181_valid endpointPass10180_4
private theorem n10180_0_0j10 : SpanFeatureComponent (atomOwner ⟨10180,by decide⟩) 136 (⟨7568171,11059200,by decide,by decide⟩ : ℚ) (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10180_valid endpointValue10181_valid endpointPass10180_10
theorem atomReplay10180 : Numerics.SpanFeatureBounds (atomOwner ⟨10180,by decide⟩) (atomSpan ⟨10180,by decide⟩) (atomLeft ⟨10180,by decide⟩) (atomRight ⟨10180,by decide⟩) := by
  have hs : atomSpan ⟨10180,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10180,by decide⟩ = (⟨7568171,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10180,by decide⟩ = (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10180_0_0j0
  · exact n10180_0_0j1
  · exact n10180_0_0j2
  · exact n10180_0_0j3
  · exact n10180_0_0j4
  · exact n10180_0_0j5
  · exact n10180_0_0j6
  · exact n10180_0_0j7
  · exact n10180_0_0j8
  · exact n10180_0_0j9
  · exact n10180_0_0j10
private theorem n10181_0_0j0 : SpanFeatureComponent (atomOwner ⟨10181,by decide⟩) 136 (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) (⟨143517829,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10181_0_0v (by simp) n10181_0_0t0
private theorem n10181_0_0j1 : SpanFeatureComponent (atomOwner ⟨10181,by decide⟩) 136 (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) (⟨143517829,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10181_0_0v (by simp) n10181_0_0t1
private theorem n10181_0_0j2 : SpanFeatureComponent (atomOwner ⟨10181,by decide⟩) 136 (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) (⟨143517829,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10181_0_0v (by simp) n10181_0_0t2
private theorem n10181_0_0j3 : SpanFeatureComponent (atomOwner ⟨10181,by decide⟩) 136 (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) (⟨143517829,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10181_0_0v (by simp) n10181_0_0t3
private theorem n10181_0_0j5 : SpanFeatureComponent (atomOwner ⟨10181,by decide⟩) 136 (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) (⟨143517829,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10181_0_0v (by simp) n10181_0_0t5
private theorem n10181_0_0j6 : SpanFeatureComponent (atomOwner ⟨10181,by decide⟩) 136 (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) (⟨143517829,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10181_0_0v (fun _ => activeSpan136) n10181_0_0t6
private theorem n10181_0_0j7 : SpanFeatureComponent (atomOwner ⟨10181,by decide⟩) 136 (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) (⟨143517829,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10181_0_0v (by simp) n10181_0_0t7
private theorem n10181_0_0j8 : SpanFeatureComponent (atomOwner ⟨10181,by decide⟩) 136 (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) (⟨143517829,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10181_0_0v (by simp) n10181_0_0t8
private theorem n10181_0_0j9 : SpanFeatureComponent (atomOwner ⟨10181,by decide⟩) 136 (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) (⟨143517829,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10181_0_0v (by simp) n10181_0_0t9
private theorem n10181_0_0j4 : SpanFeatureComponent (atomOwner ⟨10181,by decide⟩) 136 (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) (⟨143517829,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10181_valid endpointValue10182_valid endpointPass10181_4
private theorem n10181_0_0j10 : SpanFeatureComponent (atomOwner ⟨10181,by decide⟩) 136 (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) (⟨143517829,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10181_valid endpointValue10182_valid endpointPass10181_10
theorem atomReplay10181 : Numerics.SpanFeatureBounds (atomOwner ⟨10181,by decide⟩) (atomSpan ⟨10181,by decide⟩) (atomLeft ⟨10181,by decide⟩) (atomRight ⟨10181,by decide⟩) := by
  have hs : atomSpan ⟨10181,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10181,by decide⟩ = (⟨30999540367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10181,by decide⟩ = (⟨143517829,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10181_0_0j0
  · exact n10181_0_0j1
  · exact n10181_0_0j2
  · exact n10181_0_0j3
  · exact n10181_0_0j4
  · exact n10181_0_0j5
  · exact n10181_0_0j6
  · exact n10181_0_0j7
  · exact n10181_0_0j8
  · exact n10181_0_0j9
  · exact n10181_0_0j10
private theorem n10182_0_0j0 : SpanFeatureComponent (atomOwner ⟨10182,by decide⟩) 136 (⟨143517829,209715200,by decide,by decide⟩ : ℚ) (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10182_0_0v (by simp) n10182_0_0t0
private theorem n10182_0_0j1 : SpanFeatureComponent (atomOwner ⟨10182,by decide⟩) 136 (⟨143517829,209715200,by decide,by decide⟩ : ℚ) (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10182_0_0v (by simp) n10182_0_0t1
private theorem n10182_0_0j2 : SpanFeatureComponent (atomOwner ⟨10182,by decide⟩) 136 (⟨143517829,209715200,by decide,by decide⟩ : ℚ) (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10182_0_0v (by simp) n10182_0_0t2
private theorem n10182_0_0j3 : SpanFeatureComponent (atomOwner ⟨10182,by decide⟩) 136 (⟨143517829,209715200,by decide,by decide⟩ : ℚ) (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10182_0_0v (by simp) n10182_0_0t3
private theorem n10182_0_0j5 : SpanFeatureComponent (atomOwner ⟨10182,by decide⟩) 136 (⟨143517829,209715200,by decide,by decide⟩ : ℚ) (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10182_0_0v (by simp) n10182_0_0t5
private theorem n10182_0_0j6 : SpanFeatureComponent (atomOwner ⟨10182,by decide⟩) 136 (⟨143517829,209715200,by decide,by decide⟩ : ℚ) (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10182_0_0v (fun _ => activeSpan136) n10182_0_0t6
private theorem n10182_0_0j7 : SpanFeatureComponent (atomOwner ⟨10182,by decide⟩) 136 (⟨143517829,209715200,by decide,by decide⟩ : ℚ) (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10182_0_0v (by simp) n10182_0_0t7
private theorem n10182_0_0j8 : SpanFeatureComponent (atomOwner ⟨10182,by decide⟩) 136 (⟨143517829,209715200,by decide,by decide⟩ : ℚ) (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10182_0_0v (by simp) n10182_0_0t8
private theorem n10182_0_0j9 : SpanFeatureComponent (atomOwner ⟨10182,by decide⟩) 136 (⟨143517829,209715200,by decide,by decide⟩ : ℚ) (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10182_0_0v (by simp) n10182_0_0t9
private theorem n10182_0_0j4 : SpanFeatureComponent (atomOwner ⟨10182,by decide⟩) 136 (⟨143517829,209715200,by decide,by decide⟩ : ℚ) (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10182_valid endpointValue10183_valid endpointPass10182_4
private theorem n10182_0_0j10 : SpanFeatureComponent (atomOwner ⟨10182,by decide⟩) 136 (⟨143517829,209715200,by decide,by decide⟩ : ℚ) (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10182_valid endpointValue10183_valid endpointPass10182_10
theorem atomReplay10182 : Numerics.SpanFeatureBounds (atomOwner ⟨10182,by decide⟩) (atomSpan ⟨10182,by decide⟩) (atomLeft ⟨10182,by decide⟩) (atomRight ⟨10182,by decide⟩) := by
  have hs : atomSpan ⟨10182,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10182,by decide⟩ = (⟨143517829,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10182,by decide⟩ = (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10182_0_0j0
  · exact n10182_0_0j1
  · exact n10182_0_0j2
  · exact n10182_0_0j3
  · exact n10182_0_0j4
  · exact n10182_0_0j5
  · exact n10182_0_0j6
  · exact n10182_0_0j7
  · exact n10182_0_0j8
  · exact n10182_0_0j9
  · exact n10182_0_0j10
private theorem n10183_0_0j0 : SpanFeatureComponent (atomOwner ⟨10183,by decide⟩) 136 (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) (⟨484382323,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10183_0_0v (by simp) n10183_0_0t0
private theorem n10183_0_0j1 : SpanFeatureComponent (atomOwner ⟨10183,by decide⟩) 136 (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) (⟨484382323,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10183_0_0v (by simp) n10183_0_0t1
private theorem n10183_0_0j2 : SpanFeatureComponent (atomOwner ⟨10183,by decide⟩) 136 (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) (⟨484382323,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10183_0_0v (by simp) n10183_0_0t2
private theorem n10183_0_0j3 : SpanFeatureComponent (atomOwner ⟨10183,by decide⟩) 136 (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) (⟨484382323,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10183_0_0v (by simp) n10183_0_0t3
private theorem n10183_0_0j5 : SpanFeatureComponent (atomOwner ⟨10183,by decide⟩) 136 (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) (⟨484382323,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10183_0_0v (by simp) n10183_0_0t5
private theorem n10183_0_0j6 : SpanFeatureComponent (atomOwner ⟨10183,by decide⟩) 136 (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) (⟨484382323,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10183_0_0v (fun _ => activeSpan136) n10183_0_0t6
private theorem n10183_0_0j7 : SpanFeatureComponent (atomOwner ⟨10183,by decide⟩) 136 (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) (⟨484382323,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10183_0_0v (by simp) n10183_0_0t7
private theorem n10183_0_0j8 : SpanFeatureComponent (atomOwner ⟨10183,by decide⟩) 136 (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) (⟨484382323,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10183_0_0v (by simp) n10183_0_0t8
private theorem n10183_0_0j9 : SpanFeatureComponent (atomOwner ⟨10183,by decide⟩) 136 (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) (⟨484382323,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10183_0_0v (by simp) n10183_0_0t9
private theorem n10183_0_0j4 : SpanFeatureComponent (atomOwner ⟨10183,by decide⟩) 136 (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) (⟨484382323,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10183_valid endpointValue10184_valid endpointPass10183_4
private theorem n10183_0_0j10 : SpanFeatureComponent (atomOwner ⟨10183,by decide⟩) 136 (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) (⟨484382323,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10183_valid endpointValue10184_valid endpointPass10183_10
theorem atomReplay10183 : Numerics.SpanFeatureBounds (atomOwner ⟨10183,by decide⟩) (atomSpan ⟨10183,by decide⟩) (atomLeft ⟨10183,by decide⟩) (atomRight ⟨10183,by decide⟩) := by
  have hs : atomSpan ⟨10183,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10183,by decide⟩ = (⟨31000160501,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10183,by decide⟩ = (⟨484382323,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10183_0_0j0
  · exact n10183_0_0j1
  · exact n10183_0_0j2
  · exact n10183_0_0j3
  · exact n10183_0_0j4
  · exact n10183_0_0j5
  · exact n10183_0_0j6
  · exact n10183_0_0j7
  · exact n10183_0_0j8
  · exact n10183_0_0j9
  · exact n10183_0_0j10
private theorem n10184_0_0j0 : SpanFeatureComponent (atomOwner ⟨10184,by decide⟩) 136 (⟨484382323,707788800,by decide,by decide⟩ : ℚ) (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10184_0_0v (by simp) n10184_0_0t0
private theorem n10184_0_0j1 : SpanFeatureComponent (atomOwner ⟨10184,by decide⟩) 136 (⟨484382323,707788800,by decide,by decide⟩ : ℚ) (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10184_0_0v (by simp) n10184_0_0t1
private theorem n10184_0_0j2 : SpanFeatureComponent (atomOwner ⟨10184,by decide⟩) 136 (⟨484382323,707788800,by decide,by decide⟩ : ℚ) (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10184_0_0v (by simp) n10184_0_0t2
private theorem n10184_0_0j3 : SpanFeatureComponent (atomOwner ⟨10184,by decide⟩) 136 (⟨484382323,707788800,by decide,by decide⟩ : ℚ) (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10184_0_0v (by simp) n10184_0_0t3
private theorem n10184_0_0j5 : SpanFeatureComponent (atomOwner ⟨10184,by decide⟩) 136 (⟨484382323,707788800,by decide,by decide⟩ : ℚ) (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10184_0_0v (by simp) n10184_0_0t5
private theorem n10184_0_0j6 : SpanFeatureComponent (atomOwner ⟨10184,by decide⟩) 136 (⟨484382323,707788800,by decide,by decide⟩ : ℚ) (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10184_0_0v (fun _ => activeSpan136) n10184_0_0t6
private theorem n10184_0_0j7 : SpanFeatureComponent (atomOwner ⟨10184,by decide⟩) 136 (⟨484382323,707788800,by decide,by decide⟩ : ℚ) (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10184_0_0v (by simp) n10184_0_0t7
private theorem n10184_0_0j8 : SpanFeatureComponent (atomOwner ⟨10184,by decide⟩) 136 (⟨484382323,707788800,by decide,by decide⟩ : ℚ) (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10184_0_0v (by simp) n10184_0_0t8
private theorem n10184_0_0j9 : SpanFeatureComponent (atomOwner ⟨10184,by decide⟩) 136 (⟨484382323,707788800,by decide,by decide⟩ : ℚ) (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10184_0_0v (by simp) n10184_0_0t9
private theorem n10184_0_0j4 : SpanFeatureComponent (atomOwner ⟨10184,by decide⟩) 136 (⟨484382323,707788800,by decide,by decide⟩ : ℚ) (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10184_valid endpointValue10185_valid endpointPass10184_4
private theorem n10184_0_0j10 : SpanFeatureComponent (atomOwner ⟨10184,by decide⟩) 136 (⟨484382323,707788800,by decide,by decide⟩ : ℚ) (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10184_valid endpointValue10185_valid endpointPass10184_10
theorem atomReplay10184 : Numerics.SpanFeatureBounds (atomOwner ⟨10184,by decide⟩) (atomSpan ⟨10184,by decide⟩) (atomLeft ⟨10184,by decide⟩) (atomRight ⟨10184,by decide⟩) := by
  have hs : atomSpan ⟨10184,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10184,by decide⟩ = (⟨484382323,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10184,by decide⟩ = (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10184_0_0j0
  · exact n10184_0_0j1
  · exact n10184_0_0j2
  · exact n10184_0_0j3
  · exact n10184_0_0j4
  · exact n10184_0_0j5
  · exact n10184_0_0j6
  · exact n10184_0_0j7
  · exact n10184_0_0j8
  · exact n10184_0_0j9
  · exact n10184_0_0j10
private theorem n10185_0_0j0 : SpanFeatureComponent (atomOwner ⟨10185,by decide⟩) 136 (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10185_0_0v (by simp) n10185_0_0t0
private theorem n10185_0_0j1 : SpanFeatureComponent (atomOwner ⟨10185,by decide⟩) 136 (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10185_0_0v (by simp) n10185_0_0t1
private theorem n10185_0_0j2 : SpanFeatureComponent (atomOwner ⟨10185,by decide⟩) 136 (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10185_0_0v (by simp) n10185_0_0t2
private theorem n10185_0_0j3 : SpanFeatureComponent (atomOwner ⟨10185,by decide⟩) 136 (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10185_0_0v (by simp) n10185_0_0t3
private theorem n10185_0_0j5 : SpanFeatureComponent (atomOwner ⟨10185,by decide⟩) 136 (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10185_0_0v (by simp) n10185_0_0t5
private theorem n10185_0_0j6 : SpanFeatureComponent (atomOwner ⟨10185,by decide⟩) 136 (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10185_0_0v (fun _ => activeSpan136) n10185_0_0t6
private theorem n10185_0_0j7 : SpanFeatureComponent (atomOwner ⟨10185,by decide⟩) 136 (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10185_0_0v (by simp) n10185_0_0t7
private theorem n10185_0_0j8 : SpanFeatureComponent (atomOwner ⟨10185,by decide⟩) 136 (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10185_0_0v (by simp) n10185_0_0t8
private theorem n10185_0_0j9 : SpanFeatureComponent (atomOwner ⟨10185,by decide⟩) 136 (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10185_0_0v (by simp) n10185_0_0t9
private theorem n10185_0_0j4 : SpanFeatureComponent (atomOwner ⟨10185,by decide⟩) 136 (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10185_valid endpointValue10186_valid endpointPass10185_4
private theorem n10185_0_0j10 : SpanFeatureComponent (atomOwner ⟨10185,by decide⟩) 136 (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10185_valid endpointValue10186_valid endpointPass10185_10
theorem atomReplay10185 : Numerics.SpanFeatureBounds (atomOwner ⟨10185,by decide⟩) (atomSpan ⟨10185,by decide⟩) (atomLeft ⟨10185,by decide⟩) (atomRight ⟨10185,by decide⟩) := by
  have hs : atomSpan ⟨10185,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10185,by decide⟩ = (⟨1148176873,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10185,by decide⟩ = (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10185_0_0j0
  · exact n10185_0_0j1
  · exact n10185_0_0j2
  · exact n10185_0_0j3
  · exact n10185_0_0j4
  · exact n10185_0_0j5
  · exact n10185_0_0j6
  · exact n10185_0_0j7
  · exact n10185_0_0j8
  · exact n10185_0_0j9
  · exact n10185_0_0j10
private theorem n10186_0_0j0 : SpanFeatureComponent (atomOwner ⟨10186,by decide⟩) 136 (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10186_0_0v (by simp) n10186_0_0t0
private theorem n10186_0_0j1 : SpanFeatureComponent (atomOwner ⟨10186,by decide⟩) 136 (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10186_0_0v (by simp) n10186_0_0t1
private theorem n10186_0_0j2 : SpanFeatureComponent (atomOwner ⟨10186,by decide⟩) 136 (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10186_0_0v (by simp) n10186_0_0t2
private theorem n10186_0_0j3 : SpanFeatureComponent (atomOwner ⟨10186,by decide⟩) 136 (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10186_0_0v (by simp) n10186_0_0t3
private theorem n10186_0_0j5 : SpanFeatureComponent (atomOwner ⟨10186,by decide⟩) 136 (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10186_0_0v (by simp) n10186_0_0t5
private theorem n10186_0_0j6 : SpanFeatureComponent (atomOwner ⟨10186,by decide⟩) 136 (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10186_0_0v (fun _ => activeSpan136) n10186_0_0t6
private theorem n10186_0_0j7 : SpanFeatureComponent (atomOwner ⟨10186,by decide⟩) 136 (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10186_0_0v (by simp) n10186_0_0t7
private theorem n10186_0_0j8 : SpanFeatureComponent (atomOwner ⟨10186,by decide⟩) 136 (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10186_0_0v (by simp) n10186_0_0t8
private theorem n10186_0_0j9 : SpanFeatureComponent (atomOwner ⟨10186,by decide⟩) 136 (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10186_0_0v (by simp) n10186_0_0t9
private theorem n10186_0_0j4 : SpanFeatureComponent (atomOwner ⟨10186,by decide⟩) 136 (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10186_valid endpointValue10187_valid endpointPass10186_4
private theorem n10186_0_0j10 : SpanFeatureComponent (atomOwner ⟨10186,by decide⟩) 136 (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10186_valid endpointValue10187_valid endpointPass10186_10
theorem atomReplay10186 : Numerics.SpanFeatureBounds (atomOwner ⟨10186,by decide⟩) (atomSpan ⟨10186,by decide⟩) (atomLeft ⟨10186,by decide⟩) (atomRight ⟨10186,by decide⟩) := by
  have hs : atomSpan ⟨10186,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10186,by decide⟩ = (⟨3875135149,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10186,by decide⟩ = (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10186_0_0j0
  · exact n10186_0_0j1
  · exact n10186_0_0j2
  · exact n10186_0_0j3
  · exact n10186_0_0j4
  · exact n10186_0_0j5
  · exact n10186_0_0j6
  · exact n10186_0_0j7
  · exact n10186_0_0j8
  · exact n10186_0_0j9
  · exact n10186_0_0j10
private theorem n10187_0_0j0 : SpanFeatureComponent (atomOwner ⟨10187,by decide⟩) 136 (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) (⟨2242599,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10187_0_0v (by simp) n10187_0_0t0
private theorem n10187_0_0j1 : SpanFeatureComponent (atomOwner ⟨10187,by decide⟩) 136 (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) (⟨2242599,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10187_0_0v (by simp) n10187_0_0t1
private theorem n10187_0_0j2 : SpanFeatureComponent (atomOwner ⟨10187,by decide⟩) 136 (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) (⟨2242599,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10187_0_0v (by simp) n10187_0_0t2
private theorem n10187_0_0j3 : SpanFeatureComponent (atomOwner ⟨10187,by decide⟩) 136 (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) (⟨2242599,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10187_0_0v (by simp) n10187_0_0t3
private theorem n10187_0_0j5 : SpanFeatureComponent (atomOwner ⟨10187,by decide⟩) 136 (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) (⟨2242599,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10187_0_0v (by simp) n10187_0_0t5
private theorem n10187_0_0j6 : SpanFeatureComponent (atomOwner ⟨10187,by decide⟩) 136 (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) (⟨2242599,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10187_0_0v (fun _ => activeSpan136) n10187_0_0t6
private theorem n10187_0_0j7 : SpanFeatureComponent (atomOwner ⟨10187,by decide⟩) 136 (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) (⟨2242599,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10187_0_0v (by simp) n10187_0_0t7
private theorem n10187_0_0j8 : SpanFeatureComponent (atomOwner ⟨10187,by decide⟩) 136 (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) (⟨2242599,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10187_0_0v (by simp) n10187_0_0t8
private theorem n10187_0_0j9 : SpanFeatureComponent (atomOwner ⟨10187,by decide⟩) 136 (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) (⟨2242599,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10187_0_0v (by simp) n10187_0_0t9
private theorem n10187_0_0j4 : SpanFeatureComponent (atomOwner ⟨10187,by decide⟩) 136 (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) (⟨2242599,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10187_valid endpointValue10188_valid endpointPass10187_4
private theorem n10187_0_0j10 : SpanFeatureComponent (atomOwner ⟨10187,by decide⟩) 136 (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) (⟨2242599,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10187_valid endpointValue10188_valid endpointPass10187_10
theorem atomReplay10187 : Numerics.SpanFeatureBounds (atomOwner ⟨10187,by decide⟩) (atomSpan ⟨10187,by decide⟩) (atomLeft ⟨10187,by decide⟩) (atomRight ⟨10187,by decide⟩) := by
  have hs : atomSpan ⟨10187,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10187,by decide⟩ = (⟨31001385529,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10187,by decide⟩ = (⟨2242599,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10187_0_0j0
  · exact n10187_0_0j1
  · exact n10187_0_0j2
  · exact n10187_0_0j3
  · exact n10187_0_0j4
  · exact n10187_0_0j5
  · exact n10187_0_0j6
  · exact n10187_0_0j7
  · exact n10187_0_0j8
  · exact n10187_0_0j9
  · exact n10187_0_0j10
private theorem n10188_0_0j0 : SpanFeatureComponent (atomOwner ⟨10188,by decide⟩) 136 (⟨2242599,3276800,by decide,by decide⟩ : ℚ) (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10188_0_0v (by simp) n10188_0_0t0
private theorem n10188_0_0j1 : SpanFeatureComponent (atomOwner ⟨10188,by decide⟩) 136 (⟨2242599,3276800,by decide,by decide⟩ : ℚ) (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10188_0_0v (by simp) n10188_0_0t1
private theorem n10188_0_0j2 : SpanFeatureComponent (atomOwner ⟨10188,by decide⟩) 136 (⟨2242599,3276800,by decide,by decide⟩ : ℚ) (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10188_0_0v (by simp) n10188_0_0t2
private theorem n10188_0_0j3 : SpanFeatureComponent (atomOwner ⟨10188,by decide⟩) 136 (⟨2242599,3276800,by decide,by decide⟩ : ℚ) (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10188_0_0v (by simp) n10188_0_0t3
private theorem n10188_0_0j5 : SpanFeatureComponent (atomOwner ⟨10188,by decide⟩) 136 (⟨2242599,3276800,by decide,by decide⟩ : ℚ) (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10188_0_0v (by simp) n10188_0_0t5
private theorem n10188_0_0j6 : SpanFeatureComponent (atomOwner ⟨10188,by decide⟩) 136 (⟨2242599,3276800,by decide,by decide⟩ : ℚ) (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10188_0_0v (fun _ => activeSpan136) n10188_0_0t6
private theorem n10188_0_0j7 : SpanFeatureComponent (atomOwner ⟨10188,by decide⟩) 136 (⟨2242599,3276800,by decide,by decide⟩ : ℚ) (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10188_0_0v (by simp) n10188_0_0t7
private theorem n10188_0_0j8 : SpanFeatureComponent (atomOwner ⟨10188,by decide⟩) 136 (⟨2242599,3276800,by decide,by decide⟩ : ℚ) (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10188_0_0v (by simp) n10188_0_0t8
private theorem n10188_0_0j9 : SpanFeatureComponent (atomOwner ⟨10188,by decide⟩) 136 (⟨2242599,3276800,by decide,by decide⟩ : ℚ) (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10188_0_0v (by simp) n10188_0_0t9
private theorem n10188_0_0j4 : SpanFeatureComponent (atomOwner ⟨10188,by decide⟩) 136 (⟨2242599,3276800,by decide,by decide⟩ : ℚ) (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10188_valid endpointValue10189_valid endpointPass10188_4
private theorem n10188_0_0j10 : SpanFeatureComponent (atomOwner ⟨10188,by decide⟩) 136 (⟨2242599,3276800,by decide,by decide⟩ : ℚ) (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10188_valid endpointValue10189_valid endpointPass10188_10
theorem atomReplay10188 : Numerics.SpanFeatureBounds (atomOwner ⟨10188,by decide⟩) (atomSpan ⟨10188,by decide⟩) (atomLeft ⟨10188,by decide⟩) (atomRight ⟨10188,by decide⟩) := by
  have hs : atomSpan ⟨10188,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10188,by decide⟩ = (⟨2242599,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10188,by decide⟩ = (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10188_0_0j0
  · exact n10188_0_0j1
  · exact n10188_0_0j2
  · exact n10188_0_0j3
  · exact n10188_0_0j4
  · exact n10188_0_0j5
  · exact n10188_0_0j6
  · exact n10188_0_0j7
  · exact n10188_0_0j8
  · exact n10188_0_0j9
  · exact n10188_0_0j10
private theorem n10189_0_0j0 : SpanFeatureComponent (atomOwner ⟨10189,by decide⟩) 136 (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10189_0_0v (by simp) n10189_0_0t0
private theorem n10189_0_0j1 : SpanFeatureComponent (atomOwner ⟨10189,by decide⟩) 136 (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10189_0_0v (by simp) n10189_0_0t1
private theorem n10189_0_0j2 : SpanFeatureComponent (atomOwner ⟨10189,by decide⟩) 136 (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10189_0_0v (by simp) n10189_0_0t2
private theorem n10189_0_0j3 : SpanFeatureComponent (atomOwner ⟨10189,by decide⟩) 136 (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10189_0_0v (by simp) n10189_0_0t3
private theorem n10189_0_0j5 : SpanFeatureComponent (atomOwner ⟨10189,by decide⟩) 136 (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10189_0_0v (by simp) n10189_0_0t5
private theorem n10189_0_0j6 : SpanFeatureComponent (atomOwner ⟨10189,by decide⟩) 136 (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10189_0_0v (fun _ => activeSpan136) n10189_0_0t6
private theorem n10189_0_0j7 : SpanFeatureComponent (atomOwner ⟨10189,by decide⟩) 136 (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10189_0_0v (by simp) n10189_0_0t7
private theorem n10189_0_0j8 : SpanFeatureComponent (atomOwner ⟨10189,by decide⟩) 136 (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10189_0_0v (by simp) n10189_0_0t8
private theorem n10189_0_0j9 : SpanFeatureComponent (atomOwner ⟨10189,by decide⟩) 136 (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10189_0_0v (by simp) n10189_0_0t9
private theorem n10189_0_0j4 : SpanFeatureComponent (atomOwner ⟨10189,by decide⟩) 136 (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10189_valid endpointValue10190_valid endpointPass10189_4
private theorem n10189_0_0j10 : SpanFeatureComponent (atomOwner ⟨10189,by decide⟩) 136 (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10189_valid endpointValue10190_valid endpointPass10189_10
theorem atomReplay10189 : Numerics.SpanFeatureBounds (atomOwner ⟨10189,by decide⟩) (atomSpan ⟨10189,by decide⟩) (atomLeft ⟨10189,by decide⟩) (atomRight ⟨10189,by decide⟩) := by
  have hs : atomSpan ⟨10189,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10189,by decide⟩ = (⟨31001990327,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10189,by decide⟩ = (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10189_0_0j0
  · exact n10189_0_0j1
  · exact n10189_0_0j2
  · exact n10189_0_0j3
  · exact n10189_0_0j4
  · exact n10189_0_0j5
  · exact n10189_0_0j6
  · exact n10189_0_0j7
  · exact n10189_0_0j8
  · exact n10189_0_0j9
  · exact n10189_0_0j10
private theorem n10190_0_0j0 : SpanFeatureComponent (atomOwner ⟨10190,by decide⟩) 136 (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10190_0_0v (by simp) n10190_0_0t0
private theorem n10190_0_0j1 : SpanFeatureComponent (atomOwner ⟨10190,by decide⟩) 136 (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10190_0_0v (by simp) n10190_0_0t1
private theorem n10190_0_0j2 : SpanFeatureComponent (atomOwner ⟨10190,by decide⟩) 136 (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10190_0_0v (by simp) n10190_0_0t2
private theorem n10190_0_0j3 : SpanFeatureComponent (atomOwner ⟨10190,by decide⟩) 136 (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10190_0_0v (by simp) n10190_0_0t3
private theorem n10190_0_0j5 : SpanFeatureComponent (atomOwner ⟨10190,by decide⟩) 136 (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10190_0_0v (by simp) n10190_0_0t5
private theorem n10190_0_0j6 : SpanFeatureComponent (atomOwner ⟨10190,by decide⟩) 136 (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10190_0_0v (fun _ => activeSpan136) n10190_0_0t6
private theorem n10190_0_0j7 : SpanFeatureComponent (atomOwner ⟨10190,by decide⟩) 136 (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10190_0_0v (by simp) n10190_0_0t7
private theorem n10190_0_0j8 : SpanFeatureComponent (atomOwner ⟨10190,by decide⟩) 136 (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10190_0_0v (by simp) n10190_0_0t8
private theorem n10190_0_0j9 : SpanFeatureComponent (atomOwner ⟨10190,by decide⟩) 136 (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10190_0_0v (by simp) n10190_0_0t9
private theorem n10190_0_0j4 : SpanFeatureComponent (atomOwner ⟨10190,by decide⟩) 136 (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10190_valid endpointValue10191_valid endpointPass10190_4
private theorem n10190_0_0j10 : SpanFeatureComponent (atomOwner ⟨10190,by decide⟩) 136 (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10190_valid endpointValue10191_valid endpointPass10190_10
theorem atomReplay10190 : Numerics.SpanFeatureBounds (atomOwner ⟨10190,by decide⟩) (atomSpan ⟨10190,by decide⟩) (atomLeft ⟨10190,by decide⟩) (atomRight ⟨10190,by decide⟩) := by
  have hs : atomSpan ⟨10190,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10190,by decide⟩ = (⟨3875286347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10190,by decide⟩ = (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10190_0_0j0
  · exact n10190_0_0j1
  · exact n10190_0_0j2
  · exact n10190_0_0j3
  · exact n10190_0_0j4
  · exact n10190_0_0j5
  · exact n10190_0_0j6
  · exact n10190_0_0j7
  · exact n10190_0_0j8
  · exact n10190_0_0j9
  · exact n10190_0_0j10
private theorem n10191_0_0j0 : SpanFeatureComponent (atomOwner ⟨10191,by decide⟩) 136 (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) (⟨484420121,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10191_0_0v (by simp) n10191_0_0t0
private theorem n10191_0_0j1 : SpanFeatureComponent (atomOwner ⟨10191,by decide⟩) 136 (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) (⟨484420121,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10191_0_0v (by simp) n10191_0_0t1
private theorem n10191_0_0j2 : SpanFeatureComponent (atomOwner ⟨10191,by decide⟩) 136 (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) (⟨484420121,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10191_0_0v (by simp) n10191_0_0t2
private theorem n10191_0_0j3 : SpanFeatureComponent (atomOwner ⟨10191,by decide⟩) 136 (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) (⟨484420121,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10191_0_0v (by simp) n10191_0_0t3
private theorem n10191_0_0j5 : SpanFeatureComponent (atomOwner ⟨10191,by decide⟩) 136 (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) (⟨484420121,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10191_0_0v (by simp) n10191_0_0t5
private theorem n10191_0_0j6 : SpanFeatureComponent (atomOwner ⟨10191,by decide⟩) 136 (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) (⟨484420121,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10191_0_0v (fun _ => activeSpan136) n10191_0_0t6
private theorem n10191_0_0j7 : SpanFeatureComponent (atomOwner ⟨10191,by decide⟩) 136 (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) (⟨484420121,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10191_0_0v (by simp) n10191_0_0t7
private theorem n10191_0_0j8 : SpanFeatureComponent (atomOwner ⟨10191,by decide⟩) 136 (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) (⟨484420121,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10191_0_0v (by simp) n10191_0_0t8
private theorem n10191_0_0j9 : SpanFeatureComponent (atomOwner ⟨10191,by decide⟩) 136 (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) (⟨484420121,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10191_0_0v (by simp) n10191_0_0t9
private theorem n10191_0_0j4 : SpanFeatureComponent (atomOwner ⟨10191,by decide⟩) 136 (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) (⟨484420121,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10191_valid endpointValue10192_valid endpointPass10191_4
private theorem n10191_0_0j10 : SpanFeatureComponent (atomOwner ⟨10191,by decide⟩) 136 (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) (⟨484420121,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10191_valid endpointValue10192_valid endpointPass10191_10
theorem atomReplay10191 : Numerics.SpanFeatureBounds (atomOwner ⟨10191,by decide⟩) (atomSpan ⟨10191,by decide⟩) (atomLeft ⟨10191,by decide⟩) (atomRight ⟨10191,by decide⟩) := by
  have hs : atomSpan ⟨10191,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10191,by decide⟩ = (⟨1148244071,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10191,by decide⟩ = (⟨484420121,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10191_0_0j0
  · exact n10191_0_0j1
  · exact n10191_0_0j2
  · exact n10191_0_0j3
  · exact n10191_0_0j4
  · exact n10191_0_0j5
  · exact n10191_0_0j6
  · exact n10191_0_0j7
  · exact n10191_0_0j8
  · exact n10191_0_0j9
  · exact n10191_0_0j10
private theorem n10192_0_0j0 : SpanFeatureComponent (atomOwner ⟨10192,by decide⟩) 136 (⟨484420121,707788800,by decide,by decide⟩ : ℚ) (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10192_0_0v (by simp) n10192_0_0t0
private theorem n10192_0_0j1 : SpanFeatureComponent (atomOwner ⟨10192,by decide⟩) 136 (⟨484420121,707788800,by decide,by decide⟩ : ℚ) (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10192_0_0v (by simp) n10192_0_0t1
private theorem n10192_0_0j2 : SpanFeatureComponent (atomOwner ⟨10192,by decide⟩) 136 (⟨484420121,707788800,by decide,by decide⟩ : ℚ) (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10192_0_0v (by simp) n10192_0_0t2
private theorem n10192_0_0j3 : SpanFeatureComponent (atomOwner ⟨10192,by decide⟩) 136 (⟨484420121,707788800,by decide,by decide⟩ : ℚ) (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10192_0_0v (by simp) n10192_0_0t3
private theorem n10192_0_0j5 : SpanFeatureComponent (atomOwner ⟨10192,by decide⟩) 136 (⟨484420121,707788800,by decide,by decide⟩ : ℚ) (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10192_0_0v (by simp) n10192_0_0t5
private theorem n10192_0_0j6 : SpanFeatureComponent (atomOwner ⟨10192,by decide⟩) 136 (⟨484420121,707788800,by decide,by decide⟩ : ℚ) (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10192_0_0v (fun _ => activeSpan136) n10192_0_0t6
private theorem n10192_0_0j7 : SpanFeatureComponent (atomOwner ⟨10192,by decide⟩) 136 (⟨484420121,707788800,by decide,by decide⟩ : ℚ) (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10192_0_0v (by simp) n10192_0_0t7
private theorem n10192_0_0j8 : SpanFeatureComponent (atomOwner ⟨10192,by decide⟩) 136 (⟨484420121,707788800,by decide,by decide⟩ : ℚ) (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10192_0_0v (by simp) n10192_0_0t8
private theorem n10192_0_0j9 : SpanFeatureComponent (atomOwner ⟨10192,by decide⟩) 136 (⟨484420121,707788800,by decide,by decide⟩ : ℚ) (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10192_0_0v (by simp) n10192_0_0t9
private theorem n10192_0_0j4 : SpanFeatureComponent (atomOwner ⟨10192,by decide⟩) 136 (⟨484420121,707788800,by decide,by decide⟩ : ℚ) (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10192_valid endpointValue10193_valid endpointPass10192_4
private theorem n10192_0_0j10 : SpanFeatureComponent (atomOwner ⟨10192,by decide⟩) 136 (⟨484420121,707788800,by decide,by decide⟩ : ℚ) (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10192_valid endpointValue10193_valid endpointPass10192_10
theorem atomReplay10192 : Numerics.SpanFeatureBounds (atomOwner ⟨10192,by decide⟩) (atomSpan ⟨10192,by decide⟩) (atomLeft ⟨10192,by decide⟩) (atomRight ⟨10192,by decide⟩) := by
  have hs : atomSpan ⟨10192,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10192,by decide⟩ = (⟨484420121,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10192,by decide⟩ = (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10192_0_0j0
  · exact n10192_0_0j1
  · exact n10192_0_0j2
  · exact n10192_0_0j3
  · exact n10192_0_0j4
  · exact n10192_0_0j5
  · exact n10192_0_0j6
  · exact n10192_0_0j7
  · exact n10192_0_0j8
  · exact n10192_0_0j9
  · exact n10192_0_0j10
private theorem n10193_0_0j0 : SpanFeatureComponent (atomOwner ⟨10193,by decide⟩) 136 (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) (⟨143534627,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10193_0_0v (by simp) n10193_0_0t0
private theorem n10193_0_0j1 : SpanFeatureComponent (atomOwner ⟨10193,by decide⟩) 136 (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) (⟨143534627,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10193_0_0v (by simp) n10193_0_0t1
private theorem n10193_0_0j2 : SpanFeatureComponent (atomOwner ⟨10193,by decide⟩) 136 (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) (⟨143534627,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10193_0_0v (by simp) n10193_0_0t2
private theorem n10193_0_0j3 : SpanFeatureComponent (atomOwner ⟨10193,by decide⟩) 136 (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) (⟨143534627,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10193_0_0v (by simp) n10193_0_0t3
private theorem n10193_0_0j5 : SpanFeatureComponent (atomOwner ⟨10193,by decide⟩) 136 (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) (⟨143534627,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10193_0_0v (by simp) n10193_0_0t5
private theorem n10193_0_0j6 : SpanFeatureComponent (atomOwner ⟨10193,by decide⟩) 136 (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) (⟨143534627,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10193_0_0v (fun _ => activeSpan136) n10193_0_0t6
private theorem n10193_0_0j7 : SpanFeatureComponent (atomOwner ⟨10193,by decide⟩) 136 (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) (⟨143534627,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10193_0_0v (by simp) n10193_0_0t7
private theorem n10193_0_0j8 : SpanFeatureComponent (atomOwner ⟨10193,by decide⟩) 136 (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) (⟨143534627,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10193_0_0v (by simp) n10193_0_0t8
private theorem n10193_0_0j9 : SpanFeatureComponent (atomOwner ⟨10193,by decide⟩) 136 (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) (⟨143534627,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10193_0_0v (by simp) n10193_0_0t9
private theorem n10193_0_0j4 : SpanFeatureComponent (atomOwner ⟨10193,by decide⟩) 136 (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) (⟨143534627,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10193_valid endpointValue10194_valid endpointPass10193_4
private theorem n10193_0_0j10 : SpanFeatureComponent (atomOwner ⟨10193,by decide⟩) 136 (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) (⟨143534627,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10193_valid endpointValue10194_valid endpointPass10193_10
theorem atomReplay10193 : Numerics.SpanFeatureBounds (atomOwner ⟨10193,by decide⟩) (atomSpan ⟨10193,by decide⟩) (atomLeft ⟨10193,by decide⟩) (atomRight ⟨10193,by decide⟩) := by
  have hs : atomSpan ⟨10193,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10193,by decide⟩ = (⟨31003184251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10193,by decide⟩ = (⟨143534627,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10193_0_0j0
  · exact n10193_0_0j1
  · exact n10193_0_0j2
  · exact n10193_0_0j3
  · exact n10193_0_0j4
  · exact n10193_0_0j5
  · exact n10193_0_0j6
  · exact n10193_0_0j7
  · exact n10193_0_0j8
  · exact n10193_0_0j9
  · exact n10193_0_0j10
private theorem n10194_0_0j0 : SpanFeatureComponent (atomOwner ⟨10194,by decide⟩) 136 (⟨143534627,209715200,by decide,by decide⟩ : ℚ) (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10194_0_0v (by simp) n10194_0_0t0
private theorem n10194_0_0j1 : SpanFeatureComponent (atomOwner ⟨10194,by decide⟩) 136 (⟨143534627,209715200,by decide,by decide⟩ : ℚ) (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10194_0_0v (by simp) n10194_0_0t1
private theorem n10194_0_0j2 : SpanFeatureComponent (atomOwner ⟨10194,by decide⟩) 136 (⟨143534627,209715200,by decide,by decide⟩ : ℚ) (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10194_0_0v (by simp) n10194_0_0t2
private theorem n10194_0_0j3 : SpanFeatureComponent (atomOwner ⟨10194,by decide⟩) 136 (⟨143534627,209715200,by decide,by decide⟩ : ℚ) (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10194_0_0v (by simp) n10194_0_0t3
private theorem n10194_0_0j5 : SpanFeatureComponent (atomOwner ⟨10194,by decide⟩) 136 (⟨143534627,209715200,by decide,by decide⟩ : ℚ) (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10194_0_0v (by simp) n10194_0_0t5
private theorem n10194_0_0j6 : SpanFeatureComponent (atomOwner ⟨10194,by decide⟩) 136 (⟨143534627,209715200,by decide,by decide⟩ : ℚ) (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10194_0_0v (fun _ => activeSpan136) n10194_0_0t6
private theorem n10194_0_0j7 : SpanFeatureComponent (atomOwner ⟨10194,by decide⟩) 136 (⟨143534627,209715200,by decide,by decide⟩ : ℚ) (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10194_0_0v (by simp) n10194_0_0t7
private theorem n10194_0_0j8 : SpanFeatureComponent (atomOwner ⟨10194,by decide⟩) 136 (⟨143534627,209715200,by decide,by decide⟩ : ℚ) (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10194_0_0v (by simp) n10194_0_0t8
private theorem n10194_0_0j9 : SpanFeatureComponent (atomOwner ⟨10194,by decide⟩) 136 (⟨143534627,209715200,by decide,by decide⟩ : ℚ) (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10194_0_0v (by simp) n10194_0_0t9
private theorem n10194_0_0j4 : SpanFeatureComponent (atomOwner ⟨10194,by decide⟩) 136 (⟨143534627,209715200,by decide,by decide⟩ : ℚ) (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10194_valid endpointValue10195_valid endpointPass10194_4
private theorem n10194_0_0j10 : SpanFeatureComponent (atomOwner ⟨10194,by decide⟩) 136 (⟨143534627,209715200,by decide,by decide⟩ : ℚ) (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10194_valid endpointValue10195_valid endpointPass10194_10
theorem atomReplay10194 : Numerics.SpanFeatureBounds (atomOwner ⟨10194,by decide⟩) (atomSpan ⟨10194,by decide⟩) (atomLeft ⟨10194,by decide⟩) (atomRight ⟨10194,by decide⟩) := by
  have hs : atomSpan ⟨10194,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10194,by decide⟩ = (⟨143534627,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10194,by decide⟩ = (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10194_0_0j0
  · exact n10194_0_0j1
  · exact n10194_0_0j2
  · exact n10194_0_0j3
  · exact n10194_0_0j4
  · exact n10194_0_0j5
  · exact n10194_0_0j6
  · exact n10194_0_0j7
  · exact n10194_0_0j8
  · exact n10194_0_0j9
  · exact n10194_0_0j10
private theorem n10195_0_0j0 : SpanFeatureComponent (atomOwner ⟨10195,by decide⟩) 136 (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) (⟨946169,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10195_0_0v (by simp) n10195_0_0t0
private theorem n10195_0_0j1 : SpanFeatureComponent (atomOwner ⟨10195,by decide⟩) 136 (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) (⟨946169,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10195_0_0v (by simp) n10195_0_0t1
private theorem n10195_0_0j2 : SpanFeatureComponent (atomOwner ⟨10195,by decide⟩) 136 (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) (⟨946169,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10195_0_0v (by simp) n10195_0_0t2
private theorem n10195_0_0j3 : SpanFeatureComponent (atomOwner ⟨10195,by decide⟩) 136 (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) (⟨946169,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10195_0_0v (by simp) n10195_0_0t3
private theorem n10195_0_0j5 : SpanFeatureComponent (atomOwner ⟨10195,by decide⟩) 136 (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) (⟨946169,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10195_0_0v (by simp) n10195_0_0t5
private theorem n10195_0_0j6 : SpanFeatureComponent (atomOwner ⟨10195,by decide⟩) 136 (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) (⟨946169,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10195_0_0v (fun _ => activeSpan136) n10195_0_0t6
private theorem n10195_0_0j7 : SpanFeatureComponent (atomOwner ⟨10195,by decide⟩) 136 (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) (⟨946169,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10195_0_0v (by simp) n10195_0_0t7
private theorem n10195_0_0j8 : SpanFeatureComponent (atomOwner ⟨10195,by decide⟩) 136 (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) (⟨946169,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10195_0_0v (by simp) n10195_0_0t8
private theorem n10195_0_0j9 : SpanFeatureComponent (atomOwner ⟨10195,by decide⟩) 136 (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) (⟨946169,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10195_0_0v (by simp) n10195_0_0t9
private theorem n10195_0_0j4 : SpanFeatureComponent (atomOwner ⟨10195,by decide⟩) 136 (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) (⟨946169,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10195_valid endpointValue10196_valid endpointPass10195_4
private theorem n10195_0_0j10 : SpanFeatureComponent (atomOwner ⟨10195,by decide⟩) 136 (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) (⟨946169,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10195_valid endpointValue10196_valid endpointPass10195_10
theorem atomReplay10195 : Numerics.SpanFeatureBounds (atomOwner ⟨10195,by decide⟩) (atomSpan ⟨10195,by decide⟩) (atomLeft ⟨10195,by decide⟩) (atomRight ⟨10195,by decide⟩) := by
  have hs : atomSpan ⟨10195,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10195,by decide⟩ = (⟨31003773281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10195,by decide⟩ = (⟨946169,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10195_0_0j0
  · exact n10195_0_0j1
  · exact n10195_0_0j2
  · exact n10195_0_0j3
  · exact n10195_0_0j4
  · exact n10195_0_0j5
  · exact n10195_0_0j6
  · exact n10195_0_0j7
  · exact n10195_0_0j8
  · exact n10195_0_0j9
  · exact n10195_0_0j10
private theorem n10196_0_0j0 : SpanFeatureComponent (atomOwner ⟨10196,by decide⟩) 136 (⟨946169,1382400,by decide,by decide⟩ : ℚ) (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10196_0_0v (by simp) n10196_0_0t0
private theorem n10196_0_0j1 : SpanFeatureComponent (atomOwner ⟨10196,by decide⟩) 136 (⟨946169,1382400,by decide,by decide⟩ : ℚ) (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10196_0_0v (by simp) n10196_0_0t1
private theorem n10196_0_0j2 : SpanFeatureComponent (atomOwner ⟨10196,by decide⟩) 136 (⟨946169,1382400,by decide,by decide⟩ : ℚ) (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10196_0_0v (by simp) n10196_0_0t2
private theorem n10196_0_0j3 : SpanFeatureComponent (atomOwner ⟨10196,by decide⟩) 136 (⟨946169,1382400,by decide,by decide⟩ : ℚ) (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10196_0_0v (by simp) n10196_0_0t3
private theorem n10196_0_0j5 : SpanFeatureComponent (atomOwner ⟨10196,by decide⟩) 136 (⟨946169,1382400,by decide,by decide⟩ : ℚ) (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10196_0_0v (by simp) n10196_0_0t5
private theorem n10196_0_0j6 : SpanFeatureComponent (atomOwner ⟨10196,by decide⟩) 136 (⟨946169,1382400,by decide,by decide⟩ : ℚ) (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10196_0_0v (fun _ => activeSpan136) n10196_0_0t6
private theorem n10196_0_0j7 : SpanFeatureComponent (atomOwner ⟨10196,by decide⟩) 136 (⟨946169,1382400,by decide,by decide⟩ : ℚ) (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10196_0_0v (by simp) n10196_0_0t7
private theorem n10196_0_0j8 : SpanFeatureComponent (atomOwner ⟨10196,by decide⟩) 136 (⟨946169,1382400,by decide,by decide⟩ : ℚ) (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10196_0_0v (by simp) n10196_0_0t8
private theorem n10196_0_0j9 : SpanFeatureComponent (atomOwner ⟨10196,by decide⟩) 136 (⟨946169,1382400,by decide,by decide⟩ : ℚ) (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10196_0_0v (by simp) n10196_0_0t9
private theorem n10196_0_0j4 : SpanFeatureComponent (atomOwner ⟨10196,by decide⟩) 136 (⟨946169,1382400,by decide,by decide⟩ : ℚ) (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10196_valid endpointValue10197_valid endpointPass10196_4
private theorem n10196_0_0j10 : SpanFeatureComponent (atomOwner ⟨10196,by decide⟩) 136 (⟨946169,1382400,by decide,by decide⟩ : ℚ) (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10196_valid endpointValue10197_valid endpointPass10196_10
theorem atomReplay10196 : Numerics.SpanFeatureBounds (atomOwner ⟨10196,by decide⟩) (atomSpan ⟨10196,by decide⟩) (atomLeft ⟨10196,by decide⟩) (atomRight ⟨10196,by decide⟩) := by
  have hs : atomSpan ⟨10196,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10196,by decide⟩ = (⟨946169,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10196,by decide⟩ = (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10196_0_0j0
  · exact n10196_0_0j1
  · exact n10196_0_0j2
  · exact n10196_0_0j3
  · exact n10196_0_0j4
  · exact n10196_0_0j5
  · exact n10196_0_0j6
  · exact n10196_0_0j7
  · exact n10196_0_0j8
  · exact n10196_0_0j9
  · exact n10196_0_0j10
private theorem n10197_0_0j0 : SpanFeatureComponent (atomOwner ⟨10197,by decide⟩) 136 (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10197_0_0v (by simp) n10197_0_0t0
private theorem n10197_0_0j1 : SpanFeatureComponent (atomOwner ⟨10197,by decide⟩) 136 (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10197_0_0v (by simp) n10197_0_0t1
private theorem n10197_0_0j2 : SpanFeatureComponent (atomOwner ⟨10197,by decide⟩) 136 (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10197_0_0v (by simp) n10197_0_0t2
private theorem n10197_0_0j3 : SpanFeatureComponent (atomOwner ⟨10197,by decide⟩) 136 (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10197_0_0v (by simp) n10197_0_0t3
private theorem n10197_0_0j5 : SpanFeatureComponent (atomOwner ⟨10197,by decide⟩) 136 (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10197_0_0v (by simp) n10197_0_0t5
private theorem n10197_0_0j6 : SpanFeatureComponent (atomOwner ⟨10197,by decide⟩) 136 (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10197_0_0v (fun _ => activeSpan136) n10197_0_0t6
private theorem n10197_0_0j7 : SpanFeatureComponent (atomOwner ⟨10197,by decide⟩) 136 (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10197_0_0v (by simp) n10197_0_0t7
private theorem n10197_0_0j8 : SpanFeatureComponent (atomOwner ⟨10197,by decide⟩) 136 (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10197_0_0v (by simp) n10197_0_0t8
private theorem n10197_0_0j9 : SpanFeatureComponent (atomOwner ⟨10197,by decide⟩) 136 (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10197_0_0v (by simp) n10197_0_0t9
private theorem n10197_0_0j4 : SpanFeatureComponent (atomOwner ⟨10197,by decide⟩) 136 (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10197_valid endpointValue10198_valid endpointPass10197_4
private theorem n10197_0_0j10 : SpanFeatureComponent (atomOwner ⟨10197,by decide⟩) 136 (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10197_valid endpointValue10198_valid endpointPass10197_10
theorem atomReplay10197 : Numerics.SpanFeatureBounds (atomOwner ⟨10197,by decide⟩) (atomSpan ⟨10197,by decide⟩) (atomLeft ⟨10197,by decide⟩) (atomRight ⟨10197,by decide⟩) := by
  have hs : atomSpan ⟨10197,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10197,by decide⟩ = (⟨1148309517,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10197,by decide⟩ = (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10197_0_0j0
  · exact n10197_0_0j1
  · exact n10197_0_0j2
  · exact n10197_0_0j3
  · exact n10197_0_0j4
  · exact n10197_0_0j5
  · exact n10197_0_0j6
  · exact n10197_0_0j7
  · exact n10197_0_0j8
  · exact n10197_0_0j9
  · exact n10197_0_0j10
private theorem n10198_0_0j0 : SpanFeatureComponent (atomOwner ⟨10198,by decide⟩) 136 (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10198_0_0v (by simp) n10198_0_0t0
private theorem n10198_0_0j1 : SpanFeatureComponent (atomOwner ⟨10198,by decide⟩) 136 (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10198_0_0v (by simp) n10198_0_0t1
private theorem n10198_0_0j2 : SpanFeatureComponent (atomOwner ⟨10198,by decide⟩) 136 (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10198_0_0v (by simp) n10198_0_0t2
private theorem n10198_0_0j3 : SpanFeatureComponent (atomOwner ⟨10198,by decide⟩) 136 (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10198_0_0v (by simp) n10198_0_0t3
private theorem n10198_0_0j5 : SpanFeatureComponent (atomOwner ⟨10198,by decide⟩) 136 (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10198_0_0v (by simp) n10198_0_0t5
private theorem n10198_0_0j6 : SpanFeatureComponent (atomOwner ⟨10198,by decide⟩) 136 (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10198_0_0v (fun _ => activeSpan136) n10198_0_0t6
private theorem n10198_0_0j7 : SpanFeatureComponent (atomOwner ⟨10198,by decide⟩) 136 (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10198_0_0v (by simp) n10198_0_0t7
private theorem n10198_0_0j8 : SpanFeatureComponent (atomOwner ⟨10198,by decide⟩) 136 (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10198_0_0v (by simp) n10198_0_0t8
private theorem n10198_0_0j9 : SpanFeatureComponent (atomOwner ⟨10198,by decide⟩) 136 (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10198_0_0v (by simp) n10198_0_0t9
private theorem n10198_0_0j4 : SpanFeatureComponent (atomOwner ⟨10198,by decide⟩) 136 (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10198_valid endpointValue10199_valid endpointPass10198_4
private theorem n10198_0_0j10 : SpanFeatureComponent (atomOwner ⟨10198,by decide⟩) 136 (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10198_valid endpointValue10199_valid endpointPass10198_10
theorem atomReplay10198 : Numerics.SpanFeatureBounds (atomOwner ⟨10198,by decide⟩) (atomSpan ⟨10198,by decide⟩) (atomLeft ⟨10198,by decide⟩) (atomRight ⟨10198,by decide⟩) := by
  have hs : atomSpan ⟨10198,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10198,by decide⟩ = (⟨3875580847,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10198,by decide⟩ = (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10198_0_0j0
  · exact n10198_0_0j1
  · exact n10198_0_0j2
  · exact n10198_0_0j3
  · exact n10198_0_0j4
  · exact n10198_0_0j5
  · exact n10198_0_0j6
  · exact n10198_0_0j7
  · exact n10198_0_0j8
  · exact n10198_0_0j9
  · exact n10198_0_0j10
private theorem n10199_0_0j0 : SpanFeatureComponent (atomOwner ⟨10199,by decide⟩) 136 (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) (⟨17942837,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10199_0_0v (by simp) n10199_0_0t0
private theorem n10199_0_0j1 : SpanFeatureComponent (atomOwner ⟨10199,by decide⟩) 136 (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) (⟨17942837,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10199_0_0v (by simp) n10199_0_0t1
private theorem n10199_0_0j2 : SpanFeatureComponent (atomOwner ⟨10199,by decide⟩) 136 (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) (⟨17942837,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10199_0_0v (by simp) n10199_0_0t2
private theorem n10199_0_0j3 : SpanFeatureComponent (atomOwner ⟨10199,by decide⟩) 136 (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) (⟨17942837,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10199_0_0v (by simp) n10199_0_0t3
private theorem n10199_0_0j5 : SpanFeatureComponent (atomOwner ⟨10199,by decide⟩) 136 (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) (⟨17942837,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10199_0_0v (by simp) n10199_0_0t5
private theorem n10199_0_0j6 : SpanFeatureComponent (atomOwner ⟨10199,by decide⟩) 136 (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) (⟨17942837,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10199_0_0v (fun _ => activeSpan136) n10199_0_0t6
private theorem n10199_0_0j7 : SpanFeatureComponent (atomOwner ⟨10199,by decide⟩) 136 (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) (⟨17942837,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10199_0_0v (by simp) n10199_0_0t7
private theorem n10199_0_0j8 : SpanFeatureComponent (atomOwner ⟨10199,by decide⟩) 136 (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) (⟨17942837,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10199_0_0v (by simp) n10199_0_0t8
private theorem n10199_0_0j9 : SpanFeatureComponent (atomOwner ⟨10199,by decide⟩) 136 (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) (⟨17942837,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10199_0_0v (by simp) n10199_0_0t9
private theorem n10199_0_0j4 : SpanFeatureComponent (atomOwner ⟨10199,by decide⟩) 136 (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) (⟨17942837,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10199_valid endpointValue10200_valid endpointPass10199_4
private theorem n10199_0_0j10 : SpanFeatureComponent (atomOwner ⟨10199,by decide⟩) 136 (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) (⟨17942837,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10199_valid endpointValue10200_valid endpointPass10199_10
theorem atomReplay10199 : Numerics.SpanFeatureBounds (atomOwner ⟨10199,by decide⟩) (atomSpan ⟨10199,by decide⟩) (atomLeft ⟨10199,by decide⟩) (atomRight ⟨10199,by decide⟩) := by
  have hs : atomSpan ⟨10199,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10199,by decide⟩ = (⟨31004935237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10199,by decide⟩ = (⟨17942837,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10199_0_0j0
  · exact n10199_0_0j1
  · exact n10199_0_0j2
  · exact n10199_0_0j3
  · exact n10199_0_0j4
  · exact n10199_0_0j5
  · exact n10199_0_0j6
  · exact n10199_0_0j7
  · exact n10199_0_0j8
  · exact n10199_0_0j9
  · exact n10199_0_0j10
private theorem n10200_0_0j0 : SpanFeatureComponent (atomOwner ⟨10200,by decide⟩) 136 (⟨17942837,26214400,by decide,by decide⟩ : ℚ) (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10200_0_0v (by simp) n10200_0_0t0
private theorem n10200_0_0j1 : SpanFeatureComponent (atomOwner ⟨10200,by decide⟩) 136 (⟨17942837,26214400,by decide,by decide⟩ : ℚ) (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10200_0_0v (by simp) n10200_0_0t1
private theorem n10200_0_0j2 : SpanFeatureComponent (atomOwner ⟨10200,by decide⟩) 136 (⟨17942837,26214400,by decide,by decide⟩ : ℚ) (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10200_0_0v (by simp) n10200_0_0t2
private theorem n10200_0_0j3 : SpanFeatureComponent (atomOwner ⟨10200,by decide⟩) 136 (⟨17942837,26214400,by decide,by decide⟩ : ℚ) (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10200_0_0v (by simp) n10200_0_0t3
private theorem n10200_0_0j5 : SpanFeatureComponent (atomOwner ⟨10200,by decide⟩) 136 (⟨17942837,26214400,by decide,by decide⟩ : ℚ) (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10200_0_0v (by simp) n10200_0_0t5
private theorem n10200_0_0j6 : SpanFeatureComponent (atomOwner ⟨10200,by decide⟩) 136 (⟨17942837,26214400,by decide,by decide⟩ : ℚ) (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10200_0_0v (fun _ => activeSpan136) n10200_0_0t6
private theorem n10200_0_0j7 : SpanFeatureComponent (atomOwner ⟨10200,by decide⟩) 136 (⟨17942837,26214400,by decide,by decide⟩ : ℚ) (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10200_0_0v (by simp) n10200_0_0t7
private theorem n10200_0_0j8 : SpanFeatureComponent (atomOwner ⟨10200,by decide⟩) 136 (⟨17942837,26214400,by decide,by decide⟩ : ℚ) (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10200_0_0v (by simp) n10200_0_0t8
private theorem n10200_0_0j9 : SpanFeatureComponent (atomOwner ⟨10200,by decide⟩) 136 (⟨17942837,26214400,by decide,by decide⟩ : ℚ) (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10200_0_0v (by simp) n10200_0_0t9
private theorem n10200_0_0j4 : SpanFeatureComponent (atomOwner ⟨10200,by decide⟩) 136 (⟨17942837,26214400,by decide,by decide⟩ : ℚ) (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10200_valid endpointValue10201_valid endpointPass10200_4
private theorem n10200_0_0j10 : SpanFeatureComponent (atomOwner ⟨10200,by decide⟩) 136 (⟨17942837,26214400,by decide,by decide⟩ : ℚ) (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10200_valid endpointValue10201_valid endpointPass10200_10
theorem atomReplay10200 : Numerics.SpanFeatureBounds (atomOwner ⟨10200,by decide⟩) (atomSpan ⟨10200,by decide⟩) (atomLeft ⟨10200,by decide⟩) (atomRight ⟨10200,by decide⟩) := by
  have hs : atomSpan ⟨10200,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10200,by decide⟩ = (⟨17942837,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10200,by decide⟩ = (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10200_0_0j0
  · exact n10200_0_0j1
  · exact n10200_0_0j2
  · exact n10200_0_0j3
  · exact n10200_0_0j4
  · exact n10200_0_0j5
  · exact n10200_0_0j6
  · exact n10200_0_0j7
  · exact n10200_0_0j8
  · exact n10200_0_0j9
  · exact n10200_0_0j10
private theorem n10201_0_0j0 : SpanFeatureComponent (atomOwner ⟨10201,by decide⟩) 136 (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10201_0_0v (by simp) n10201_0_0t0
private theorem n10201_0_0j1 : SpanFeatureComponent (atomOwner ⟨10201,by decide⟩) 136 (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10201_0_0v (by simp) n10201_0_0t1
private theorem n10201_0_0j2 : SpanFeatureComponent (atomOwner ⟨10201,by decide⟩) 136 (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10201_0_0v (by simp) n10201_0_0t2
private theorem n10201_0_0j3 : SpanFeatureComponent (atomOwner ⟨10201,by decide⟩) 136 (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10201_0_0v (by simp) n10201_0_0t3
private theorem n10201_0_0j5 : SpanFeatureComponent (atomOwner ⟨10201,by decide⟩) 136 (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10201_0_0v (by simp) n10201_0_0t5
private theorem n10201_0_0j6 : SpanFeatureComponent (atomOwner ⟨10201,by decide⟩) 136 (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10201_0_0v (fun _ => activeSpan136) n10201_0_0t6
private theorem n10201_0_0j7 : SpanFeatureComponent (atomOwner ⟨10201,by decide⟩) 136 (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10201_0_0v (by simp) n10201_0_0t7
private theorem n10201_0_0j8 : SpanFeatureComponent (atomOwner ⟨10201,by decide⟩) 136 (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10201_0_0v (by simp) n10201_0_0t8
private theorem n10201_0_0j9 : SpanFeatureComponent (atomOwner ⟨10201,by decide⟩) 136 (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10201_0_0v (by simp) n10201_0_0t9
private theorem n10201_0_0j4 : SpanFeatureComponent (atomOwner ⟨10201,by decide⟩) 136 (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10201_valid endpointValue10202_valid endpointPass10201_4
private theorem n10201_0_0j10 : SpanFeatureComponent (atomOwner ⟨10201,by decide⟩) 136 (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10201_valid endpointValue10202_valid endpointPass10201_10
theorem atomReplay10201 : Numerics.SpanFeatureBounds (atomOwner ⟨10201,by decide⟩) (atomSpan ⟨10201,by decide⟩) (atomLeft ⟨10201,by decide⟩) (atomRight ⟨10201,by decide⟩) := by
  have hs : atomSpan ⟨10201,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10201,by decide⟩ = (⟨31005508067,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10201,by decide⟩ = (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10201_0_0j0
  · exact n10201_0_0j1
  · exact n10201_0_0j2
  · exact n10201_0_0j3
  · exact n10201_0_0j4
  · exact n10201_0_0j5
  · exact n10201_0_0j6
  · exact n10201_0_0j7
  · exact n10201_0_0j8
  · exact n10201_0_0j9
  · exact n10201_0_0j10
private theorem n10202_0_0j0 : SpanFeatureComponent (atomOwner ⟨10202,by decide⟩) 136 (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10202_0_0v (by simp) n10202_0_0t0
private theorem n10202_0_0j1 : SpanFeatureComponent (atomOwner ⟨10202,by decide⟩) 136 (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10202_0_0v (by simp) n10202_0_0t1
private theorem n10202_0_0j2 : SpanFeatureComponent (atomOwner ⟨10202,by decide⟩) 136 (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10202_0_0v (by simp) n10202_0_0t2
private theorem n10202_0_0j3 : SpanFeatureComponent (atomOwner ⟨10202,by decide⟩) 136 (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10202_0_0v (by simp) n10202_0_0t3
private theorem n10202_0_0j5 : SpanFeatureComponent (atomOwner ⟨10202,by decide⟩) 136 (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10202_0_0v (by simp) n10202_0_0t5
private theorem n10202_0_0j6 : SpanFeatureComponent (atomOwner ⟨10202,by decide⟩) 136 (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10202_0_0v (fun _ => activeSpan136) n10202_0_0t6
private theorem n10202_0_0j7 : SpanFeatureComponent (atomOwner ⟨10202,by decide⟩) 136 (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10202_0_0v (by simp) n10202_0_0t7
private theorem n10202_0_0j8 : SpanFeatureComponent (atomOwner ⟨10202,by decide⟩) 136 (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10202_0_0v (by simp) n10202_0_0t8
private theorem n10202_0_0j9 : SpanFeatureComponent (atomOwner ⟨10202,by decide⟩) 136 (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10202_0_0v (by simp) n10202_0_0t9
private theorem n10202_0_0j4 : SpanFeatureComponent (atomOwner ⟨10202,by decide⟩) 136 (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10202_valid endpointValue10203_valid endpointPass10202_4
private theorem n10202_0_0j10 : SpanFeatureComponent (atomOwner ⟨10202,by decide⟩) 136 (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10202_valid endpointValue10203_valid endpointPass10202_10
theorem atomReplay10202 : Numerics.SpanFeatureBounds (atomOwner ⟨10202,by decide⟩) (atomSpan ⟨10202,by decide⟩) (atomLeft ⟨10202,by decide⟩) (atomRight ⟨10202,by decide⟩) := by
  have hs : atomSpan ⟨10202,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10202,by decide⟩ = (⟨3875724053,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10202,by decide⟩ = (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10202_0_0j0
  · exact n10202_0_0j1
  · exact n10202_0_0j2
  · exact n10202_0_0j3
  · exact n10202_0_0j4
  · exact n10202_0_0j5
  · exact n10202_0_0j6
  · exact n10202_0_0j7
  · exact n10202_0_0j8
  · exact n10202_0_0j9
  · exact n10202_0_0j10
private theorem n10203_0_0j0 : SpanFeatureComponent (atomOwner ⟨10203,by decide⟩) 136 (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) (⟨60559291,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10203_0_0v (by simp) n10203_0_0t0
private theorem n10203_0_0j1 : SpanFeatureComponent (atomOwner ⟨10203,by decide⟩) 136 (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) (⟨60559291,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10203_0_0v (by simp) n10203_0_0t1
private theorem n10203_0_0j2 : SpanFeatureComponent (atomOwner ⟨10203,by decide⟩) 136 (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) (⟨60559291,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10203_0_0v (by simp) n10203_0_0t2
private theorem n10203_0_0j3 : SpanFeatureComponent (atomOwner ⟨10203,by decide⟩) 136 (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) (⟨60559291,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10203_0_0v (by simp) n10203_0_0t3
private theorem n10203_0_0j5 : SpanFeatureComponent (atomOwner ⟨10203,by decide⟩) 136 (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) (⟨60559291,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10203_0_0v (by simp) n10203_0_0t5
private theorem n10203_0_0j6 : SpanFeatureComponent (atomOwner ⟨10203,by decide⟩) 136 (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) (⟨60559291,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10203_0_0v (fun _ => activeSpan136) n10203_0_0t6
private theorem n10203_0_0j7 : SpanFeatureComponent (atomOwner ⟨10203,by decide⟩) 136 (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) (⟨60559291,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10203_0_0v (by simp) n10203_0_0t7
private theorem n10203_0_0j8 : SpanFeatureComponent (atomOwner ⟨10203,by decide⟩) 136 (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) (⟨60559291,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10203_0_0v (by simp) n10203_0_0t8
private theorem n10203_0_0j9 : SpanFeatureComponent (atomOwner ⟨10203,by decide⟩) 136 (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) (⟨60559291,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10203_0_0v (by simp) n10203_0_0t9
private theorem n10203_0_0j4 : SpanFeatureComponent (atomOwner ⟨10203,by decide⟩) 136 (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) (⟨60559291,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10203_valid endpointValue10204_valid endpointPass10203_4
private theorem n10203_0_0j10 : SpanFeatureComponent (atomOwner ⟨10203,by decide⟩) 136 (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) (⟨60559291,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10203_valid endpointValue10204_valid endpointPass10203_10
theorem atomReplay10203 : Numerics.SpanFeatureBounds (atomOwner ⟨10203,by decide⟩) (atomSpan ⟨10203,by decide⟩) (atomLeft ⟨10203,by decide⟩) (atomRight ⟨10203,by decide⟩) := by
  have hs : atomSpan ⟨10203,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10203,by decide⟩ = (⟨1148373163,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10203,by decide⟩ = (⟨60559291,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10203_0_0j0
  · exact n10203_0_0j1
  · exact n10203_0_0j2
  · exact n10203_0_0j3
  · exact n10203_0_0j4
  · exact n10203_0_0j5
  · exact n10203_0_0j6
  · exact n10203_0_0j7
  · exact n10203_0_0j8
  · exact n10203_0_0j9
  · exact n10203_0_0j10
private theorem n10204_0_0j0 : SpanFeatureComponent (atomOwner ⟨10204,by decide⟩) 136 (⟨60559291,88473600,by decide,by decide⟩ : ℚ) (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10204_0_0v (by simp) n10204_0_0t0
private theorem n10204_0_0j1 : SpanFeatureComponent (atomOwner ⟨10204,by decide⟩) 136 (⟨60559291,88473600,by decide,by decide⟩ : ℚ) (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10204_0_0v (by simp) n10204_0_0t1
private theorem n10204_0_0j2 : SpanFeatureComponent (atomOwner ⟨10204,by decide⟩) 136 (⟨60559291,88473600,by decide,by decide⟩ : ℚ) (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10204_0_0v (by simp) n10204_0_0t2
private theorem n10204_0_0j3 : SpanFeatureComponent (atomOwner ⟨10204,by decide⟩) 136 (⟨60559291,88473600,by decide,by decide⟩ : ℚ) (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10204_0_0v (by simp) n10204_0_0t3
private theorem n10204_0_0j5 : SpanFeatureComponent (atomOwner ⟨10204,by decide⟩) 136 (⟨60559291,88473600,by decide,by decide⟩ : ℚ) (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10204_0_0v (by simp) n10204_0_0t5
private theorem n10204_0_0j6 : SpanFeatureComponent (atomOwner ⟨10204,by decide⟩) 136 (⟨60559291,88473600,by decide,by decide⟩ : ℚ) (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10204_0_0v (fun _ => activeSpan136) n10204_0_0t6
private theorem n10204_0_0j7 : SpanFeatureComponent (atomOwner ⟨10204,by decide⟩) 136 (⟨60559291,88473600,by decide,by decide⟩ : ℚ) (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10204_0_0v (by simp) n10204_0_0t7
private theorem n10204_0_0j8 : SpanFeatureComponent (atomOwner ⟨10204,by decide⟩) 136 (⟨60559291,88473600,by decide,by decide⟩ : ℚ) (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10204_0_0v (by simp) n10204_0_0t8
private theorem n10204_0_0j9 : SpanFeatureComponent (atomOwner ⟨10204,by decide⟩) 136 (⟨60559291,88473600,by decide,by decide⟩ : ℚ) (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10204_0_0v (by simp) n10204_0_0t9
private theorem n10204_0_0j4 : SpanFeatureComponent (atomOwner ⟨10204,by decide⟩) 136 (⟨60559291,88473600,by decide,by decide⟩ : ℚ) (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10204_valid endpointValue10205_valid endpointPass10204_4
private theorem n10204_0_0j10 : SpanFeatureComponent (atomOwner ⟨10204,by decide⟩) 136 (⟨60559291,88473600,by decide,by decide⟩ : ℚ) (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10204_valid endpointValue10205_valid endpointPass10204_10
theorem atomReplay10204 : Numerics.SpanFeatureBounds (atomOwner ⟨10204,by decide⟩) (atomSpan ⟨10204,by decide⟩) (atomLeft ⟨10204,by decide⟩) (atomRight ⟨10204,by decide⟩) := by
  have hs : atomSpan ⟨10204,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10204,by decide⟩ = (⟨60559291,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10204,by decide⟩ = (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10204_0_0j0
  · exact n10204_0_0j1
  · exact n10204_0_0j2
  · exact n10204_0_0j3
  · exact n10204_0_0j4
  · exact n10204_0_0j5
  · exact n10204_0_0j6
  · exact n10204_0_0j7
  · exact n10204_0_0j8
  · exact n10204_0_0j9
  · exact n10204_0_0j10
private theorem n10205_0_0j0 : SpanFeatureComponent (atomOwner ⟨10205,by decide⟩) 136 (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) (⟨143550537,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10205_0_0v (by simp) n10205_0_0t0
private theorem n10205_0_0j1 : SpanFeatureComponent (atomOwner ⟨10205,by decide⟩) 136 (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) (⟨143550537,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10205_0_0v (by simp) n10205_0_0t1
private theorem n10205_0_0j2 : SpanFeatureComponent (atomOwner ⟨10205,by decide⟩) 136 (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) (⟨143550537,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10205_0_0v (by simp) n10205_0_0t2
private theorem n10205_0_0j3 : SpanFeatureComponent (atomOwner ⟨10205,by decide⟩) 136 (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) (⟨143550537,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10205_0_0v (by simp) n10205_0_0t3
private theorem n10205_0_0j5 : SpanFeatureComponent (atomOwner ⟨10205,by decide⟩) 136 (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) (⟨143550537,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10205_0_0v (by simp) n10205_0_0t5
private theorem n10205_0_0j6 : SpanFeatureComponent (atomOwner ⟨10205,by decide⟩) 136 (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) (⟨143550537,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10205_0_0v (fun _ => activeSpan136) n10205_0_0t6
private theorem n10205_0_0j7 : SpanFeatureComponent (atomOwner ⟨10205,by decide⟩) 136 (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) (⟨143550537,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10205_0_0v (by simp) n10205_0_0t7
private theorem n10205_0_0j8 : SpanFeatureComponent (atomOwner ⟨10205,by decide⟩) 136 (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) (⟨143550537,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10205_0_0v (by simp) n10205_0_0t8
private theorem n10205_0_0j9 : SpanFeatureComponent (atomOwner ⟨10205,by decide⟩) 136 (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) (⟨143550537,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10205_0_0v (by simp) n10205_0_0t9
private theorem n10205_0_0j4 : SpanFeatureComponent (atomOwner ⟨10205,by decide⟩) 136 (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) (⟨143550537,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10205_valid endpointValue10206_valid endpointPass10205_4
private theorem n10205_0_0j10 : SpanFeatureComponent (atomOwner ⟨10205,by decide⟩) 136 (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) (⟨143550537,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10205_valid endpointValue10206_valid endpointPass10205_10
theorem atomReplay10205 : Numerics.SpanFeatureBounds (atomOwner ⟨10205,by decide⟩) (atomSpan ⟨10205,by decide⟩) (atomLeft ⟨10205,by decide⟩) (atomRight ⟨10205,by decide⟩) := by
  have hs : atomSpan ⟨10205,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10205,by decide⟩ = (⟨31006637191,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10205,by decide⟩ = (⟨143550537,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10205_0_0j0
  · exact n10205_0_0j1
  · exact n10205_0_0j2
  · exact n10205_0_0j3
  · exact n10205_0_0j4
  · exact n10205_0_0j5
  · exact n10205_0_0j6
  · exact n10205_0_0j7
  · exact n10205_0_0j8
  · exact n10205_0_0j9
  · exact n10205_0_0j10
private theorem n10206_0_0j0 : SpanFeatureComponent (atomOwner ⟨10206,by decide⟩) 136 (⟨143550537,209715200,by decide,by decide⟩ : ℚ) (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10206_0_0v (by simp) n10206_0_0t0
private theorem n10206_0_0j1 : SpanFeatureComponent (atomOwner ⟨10206,by decide⟩) 136 (⟨143550537,209715200,by decide,by decide⟩ : ℚ) (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10206_0_0v (by simp) n10206_0_0t1
private theorem n10206_0_0j2 : SpanFeatureComponent (atomOwner ⟨10206,by decide⟩) 136 (⟨143550537,209715200,by decide,by decide⟩ : ℚ) (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10206_0_0v (by simp) n10206_0_0t2
private theorem n10206_0_0j3 : SpanFeatureComponent (atomOwner ⟨10206,by decide⟩) 136 (⟨143550537,209715200,by decide,by decide⟩ : ℚ) (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10206_0_0v (by simp) n10206_0_0t3
private theorem n10206_0_0j5 : SpanFeatureComponent (atomOwner ⟨10206,by decide⟩) 136 (⟨143550537,209715200,by decide,by decide⟩ : ℚ) (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10206_0_0v (by simp) n10206_0_0t5
private theorem n10206_0_0j6 : SpanFeatureComponent (atomOwner ⟨10206,by decide⟩) 136 (⟨143550537,209715200,by decide,by decide⟩ : ℚ) (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10206_0_0v (fun _ => activeSpan136) n10206_0_0t6
private theorem n10206_0_0j7 : SpanFeatureComponent (atomOwner ⟨10206,by decide⟩) 136 (⟨143550537,209715200,by decide,by decide⟩ : ℚ) (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10206_0_0v (by simp) n10206_0_0t7
private theorem n10206_0_0j8 : SpanFeatureComponent (atomOwner ⟨10206,by decide⟩) 136 (⟨143550537,209715200,by decide,by decide⟩ : ℚ) (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10206_0_0v (by simp) n10206_0_0t8
private theorem n10206_0_0j9 : SpanFeatureComponent (atomOwner ⟨10206,by decide⟩) 136 (⟨143550537,209715200,by decide,by decide⟩ : ℚ) (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10206_0_0v (by simp) n10206_0_0t9
private theorem n10206_0_0j4 : SpanFeatureComponent (atomOwner ⟨10206,by decide⟩) 136 (⟨143550537,209715200,by decide,by decide⟩ : ℚ) (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10206_valid endpointValue10207_valid endpointPass10206_4
private theorem n10206_0_0j10 : SpanFeatureComponent (atomOwner ⟨10206,by decide⟩) 136 (⟨143550537,209715200,by decide,by decide⟩ : ℚ) (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10206_valid endpointValue10207_valid endpointPass10206_10
theorem atomReplay10206 : Numerics.SpanFeatureBounds (atomOwner ⟨10206,by decide⟩) (atomSpan ⟨10206,by decide⟩) (atomLeft ⟨10206,by decide⟩) (atomRight ⟨10206,by decide⟩) := by
  have hs : atomSpan ⟨10206,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10206,by decide⟩ = (⟨143550537,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10206,by decide⟩ = (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10206_0_0j0
  · exact n10206_0_0j1
  · exact n10206_0_0j2
  · exact n10206_0_0j3
  · exact n10206_0_0j4
  · exact n10206_0_0j5
  · exact n10206_0_0j6
  · exact n10206_0_0j7
  · exact n10206_0_0j8
  · exact n10206_0_0j9
  · exact n10206_0_0j10
private theorem n10207_0_0j0 : SpanFeatureComponent (atomOwner ⟨10207,by decide⟩) 136 (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) (⟨484491709,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10207_0_0v (by simp) n10207_0_0t0
private theorem n10207_0_0j1 : SpanFeatureComponent (atomOwner ⟨10207,by decide⟩) 136 (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) (⟨484491709,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10207_0_0v (by simp) n10207_0_0t1
private theorem n10207_0_0j2 : SpanFeatureComponent (atomOwner ⟨10207,by decide⟩) 136 (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) (⟨484491709,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10207_0_0v (by simp) n10207_0_0t2
private theorem n10207_0_0j3 : SpanFeatureComponent (atomOwner ⟨10207,by decide⟩) 136 (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) (⟨484491709,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10207_0_0v (by simp) n10207_0_0t3
private theorem n10207_0_0j5 : SpanFeatureComponent (atomOwner ⟨10207,by decide⟩) 136 (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) (⟨484491709,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10207_0_0v (by simp) n10207_0_0t5
private theorem n10207_0_0j6 : SpanFeatureComponent (atomOwner ⟨10207,by decide⟩) 136 (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) (⟨484491709,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10207_0_0v (fun _ => activeSpan136) n10207_0_0t6
private theorem n10207_0_0j7 : SpanFeatureComponent (atomOwner ⟨10207,by decide⟩) 136 (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) (⟨484491709,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10207_0_0v (by simp) n10207_0_0t7
private theorem n10207_0_0j8 : SpanFeatureComponent (atomOwner ⟨10207,by decide⟩) 136 (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) (⟨484491709,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10207_0_0v (by simp) n10207_0_0t8
private theorem n10207_0_0j9 : SpanFeatureComponent (atomOwner ⟨10207,by decide⟩) 136 (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) (⟨484491709,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10207_0_0v (by simp) n10207_0_0t9
private theorem n10207_0_0j4 : SpanFeatureComponent (atomOwner ⟨10207,by decide⟩) 136 (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) (⟨484491709,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10207_valid endpointValue10208_valid endpointPass10207_4
private theorem n10207_0_0j10 : SpanFeatureComponent (atomOwner ⟨10207,by decide⟩) 136 (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) (⟨484491709,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10207_valid endpointValue10208_valid endpointPass10207_10
theorem atomReplay10207 : Numerics.SpanFeatureBounds (atomOwner ⟨10207,by decide⟩) (atomSpan ⟨10207,by decide⟩) (atomLeft ⟨10207,by decide⟩) (atomRight ⟨10207,by decide⟩) := by
  have hs : atomSpan ⟨10207,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10207,by decide⟩ = (⟨31007193389,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10207,by decide⟩ = (⟨484491709,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10207_0_0j0
  · exact n10207_0_0j1
  · exact n10207_0_0j2
  · exact n10207_0_0j3
  · exact n10207_0_0j4
  · exact n10207_0_0j5
  · exact n10207_0_0j6
  · exact n10207_0_0j7
  · exact n10207_0_0j8
  · exact n10207_0_0j9
  · exact n10207_0_0j10

theorem replayPart318 : CoversIndices AtomReplayed 10176 10208 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10176 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10176
  · intro h
    exact atomReplay10177
  · intro h
    exact atomReplay10178
  · intro h
    exact atomReplay10179
  · intro h
    exact atomReplay10180
  · intro h
    exact atomReplay10181
  · intro h
    exact atomReplay10182
  · intro h
    exact atomReplay10183
  · intro h
    exact atomReplay10184
  · intro h
    exact atomReplay10185
  · intro h
    exact atomReplay10186
  · intro h
    exact atomReplay10187
  · intro h
    exact atomReplay10188
  · intro h
    exact atomReplay10189
  · intro h
    exact atomReplay10190
  · intro h
    exact atomReplay10191
  · intro h
    exact atomReplay10192
  · intro h
    exact atomReplay10193
  · intro h
    exact atomReplay10194
  · intro h
    exact atomReplay10195
  · intro h
    exact atomReplay10196
  · intro h
    exact atomReplay10197
  · intro h
    exact atomReplay10198
  · intro h
    exact atomReplay10199
  · intro h
    exact atomReplay10200
  · intro h
    exact atomReplay10201
  · intro h
    exact atomReplay10202
  · intro h
    exact atomReplay10203
  · intro h
    exact atomReplay10204
  · intro h
    exact atomReplay10205
  · intro h
    exact atomReplay10206
  · intro h
    exact atomReplay10207
end Frankl.CertificateFeature
