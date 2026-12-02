import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part119
import Frankl.CertificateFeatureReplay.Part117
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3808_0_0j0 : SpanFeatureComponent (atomOwner ⟨3808,by decide⟩) 126 (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) (⟨55884851,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3808_0_0v (by simp) n3808_0_0t0
private theorem n3808_0_0j1 : SpanFeatureComponent (atomOwner ⟨3808,by decide⟩) 126 (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) (⟨55884851,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3808_0_0v (by simp) n3808_0_0t1
private theorem n3808_0_0j2 : SpanFeatureComponent (atomOwner ⟨3808,by decide⟩) 126 (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) (⟨55884851,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3808_0_0v (by simp) n3808_0_0t2
private theorem n3808_0_0j3 : SpanFeatureComponent (atomOwner ⟨3808,by decide⟩) 126 (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) (⟨55884851,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3808_0_0v (by simp) n3808_0_0t3
private theorem n3808_0_0j5 : SpanFeatureComponent (atomOwner ⟨3808,by decide⟩) 126 (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) (⟨55884851,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3808_0_0v (by simp) n3808_0_0t5
private theorem n3808_0_0j6 : SpanFeatureComponent (atomOwner ⟨3808,by decide⟩) 126 (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) (⟨55884851,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3808_0_0v (fun _ => activeSpan126) n3808_0_0t6
private theorem n3808_0_0j7 : SpanFeatureComponent (atomOwner ⟨3808,by decide⟩) 126 (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) (⟨55884851,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3808_0_0v (by simp) n3808_0_0t7
private theorem n3808_0_0j8 : SpanFeatureComponent (atomOwner ⟨3808,by decide⟩) 126 (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) (⟨55884851,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3808_0_0v (by simp) n3808_0_0t8
private theorem n3808_0_0j9 : SpanFeatureComponent (atomOwner ⟨3808,by decide⟩) 126 (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) (⟨55884851,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3808_0_0v (by simp) n3808_0_0t9
private theorem n3808_0_0j4 : SpanFeatureComponent (atomOwner ⟨3808,by decide⟩) 126 (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) (⟨55884851,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3808_valid endpointValue3809_valid endpointPass3808_4
private theorem n3808_0_0j10 : SpanFeatureComponent (atomOwner ⟨3808,by decide⟩) 126 (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) (⟨55884851,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3808_valid endpointValue3809_valid endpointPass3808_10
theorem atomReplay3808 : Numerics.SpanFeatureBounds (atomOwner ⟨3808,by decide⟩) (atomSpan ⟨3808,by decide⟩) (atomLeft ⟨3808,by decide⟩) (atomRight ⟨3808,by decide⟩) := by
  have hs : atomSpan ⟨3808,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3808,by decide⟩ = (⟨28612624841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3808,by decide⟩ = (⟨55884851,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3808_0_0j0
  · exact n3808_0_0j1
  · exact n3808_0_0j2
  · exact n3808_0_0j3
  · exact n3808_0_0j4
  · exact n3808_0_0j5
  · exact n3808_0_0j6
  · exact n3808_0_0j7
  · exact n3808_0_0j8
  · exact n3808_0_0j9
  · exact n3808_0_0j10
private theorem n3809_0_0j0 : SpanFeatureComponent (atomOwner ⟨3809,by decide⟩) 126 (⟨55884851,88473600,by decide,by decide⟩ : ℚ) (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3809_0_0v (by simp) n3809_0_0t0
private theorem n3809_0_0j1 : SpanFeatureComponent (atomOwner ⟨3809,by decide⟩) 126 (⟨55884851,88473600,by decide,by decide⟩ : ℚ) (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3809_0_0v (by simp) n3809_0_0t1
private theorem n3809_0_0j2 : SpanFeatureComponent (atomOwner ⟨3809,by decide⟩) 126 (⟨55884851,88473600,by decide,by decide⟩ : ℚ) (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3809_0_0v (by simp) n3809_0_0t2
private theorem n3809_0_0j3 : SpanFeatureComponent (atomOwner ⟨3809,by decide⟩) 126 (⟨55884851,88473600,by decide,by decide⟩ : ℚ) (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3809_0_0v (by simp) n3809_0_0t3
private theorem n3809_0_0j5 : SpanFeatureComponent (atomOwner ⟨3809,by decide⟩) 126 (⟨55884851,88473600,by decide,by decide⟩ : ℚ) (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3809_0_0v (by simp) n3809_0_0t5
private theorem n3809_0_0j6 : SpanFeatureComponent (atomOwner ⟨3809,by decide⟩) 126 (⟨55884851,88473600,by decide,by decide⟩ : ℚ) (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3809_0_0v (fun _ => activeSpan126) n3809_0_0t6
private theorem n3809_0_0j7 : SpanFeatureComponent (atomOwner ⟨3809,by decide⟩) 126 (⟨55884851,88473600,by decide,by decide⟩ : ℚ) (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3809_0_0v (by simp) n3809_0_0t7
private theorem n3809_0_0j8 : SpanFeatureComponent (atomOwner ⟨3809,by decide⟩) 126 (⟨55884851,88473600,by decide,by decide⟩ : ℚ) (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3809_0_0v (by simp) n3809_0_0t8
private theorem n3809_0_0j9 : SpanFeatureComponent (atomOwner ⟨3809,by decide⟩) 126 (⟨55884851,88473600,by decide,by decide⟩ : ℚ) (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3809_0_0v (by simp) n3809_0_0t9
private theorem n3809_0_0j4 : SpanFeatureComponent (atomOwner ⟨3809,by decide⟩) 126 (⟨55884851,88473600,by decide,by decide⟩ : ℚ) (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3809_valid endpointValue3810_valid endpointPass3809_4
private theorem n3809_0_0j10 : SpanFeatureComponent (atomOwner ⟨3809,by decide⟩) 126 (⟨55884851,88473600,by decide,by decide⟩ : ℚ) (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3809_valid endpointValue3810_valid endpointPass3809_10
theorem atomReplay3809 : Numerics.SpanFeatureBounds (atomOwner ⟨3809,by decide⟩) (atomSpan ⟨3809,by decide⟩) (atomLeft ⟨3809,by decide⟩) (atomRight ⟨3809,by decide⟩) := by
  have hs : atomSpan ⟨3809,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3809,by decide⟩ = (⟨55884851,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3809,by decide⟩ = (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3809_0_0j0
  · exact n3809_0_0j1
  · exact n3809_0_0j2
  · exact n3809_0_0j3
  · exact n3809_0_0j4
  · exact n3809_0_0j5
  · exact n3809_0_0j6
  · exact n3809_0_0j7
  · exact n3809_0_0j8
  · exact n3809_0_0j9
  · exact n3809_0_0j10
private theorem n3810_0_0j0 : SpanFeatureComponent (atomOwner ⟨3810,by decide⟩) 126 (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3810_0_0v (by simp) n3810_0_0t0
private theorem n3810_0_0j1 : SpanFeatureComponent (atomOwner ⟨3810,by decide⟩) 126 (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3810_0_0v (by simp) n3810_0_0t1
private theorem n3810_0_0j2 : SpanFeatureComponent (atomOwner ⟨3810,by decide⟩) 126 (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3810_0_0v (by simp) n3810_0_0t2
private theorem n3810_0_0j3 : SpanFeatureComponent (atomOwner ⟨3810,by decide⟩) 126 (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3810_0_0v (by simp) n3810_0_0t3
private theorem n3810_0_0j5 : SpanFeatureComponent (atomOwner ⟨3810,by decide⟩) 126 (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3810_0_0v (by simp) n3810_0_0t5
private theorem n3810_0_0j6 : SpanFeatureComponent (atomOwner ⟨3810,by decide⟩) 126 (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3810_0_0v (fun _ => activeSpan126) n3810_0_0t6
private theorem n3810_0_0j7 : SpanFeatureComponent (atomOwner ⟨3810,by decide⟩) 126 (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3810_0_0v (by simp) n3810_0_0t7
private theorem n3810_0_0j8 : SpanFeatureComponent (atomOwner ⟨3810,by decide⟩) 126 (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3810_0_0v (by simp) n3810_0_0t8
private theorem n3810_0_0j9 : SpanFeatureComponent (atomOwner ⟨3810,by decide⟩) 126 (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3810_0_0v (by simp) n3810_0_0t9
private theorem n3810_0_0j4 : SpanFeatureComponent (atomOwner ⟨3810,by decide⟩) 126 (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3810_valid endpointValue3811_valid endpointPass3810_4
private theorem n3810_0_0j10 : SpanFeatureComponent (atomOwner ⟨3810,by decide⟩) 126 (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3810_valid endpointValue3811_valid endpointPass3810_10
theorem atomReplay3810 : Numerics.SpanFeatureBounds (atomOwner ⟨3810,by decide⟩) (atomSpan ⟨3810,by decide⟩) (atomLeft ⟨3810,by decide⟩) (atomRight ⟨3810,by decide⟩) := by
  have hs : atomSpan ⟨3810,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3810,by decide⟩ = (⟨1059757893,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3810,by decide⟩ = (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3810_0_0j0
  · exact n3810_0_0j1
  · exact n3810_0_0j2
  · exact n3810_0_0j3
  · exact n3810_0_0j4
  · exact n3810_0_0j5
  · exact n3810_0_0j6
  · exact n3810_0_0j7
  · exact n3810_0_0j8
  · exact n3810_0_0j9
  · exact n3810_0_0j10
private theorem n3811_0_0j0 : SpanFeatureComponent (atomOwner ⟨3811,by decide⟩) 126 (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3811_0_0v (by simp) n3811_0_0t0
private theorem n3811_0_0j1 : SpanFeatureComponent (atomOwner ⟨3811,by decide⟩) 126 (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3811_0_0v (by simp) n3811_0_0t1
private theorem n3811_0_0j2 : SpanFeatureComponent (atomOwner ⟨3811,by decide⟩) 126 (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3811_0_0v (by simp) n3811_0_0t2
private theorem n3811_0_0j3 : SpanFeatureComponent (atomOwner ⟨3811,by decide⟩) 126 (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3811_0_0v (by simp) n3811_0_0t3
private theorem n3811_0_0j5 : SpanFeatureComponent (atomOwner ⟨3811,by decide⟩) 126 (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3811_0_0v (by simp) n3811_0_0t5
private theorem n3811_0_0j6 : SpanFeatureComponent (atomOwner ⟨3811,by decide⟩) 126 (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3811_0_0v (fun _ => activeSpan126) n3811_0_0t6
private theorem n3811_0_0j7 : SpanFeatureComponent (atomOwner ⟨3811,by decide⟩) 126 (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3811_0_0v (by simp) n3811_0_0t7
private theorem n3811_0_0j8 : SpanFeatureComponent (atomOwner ⟨3811,by decide⟩) 126 (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3811_0_0v (by simp) n3811_0_0t8
private theorem n3811_0_0j9 : SpanFeatureComponent (atomOwner ⟨3811,by decide⟩) 126 (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3811_0_0v (by simp) n3811_0_0t9
private theorem n3811_0_0j4 : SpanFeatureComponent (atomOwner ⟨3811,by decide⟩) 126 (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3811_valid endpointValue3812_valid endpointPass3811_4
private theorem n3811_0_0j10 : SpanFeatureComponent (atomOwner ⟨3811,by decide⟩) 126 (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3811_valid endpointValue3812_valid endpointPass3811_10
theorem atomReplay3811 : Numerics.SpanFeatureBounds (atomOwner ⟨3811,by decide⟩) (atomSpan ⟨3811,by decide⟩) (atomLeft ⟨3811,by decide⟩) (atomRight ⟨3811,by decide⟩) := by
  have hs : atomSpan ⟨3811,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3811,by decide⟩ = (⟨3576735379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3811,by decide⟩ = (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3811_0_0j0
  · exact n3811_0_0j1
  · exact n3811_0_0j2
  · exact n3811_0_0j3
  · exact n3811_0_0j4
  · exact n3811_0_0j5
  · exact n3811_0_0j6
  · exact n3811_0_0j7
  · exact n3811_0_0j8
  · exact n3811_0_0j9
  · exact n3811_0_0j10
private theorem n3812_0_0j0 : SpanFeatureComponent (atomOwner ⟨3812,by decide⟩) 126 (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) (⟨16559447,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3812_0_0v (by simp) n3812_0_0t0
private theorem n3812_0_0j1 : SpanFeatureComponent (atomOwner ⟨3812,by decide⟩) 126 (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) (⟨16559447,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3812_0_0v (by simp) n3812_0_0t1
private theorem n3812_0_0j2 : SpanFeatureComponent (atomOwner ⟨3812,by decide⟩) 126 (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) (⟨16559447,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3812_0_0v (by simp) n3812_0_0t2
private theorem n3812_0_0j3 : SpanFeatureComponent (atomOwner ⟨3812,by decide⟩) 126 (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) (⟨16559447,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3812_0_0v (by simp) n3812_0_0t3
private theorem n3812_0_0j5 : SpanFeatureComponent (atomOwner ⟨3812,by decide⟩) 126 (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) (⟨16559447,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3812_0_0v (by simp) n3812_0_0t5
private theorem n3812_0_0j6 : SpanFeatureComponent (atomOwner ⟨3812,by decide⟩) 126 (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) (⟨16559447,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3812_0_0v (fun _ => activeSpan126) n3812_0_0t6
private theorem n3812_0_0j7 : SpanFeatureComponent (atomOwner ⟨3812,by decide⟩) 126 (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) (⟨16559447,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3812_0_0v (by simp) n3812_0_0t7
private theorem n3812_0_0j8 : SpanFeatureComponent (atomOwner ⟨3812,by decide⟩) 126 (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) (⟨16559447,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3812_0_0v (by simp) n3812_0_0t8
private theorem n3812_0_0j9 : SpanFeatureComponent (atomOwner ⟨3812,by decide⟩) 126 (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) (⟨16559447,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3812_0_0v (by simp) n3812_0_0t9
private theorem n3812_0_0j4 : SpanFeatureComponent (atomOwner ⟨3812,by decide⟩) 126 (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) (⟨16559447,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3812_valid endpointValue3813_valid endpointPass3812_4
private theorem n3812_0_0j10 : SpanFeatureComponent (atomOwner ⟨3812,by decide⟩) 126 (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) (⟨16559447,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3812_valid endpointValue3813_valid endpointPass3812_10
theorem atomReplay3812 : Numerics.SpanFeatureBounds (atomOwner ⟨3812,by decide⟩) (atomSpan ⟨3812,by decide⟩) (atomLeft ⟨3812,by decide⟩) (atomRight ⟨3812,by decide⟩) := by
  have hs : atomSpan ⟨3812,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3812,by decide⟩ = (⟨28614303469,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3812,by decide⟩ = (⟨16559447,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3812_0_0j0
  · exact n3812_0_0j1
  · exact n3812_0_0j2
  · exact n3812_0_0j3
  · exact n3812_0_0j4
  · exact n3812_0_0j5
  · exact n3812_0_0j6
  · exact n3812_0_0j7
  · exact n3812_0_0j8
  · exact n3812_0_0j9
  · exact n3812_0_0j10
private theorem n3813_0_0j0 : SpanFeatureComponent (atomOwner ⟨3813,by decide⟩) 126 (⟨16559447,26214400,by decide,by decide⟩ : ℚ) (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3813_0_0v (by simp) n3813_0_0t0
private theorem n3813_0_0j1 : SpanFeatureComponent (atomOwner ⟨3813,by decide⟩) 126 (⟨16559447,26214400,by decide,by decide⟩ : ℚ) (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3813_0_0v (by simp) n3813_0_0t1
private theorem n3813_0_0j2 : SpanFeatureComponent (atomOwner ⟨3813,by decide⟩) 126 (⟨16559447,26214400,by decide,by decide⟩ : ℚ) (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3813_0_0v (by simp) n3813_0_0t2
private theorem n3813_0_0j3 : SpanFeatureComponent (atomOwner ⟨3813,by decide⟩) 126 (⟨16559447,26214400,by decide,by decide⟩ : ℚ) (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3813_0_0v (by simp) n3813_0_0t3
private theorem n3813_0_0j5 : SpanFeatureComponent (atomOwner ⟨3813,by decide⟩) 126 (⟨16559447,26214400,by decide,by decide⟩ : ℚ) (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3813_0_0v (by simp) n3813_0_0t5
private theorem n3813_0_0j6 : SpanFeatureComponent (atomOwner ⟨3813,by decide⟩) 126 (⟨16559447,26214400,by decide,by decide⟩ : ℚ) (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3813_0_0v (fun _ => activeSpan126) n3813_0_0t6
private theorem n3813_0_0j7 : SpanFeatureComponent (atomOwner ⟨3813,by decide⟩) 126 (⟨16559447,26214400,by decide,by decide⟩ : ℚ) (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3813_0_0v (by simp) n3813_0_0t7
private theorem n3813_0_0j8 : SpanFeatureComponent (atomOwner ⟨3813,by decide⟩) 126 (⟨16559447,26214400,by decide,by decide⟩ : ℚ) (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3813_0_0v (by simp) n3813_0_0t8
private theorem n3813_0_0j9 : SpanFeatureComponent (atomOwner ⟨3813,by decide⟩) 126 (⟨16559447,26214400,by decide,by decide⟩ : ℚ) (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3813_0_0v (by simp) n3813_0_0t9
private theorem n3813_0_0j4 : SpanFeatureComponent (atomOwner ⟨3813,by decide⟩) 126 (⟨16559447,26214400,by decide,by decide⟩ : ℚ) (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3813_valid endpointValue3814_valid endpointPass3813_4
private theorem n3813_0_0j10 : SpanFeatureComponent (atomOwner ⟨3813,by decide⟩) 126 (⟨16559447,26214400,by decide,by decide⟩ : ℚ) (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3813_valid endpointValue3814_valid endpointPass3813_10
theorem atomReplay3813 : Numerics.SpanFeatureBounds (atomOwner ⟨3813,by decide⟩) (atomSpan ⟨3813,by decide⟩) (atomLeft ⟨3813,by decide⟩) (atomRight ⟨3813,by decide⟩) := by
  have hs : atomSpan ⟨3813,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3813,by decide⟩ = (⟨16559447,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3813,by decide⟩ = (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3813_0_0j0
  · exact n3813_0_0j1
  · exact n3813_0_0j2
  · exact n3813_0_0j3
  · exact n3813_0_0j4
  · exact n3813_0_0j5
  · exact n3813_0_0j6
  · exact n3813_0_0j7
  · exact n3813_0_0j8
  · exact n3813_0_0j9
  · exact n3813_0_0j10
private theorem n3814_0_0j0 : SpanFeatureComponent (atomOwner ⟨3814,by decide⟩) 126 (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3814_0_0v (by simp) n3814_0_0t0
private theorem n3814_0_0j1 : SpanFeatureComponent (atomOwner ⟨3814,by decide⟩) 126 (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3814_0_0v (by simp) n3814_0_0t1
private theorem n3814_0_0j2 : SpanFeatureComponent (atomOwner ⟨3814,by decide⟩) 126 (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3814_0_0v (by simp) n3814_0_0t2
private theorem n3814_0_0j3 : SpanFeatureComponent (atomOwner ⟨3814,by decide⟩) 126 (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3814_0_0v (by simp) n3814_0_0t3
private theorem n3814_0_0j5 : SpanFeatureComponent (atomOwner ⟨3814,by decide⟩) 126 (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3814_0_0v (by simp) n3814_0_0t5
private theorem n3814_0_0j6 : SpanFeatureComponent (atomOwner ⟨3814,by decide⟩) 126 (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3814_0_0v (fun _ => activeSpan126) n3814_0_0t6
private theorem n3814_0_0j7 : SpanFeatureComponent (atomOwner ⟨3814,by decide⟩) 126 (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3814_0_0v (by simp) n3814_0_0t7
private theorem n3814_0_0j8 : SpanFeatureComponent (atomOwner ⟨3814,by decide⟩) 126 (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3814_0_0v (by simp) n3814_0_0t8
private theorem n3814_0_0j9 : SpanFeatureComponent (atomOwner ⟨3814,by decide⟩) 126 (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3814_0_0v (by simp) n3814_0_0t9
private theorem n3814_0_0j4 : SpanFeatureComponent (atomOwner ⟨3814,by decide⟩) 126 (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3814_valid endpointValue3815_valid endpointPass3814_4
private theorem n3814_0_0j10 : SpanFeatureComponent (atomOwner ⟨3814,by decide⟩) 126 (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3814_valid endpointValue3815_valid endpointPass3814_10
theorem atomReplay3814 : Numerics.SpanFeatureBounds (atomOwner ⟨3814,by decide⟩) (atomSpan ⟨3814,by decide⟩) (atomLeft ⟨3814,by decide⟩) (atomRight ⟨3814,by decide⟩) := by
  have hs : atomSpan ⟨3814,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3814,by decide⟩ = (⟨28615145867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3814,by decide⟩ = (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3814_0_0j0
  · exact n3814_0_0j1
  · exact n3814_0_0j2
  · exact n3814_0_0j3
  · exact n3814_0_0j4
  · exact n3814_0_0j5
  · exact n3814_0_0j6
  · exact n3814_0_0j7
  · exact n3814_0_0j8
  · exact n3814_0_0j9
  · exact n3814_0_0j10
private theorem n3815_0_0j0 : SpanFeatureComponent (atomOwner ⟨3815,by decide⟩) 126 (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3815_0_0v (by simp) n3815_0_0t0
private theorem n3815_0_0j1 : SpanFeatureComponent (atomOwner ⟨3815,by decide⟩) 126 (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3815_0_0v (by simp) n3815_0_0t1
private theorem n3815_0_0j2 : SpanFeatureComponent (atomOwner ⟨3815,by decide⟩) 126 (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3815_0_0v (by simp) n3815_0_0t2
private theorem n3815_0_0j3 : SpanFeatureComponent (atomOwner ⟨3815,by decide⟩) 126 (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3815_0_0v (by simp) n3815_0_0t3
private theorem n3815_0_0j5 : SpanFeatureComponent (atomOwner ⟨3815,by decide⟩) 126 (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3815_0_0v (by simp) n3815_0_0t5
private theorem n3815_0_0j6 : SpanFeatureComponent (atomOwner ⟨3815,by decide⟩) 126 (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3815_0_0v (fun _ => activeSpan126) n3815_0_0t6
private theorem n3815_0_0j7 : SpanFeatureComponent (atomOwner ⟨3815,by decide⟩) 126 (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3815_0_0v (by simp) n3815_0_0t7
private theorem n3815_0_0j8 : SpanFeatureComponent (atomOwner ⟨3815,by decide⟩) 126 (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3815_0_0v (by simp) n3815_0_0t8
private theorem n3815_0_0j9 : SpanFeatureComponent (atomOwner ⟨3815,by decide⟩) 126 (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3815_0_0v (by simp) n3815_0_0t9
private theorem n3815_0_0j4 : SpanFeatureComponent (atomOwner ⟨3815,by decide⟩) 126 (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3815_valid endpointValue3816_valid endpointPass3815_4
private theorem n3815_0_0j10 : SpanFeatureComponent (atomOwner ⟨3815,by decide⟩) 126 (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3815_valid endpointValue3816_valid endpointPass3815_10
theorem atomReplay3815 : Numerics.SpanFeatureBounds (atomOwner ⟨3815,by decide⟩) (atomSpan ⟨3815,by decide⟩) (atomLeft ⟨3815,by decide⟩) (atomRight ⟨3815,by decide⟩) := by
  have hs : atomSpan ⟨3815,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3815,by decide⟩ = (⟨3576945977,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3815,by decide⟩ = (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3815_0_0j0
  · exact n3815_0_0j1
  · exact n3815_0_0j2
  · exact n3815_0_0j3
  · exact n3815_0_0j4
  · exact n3815_0_0j5
  · exact n3815_0_0j6
  · exact n3815_0_0j7
  · exact n3815_0_0j8
  · exact n3815_0_0j9
  · exact n3815_0_0j10
private theorem n3816_0_0j0 : SpanFeatureComponent (atomOwner ⟨3816,by decide⟩) 126 (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) (⟨6986429,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3816_0_0v (by simp) n3816_0_0t0
private theorem n3816_0_0j1 : SpanFeatureComponent (atomOwner ⟨3816,by decide⟩) 126 (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) (⟨6986429,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3816_0_0v (by simp) n3816_0_0t1
private theorem n3816_0_0j2 : SpanFeatureComponent (atomOwner ⟨3816,by decide⟩) 126 (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) (⟨6986429,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3816_0_0v (by simp) n3816_0_0t2
private theorem n3816_0_0j3 : SpanFeatureComponent (atomOwner ⟨3816,by decide⟩) 126 (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) (⟨6986429,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3816_0_0v (by simp) n3816_0_0t3
private theorem n3816_0_0j5 : SpanFeatureComponent (atomOwner ⟨3816,by decide⟩) 126 (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) (⟨6986429,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3816_0_0v (by simp) n3816_0_0t5
private theorem n3816_0_0j6 : SpanFeatureComponent (atomOwner ⟨3816,by decide⟩) 126 (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) (⟨6986429,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3816_0_0v (fun _ => activeSpan126) n3816_0_0t6
private theorem n3816_0_0j7 : SpanFeatureComponent (atomOwner ⟨3816,by decide⟩) 126 (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) (⟨6986429,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3816_0_0v (by simp) n3816_0_0t7
private theorem n3816_0_0j8 : SpanFeatureComponent (atomOwner ⟨3816,by decide⟩) 126 (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) (⟨6986429,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3816_0_0v (by simp) n3816_0_0t8
private theorem n3816_0_0j9 : SpanFeatureComponent (atomOwner ⟨3816,by decide⟩) 126 (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) (⟨6986429,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3816_0_0v (by simp) n3816_0_0t9
private theorem n3816_0_0j4 : SpanFeatureComponent (atomOwner ⟨3816,by decide⟩) 126 (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) (⟨6986429,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3816_valid endpointValue3817_valid endpointPass3816_4
private theorem n3816_0_0j10 : SpanFeatureComponent (atomOwner ⟨3816,by decide⟩) 126 (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) (⟨6986429,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3816_valid endpointValue3817_valid endpointPass3816_10
theorem atomReplay3816 : Numerics.SpanFeatureBounds (atomOwner ⟨3816,by decide⟩) (atomSpan ⟨3816,by decide⟩) (atomLeft ⟨3816,by decide⟩) (atomRight ⟨3816,by decide⟩) := by
  have hs : atomSpan ⟨3816,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3816,by decide⟩ = (⟨1059851491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3816,by decide⟩ = (⟨6986429,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3816_0_0j0
  · exact n3816_0_0j1
  · exact n3816_0_0j2
  · exact n3816_0_0j3
  · exact n3816_0_0j4
  · exact n3816_0_0j5
  · exact n3816_0_0j6
  · exact n3816_0_0j7
  · exact n3816_0_0j8
  · exact n3816_0_0j9
  · exact n3816_0_0j10
private theorem n3817_0_0j0 : SpanFeatureComponent (atomOwner ⟨3817,by decide⟩) 126 (⟨6986429,11059200,by decide,by decide⟩ : ℚ) (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3817_0_0v (by simp) n3817_0_0t0
private theorem n3817_0_0j1 : SpanFeatureComponent (atomOwner ⟨3817,by decide⟩) 126 (⟨6986429,11059200,by decide,by decide⟩ : ℚ) (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3817_0_0v (by simp) n3817_0_0t1
private theorem n3817_0_0j2 : SpanFeatureComponent (atomOwner ⟨3817,by decide⟩) 126 (⟨6986429,11059200,by decide,by decide⟩ : ℚ) (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3817_0_0v (by simp) n3817_0_0t2
private theorem n3817_0_0j3 : SpanFeatureComponent (atomOwner ⟨3817,by decide⟩) 126 (⟨6986429,11059200,by decide,by decide⟩ : ℚ) (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3817_0_0v (by simp) n3817_0_0t3
private theorem n3817_0_0j5 : SpanFeatureComponent (atomOwner ⟨3817,by decide⟩) 126 (⟨6986429,11059200,by decide,by decide⟩ : ℚ) (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3817_0_0v (by simp) n3817_0_0t5
private theorem n3817_0_0j6 : SpanFeatureComponent (atomOwner ⟨3817,by decide⟩) 126 (⟨6986429,11059200,by decide,by decide⟩ : ℚ) (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3817_0_0v (fun _ => activeSpan126) n3817_0_0t6
private theorem n3817_0_0j7 : SpanFeatureComponent (atomOwner ⟨3817,by decide⟩) 126 (⟨6986429,11059200,by decide,by decide⟩ : ℚ) (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3817_0_0v (by simp) n3817_0_0t7
private theorem n3817_0_0j8 : SpanFeatureComponent (atomOwner ⟨3817,by decide⟩) 126 (⟨6986429,11059200,by decide,by decide⟩ : ℚ) (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3817_0_0v (by simp) n3817_0_0t8
private theorem n3817_0_0j9 : SpanFeatureComponent (atomOwner ⟨3817,by decide⟩) 126 (⟨6986429,11059200,by decide,by decide⟩ : ℚ) (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3817_0_0v (by simp) n3817_0_0t9
private theorem n3817_0_0j4 : SpanFeatureComponent (atomOwner ⟨3817,by decide⟩) 126 (⟨6986429,11059200,by decide,by decide⟩ : ℚ) (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3817_valid endpointValue3818_valid endpointPass3817_4
private theorem n3817_0_0j10 : SpanFeatureComponent (atomOwner ⟨3817,by decide⟩) 126 (⟨6986429,11059200,by decide,by decide⟩ : ℚ) (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3817_valid endpointValue3818_valid endpointPass3817_10
theorem atomReplay3817 : Numerics.SpanFeatureBounds (atomOwner ⟨3817,by decide⟩) (atomSpan ⟨3817,by decide⟩) (atomLeft ⟨3817,by decide⟩) (atomRight ⟨3817,by decide⟩) := by
  have hs : atomSpan ⟨3817,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3817,by decide⟩ = (⟨6986429,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3817,by decide⟩ = (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3817_0_0j0
  · exact n3817_0_0j1
  · exact n3817_0_0j2
  · exact n3817_0_0j3
  · exact n3817_0_0j4
  · exact n3817_0_0j5
  · exact n3817_0_0j6
  · exact n3817_0_0j7
  · exact n3817_0_0j8
  · exact n3817_0_0j9
  · exact n3817_0_0j10
private theorem n3818_0_0j0 : SpanFeatureComponent (atomOwner ⟨3818,by decide⟩) 126 (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) (⟨132487317,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3818_0_0v (by simp) n3818_0_0t0
private theorem n3818_0_0j1 : SpanFeatureComponent (atomOwner ⟨3818,by decide⟩) 126 (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) (⟨132487317,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3818_0_0v (by simp) n3818_0_0t1
private theorem n3818_0_0j2 : SpanFeatureComponent (atomOwner ⟨3818,by decide⟩) 126 (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) (⟨132487317,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3818_0_0v (by simp) n3818_0_0t2
private theorem n3818_0_0j3 : SpanFeatureComponent (atomOwner ⟨3818,by decide⟩) 126 (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) (⟨132487317,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3818_0_0v (by simp) n3818_0_0t3
private theorem n3818_0_0j5 : SpanFeatureComponent (atomOwner ⟨3818,by decide⟩) 126 (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) (⟨132487317,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3818_0_0v (by simp) n3818_0_0t5
private theorem n3818_0_0j6 : SpanFeatureComponent (atomOwner ⟨3818,by decide⟩) 126 (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) (⟨132487317,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3818_0_0v (fun _ => activeSpan126) n3818_0_0t6
private theorem n3818_0_0j7 : SpanFeatureComponent (atomOwner ⟨3818,by decide⟩) 126 (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) (⟨132487317,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3818_0_0v (by simp) n3818_0_0t7
private theorem n3818_0_0j8 : SpanFeatureComponent (atomOwner ⟨3818,by decide⟩) 126 (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) (⟨132487317,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3818_0_0v (by simp) n3818_0_0t8
private theorem n3818_0_0j9 : SpanFeatureComponent (atomOwner ⟨3818,by decide⟩) 126 (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) (⟨132487317,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3818_0_0v (by simp) n3818_0_0t9
private theorem n3818_0_0j4 : SpanFeatureComponent (atomOwner ⟨3818,by decide⟩) 126 (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) (⟨132487317,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3818_valid endpointValue3819_valid endpointPass3818_4
private theorem n3818_0_0j10 : SpanFeatureComponent (atomOwner ⟨3818,by decide⟩) 126 (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) (⟨132487317,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3818_valid endpointValue3819_valid endpointPass3818_10
theorem atomReplay3818 : Numerics.SpanFeatureBounds (atomOwner ⟨3818,by decide⟩) (atomSpan ⟨3818,by decide⟩) (atomLeft ⟨3818,by decide⟩) (atomRight ⟨3818,by decide⟩) := by
  have hs : atomSpan ⟨3818,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3818,by decide⟩ = (⟨28616836591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3818,by decide⟩ = (⟨132487317,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3818_0_0j0
  · exact n3818_0_0j1
  · exact n3818_0_0j2
  · exact n3818_0_0j3
  · exact n3818_0_0j4
  · exact n3818_0_0j5
  · exact n3818_0_0j6
  · exact n3818_0_0j7
  · exact n3818_0_0j8
  · exact n3818_0_0j9
  · exact n3818_0_0j10
private theorem n3819_0_0j0 : SpanFeatureComponent (atomOwner ⟨3819,by decide⟩) 126 (⟨132487317,209715200,by decide,by decide⟩ : ℚ) (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3819_0_0v (by simp) n3819_0_0t0
private theorem n3819_0_0j1 : SpanFeatureComponent (atomOwner ⟨3819,by decide⟩) 126 (⟨132487317,209715200,by decide,by decide⟩ : ℚ) (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3819_0_0v (by simp) n3819_0_0t1
private theorem n3819_0_0j2 : SpanFeatureComponent (atomOwner ⟨3819,by decide⟩) 126 (⟨132487317,209715200,by decide,by decide⟩ : ℚ) (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3819_0_0v (by simp) n3819_0_0t2
private theorem n3819_0_0j3 : SpanFeatureComponent (atomOwner ⟨3819,by decide⟩) 126 (⟨132487317,209715200,by decide,by decide⟩ : ℚ) (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3819_0_0v (by simp) n3819_0_0t3
private theorem n3819_0_0j5 : SpanFeatureComponent (atomOwner ⟨3819,by decide⟩) 126 (⟨132487317,209715200,by decide,by decide⟩ : ℚ) (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3819_0_0v (by simp) n3819_0_0t5
private theorem n3819_0_0j6 : SpanFeatureComponent (atomOwner ⟨3819,by decide⟩) 126 (⟨132487317,209715200,by decide,by decide⟩ : ℚ) (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3819_0_0v (fun _ => activeSpan126) n3819_0_0t6
private theorem n3819_0_0j7 : SpanFeatureComponent (atomOwner ⟨3819,by decide⟩) 126 (⟨132487317,209715200,by decide,by decide⟩ : ℚ) (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3819_0_0v (by simp) n3819_0_0t7
private theorem n3819_0_0j8 : SpanFeatureComponent (atomOwner ⟨3819,by decide⟩) 126 (⟨132487317,209715200,by decide,by decide⟩ : ℚ) (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3819_0_0v (by simp) n3819_0_0t8
private theorem n3819_0_0j9 : SpanFeatureComponent (atomOwner ⟨3819,by decide⟩) 126 (⟨132487317,209715200,by decide,by decide⟩ : ℚ) (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3819_0_0v (by simp) n3819_0_0t9
private theorem n3819_0_0j4 : SpanFeatureComponent (atomOwner ⟨3819,by decide⟩) 126 (⟨132487317,209715200,by decide,by decide⟩ : ℚ) (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3819_valid endpointValue3820_valid endpointPass3819_4
private theorem n3819_0_0j10 : SpanFeatureComponent (atomOwner ⟨3819,by decide⟩) 126 (⟨132487317,209715200,by decide,by decide⟩ : ℚ) (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3819_valid endpointValue3820_valid endpointPass3819_10
theorem atomReplay3819 : Numerics.SpanFeatureBounds (atomOwner ⟨3819,by decide⟩) (atomSpan ⟨3819,by decide⟩) (atomLeft ⟨3819,by decide⟩) (atomRight ⟨3819,by decide⟩) := by
  have hs : atomSpan ⟨3819,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3819,by decide⟩ = (⟨132487317,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3819,by decide⟩ = (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3819_0_0j0
  · exact n3819_0_0j1
  · exact n3819_0_0j2
  · exact n3819_0_0j3
  · exact n3819_0_0j4
  · exact n3819_0_0j5
  · exact n3819_0_0j6
  · exact n3819_0_0j7
  · exact n3819_0_0j8
  · exact n3819_0_0j9
  · exact n3819_0_0j10
private theorem n3820_0_0j0 : SpanFeatureComponent (atomOwner ⟨3820,by decide⟩) 126 (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) (⟨447157963,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3820_0_0v (by simp) n3820_0_0t0
private theorem n3820_0_0j1 : SpanFeatureComponent (atomOwner ⟨3820,by decide⟩) 126 (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) (⟨447157963,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3820_0_0v (by simp) n3820_0_0t1
private theorem n3820_0_0j2 : SpanFeatureComponent (atomOwner ⟨3820,by decide⟩) 126 (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) (⟨447157963,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3820_0_0v (by simp) n3820_0_0t2
private theorem n3820_0_0j3 : SpanFeatureComponent (atomOwner ⟨3820,by decide⟩) 126 (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) (⟨447157963,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3820_0_0v (by simp) n3820_0_0t3
private theorem n3820_0_0j5 : SpanFeatureComponent (atomOwner ⟨3820,by decide⟩) 126 (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) (⟨447157963,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3820_0_0v (by simp) n3820_0_0t5
private theorem n3820_0_0j6 : SpanFeatureComponent (atomOwner ⟨3820,by decide⟩) 126 (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) (⟨447157963,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3820_0_0v (fun _ => activeSpan126) n3820_0_0t6
private theorem n3820_0_0j7 : SpanFeatureComponent (atomOwner ⟨3820,by decide⟩) 126 (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) (⟨447157963,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3820_0_0v (by simp) n3820_0_0t7
private theorem n3820_0_0j8 : SpanFeatureComponent (atomOwner ⟨3820,by decide⟩) 126 (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) (⟨447157963,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3820_0_0v (by simp) n3820_0_0t8
private theorem n3820_0_0j9 : SpanFeatureComponent (atomOwner ⟨3820,by decide⟩) 126 (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) (⟨447157963,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3820_0_0v (by simp) n3820_0_0t9
private theorem n3820_0_0j4 : SpanFeatureComponent (atomOwner ⟨3820,by decide⟩) 126 (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) (⟨447157963,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3820_valid endpointValue3821_valid endpointPass3820_4
private theorem n3820_0_0j10 : SpanFeatureComponent (atomOwner ⟨3820,by decide⟩) 126 (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) (⟨447157963,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3820_valid endpointValue3821_valid endpointPass3820_10
theorem atomReplay3820 : Numerics.SpanFeatureBounds (atomOwner ⟨3820,by decide⟩) (atomSpan ⟨3820,by decide⟩) (atomLeft ⟨3820,by decide⟩) (atomRight ⟨3820,by decide⟩) := by
  have hs : atomSpan ⟨3820,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3820,by decide⟩ = (⟨28617684821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3820,by decide⟩ = (⟨447157963,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3820_0_0j0
  · exact n3820_0_0j1
  · exact n3820_0_0j2
  · exact n3820_0_0j3
  · exact n3820_0_0j4
  · exact n3820_0_0j5
  · exact n3820_0_0j6
  · exact n3820_0_0j7
  · exact n3820_0_0j8
  · exact n3820_0_0j9
  · exact n3820_0_0j10
private theorem n3821_0_0j0 : SpanFeatureComponent (atomOwner ⟨3821,by decide⟩) 126 (⟨447157963,707788800,by decide,by decide⟩ : ℚ) (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3821_0_0v (by simp) n3821_0_0t0
private theorem n3821_0_0j1 : SpanFeatureComponent (atomOwner ⟨3821,by decide⟩) 126 (⟨447157963,707788800,by decide,by decide⟩ : ℚ) (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3821_0_0v (by simp) n3821_0_0t1
private theorem n3821_0_0j2 : SpanFeatureComponent (atomOwner ⟨3821,by decide⟩) 126 (⟨447157963,707788800,by decide,by decide⟩ : ℚ) (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3821_0_0v (by simp) n3821_0_0t2
private theorem n3821_0_0j3 : SpanFeatureComponent (atomOwner ⟨3821,by decide⟩) 126 (⟨447157963,707788800,by decide,by decide⟩ : ℚ) (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3821_0_0v (by simp) n3821_0_0t3
private theorem n3821_0_0j5 : SpanFeatureComponent (atomOwner ⟨3821,by decide⟩) 126 (⟨447157963,707788800,by decide,by decide⟩ : ℚ) (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3821_0_0v (by simp) n3821_0_0t5
private theorem n3821_0_0j6 : SpanFeatureComponent (atomOwner ⟨3821,by decide⟩) 126 (⟨447157963,707788800,by decide,by decide⟩ : ℚ) (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3821_0_0v (fun _ => activeSpan126) n3821_0_0t6
private theorem n3821_0_0j7 : SpanFeatureComponent (atomOwner ⟨3821,by decide⟩) 126 (⟨447157963,707788800,by decide,by decide⟩ : ℚ) (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3821_0_0v (by simp) n3821_0_0t7
private theorem n3821_0_0j8 : SpanFeatureComponent (atomOwner ⟨3821,by decide⟩) 126 (⟨447157963,707788800,by decide,by decide⟩ : ℚ) (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3821_0_0v (by simp) n3821_0_0t8
private theorem n3821_0_0j9 : SpanFeatureComponent (atomOwner ⟨3821,by decide⟩) 126 (⟨447157963,707788800,by decide,by decide⟩ : ℚ) (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3821_0_0v (by simp) n3821_0_0t9
private theorem n3821_0_0j4 : SpanFeatureComponent (atomOwner ⟨3821,by decide⟩) 126 (⟨447157963,707788800,by decide,by decide⟩ : ℚ) (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3821_valid endpointValue3822_valid endpointPass3821_4
private theorem n3821_0_0j10 : SpanFeatureComponent (atomOwner ⟨3821,by decide⟩) 126 (⟨447157963,707788800,by decide,by decide⟩ : ℚ) (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3821_valid endpointValue3822_valid endpointPass3821_10
theorem atomReplay3821 : Numerics.SpanFeatureBounds (atomOwner ⟨3821,by decide⟩) (atomSpan ⟨3821,by decide⟩) (atomLeft ⟨3821,by decide⟩) (atomRight ⟨3821,by decide⟩) := by
  have hs : atomSpan ⟨3821,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3821,by decide⟩ = (⟨447157963,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3821,by decide⟩ = (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3821_0_0j0
  · exact n3821_0_0j1
  · exact n3821_0_0j2
  · exact n3821_0_0j3
  · exact n3821_0_0j4
  · exact n3821_0_0j5
  · exact n3821_0_0j6
  · exact n3821_0_0j7
  · exact n3821_0_0j8
  · exact n3821_0_0j9
  · exact n3821_0_0j10
private theorem n3822_0_0j0 : SpanFeatureComponent (atomOwner ⟨3822,by decide⟩) 126 (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3822_0_0v (by simp) n3822_0_0t0
private theorem n3822_0_0j1 : SpanFeatureComponent (atomOwner ⟨3822,by decide⟩) 126 (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3822_0_0v (by simp) n3822_0_0t1
private theorem n3822_0_0j2 : SpanFeatureComponent (atomOwner ⟨3822,by decide⟩) 126 (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3822_0_0v (by simp) n3822_0_0t2
private theorem n3822_0_0j3 : SpanFeatureComponent (atomOwner ⟨3822,by decide⟩) 126 (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3822_0_0v (by simp) n3822_0_0t3
private theorem n3822_0_0j5 : SpanFeatureComponent (atomOwner ⟨3822,by decide⟩) 126 (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3822_0_0v (by simp) n3822_0_0t5
private theorem n3822_0_0j6 : SpanFeatureComponent (atomOwner ⟨3822,by decide⟩) 126 (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3822_0_0v (fun _ => activeSpan126) n3822_0_0t6
private theorem n3822_0_0j7 : SpanFeatureComponent (atomOwner ⟨3822,by decide⟩) 126 (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3822_0_0v (by simp) n3822_0_0t7
private theorem n3822_0_0j8 : SpanFeatureComponent (atomOwner ⟨3822,by decide⟩) 126 (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3822_0_0v (by simp) n3822_0_0t8
private theorem n3822_0_0j9 : SpanFeatureComponent (atomOwner ⟨3822,by decide⟩) 126 (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3822_0_0v (by simp) n3822_0_0t9
private theorem n3822_0_0j4 : SpanFeatureComponent (atomOwner ⟨3822,by decide⟩) 126 (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3822_valid endpointValue3823_valid endpointPass3822_4
private theorem n3822_0_0j10 : SpanFeatureComponent (atomOwner ⟨3822,by decide⟩) 126 (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3822_valid endpointValue3823_valid endpointPass3822_10
theorem atomReplay3822 : Numerics.SpanFeatureBounds (atomOwner ⟨3822,by decide⟩) (atomSpan ⟨3822,by decide⟩) (atomLeft ⟨3822,by decide⟩) (atomRight ⟨3822,by decide⟩) := by
  have hs : atomSpan ⟨3822,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3822,by decide⟩ = (⟨1059945737,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3822,by decide⟩ = (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3822_0_0j0
  · exact n3822_0_0j1
  · exact n3822_0_0j2
  · exact n3822_0_0j3
  · exact n3822_0_0j4
  · exact n3822_0_0j5
  · exact n3822_0_0j6
  · exact n3822_0_0j7
  · exact n3822_0_0j8
  · exact n3822_0_0j9
  · exact n3822_0_0j10
private theorem n3823_0_0j0 : SpanFeatureComponent (atomOwner ⟨3823,by decide⟩) 126 (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3823_0_0v (by simp) n3823_0_0t0
private theorem n3823_0_0j1 : SpanFeatureComponent (atomOwner ⟨3823,by decide⟩) 126 (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3823_0_0v (by simp) n3823_0_0t1
private theorem n3823_0_0j2 : SpanFeatureComponent (atomOwner ⟨3823,by decide⟩) 126 (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3823_0_0v (by simp) n3823_0_0t2
private theorem n3823_0_0j3 : SpanFeatureComponent (atomOwner ⟨3823,by decide⟩) 126 (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3823_0_0v (by simp) n3823_0_0t3
private theorem n3823_0_0j5 : SpanFeatureComponent (atomOwner ⟨3823,by decide⟩) 126 (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3823_0_0v (by simp) n3823_0_0t5
private theorem n3823_0_0j6 : SpanFeatureComponent (atomOwner ⟨3823,by decide⟩) 126 (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3823_0_0v (fun _ => activeSpan126) n3823_0_0t6
private theorem n3823_0_0j7 : SpanFeatureComponent (atomOwner ⟨3823,by decide⟩) 126 (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3823_0_0v (by simp) n3823_0_0t7
private theorem n3823_0_0j8 : SpanFeatureComponent (atomOwner ⟨3823,by decide⟩) 126 (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3823_0_0v (by simp) n3823_0_0t8
private theorem n3823_0_0j9 : SpanFeatureComponent (atomOwner ⟨3823,by decide⟩) 126 (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3823_0_0v (by simp) n3823_0_0t9
private theorem n3823_0_0j4 : SpanFeatureComponent (atomOwner ⟨3823,by decide⟩) 126 (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3823_valid endpointValue3824_valid endpointPass3823_4
private theorem n3823_0_0j10 : SpanFeatureComponent (atomOwner ⟨3823,by decide⟩) 126 (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3823_valid endpointValue3824_valid endpointPass3823_10
theorem atomReplay3823 : Numerics.SpanFeatureBounds (atomOwner ⟨3823,by decide⟩) (atomSpan ⟨3823,by decide⟩) (atomLeft ⟨3823,by decide⟩) (atomRight ⟨3823,by decide⟩) := by
  have hs : atomSpan ⟨3823,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3823,by decide⟩ = (⟨3577370077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3823,by decide⟩ = (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3823_0_0j0
  · exact n3823_0_0j1
  · exact n3823_0_0j2
  · exact n3823_0_0j3
  · exact n3823_0_0j4
  · exact n3823_0_0j5
  · exact n3823_0_0j6
  · exact n3823_0_0j7
  · exact n3823_0_0j8
  · exact n3823_0_0j9
  · exact n3823_0_0j10
private theorem n3824_0_0j0 : SpanFeatureComponent (atomOwner ⟨3824,by decide⟩) 126 (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) (⟨2070299,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3824_0_0v (by simp) n3824_0_0t0
private theorem n3824_0_0j1 : SpanFeatureComponent (atomOwner ⟨3824,by decide⟩) 126 (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) (⟨2070299,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3824_0_0v (by simp) n3824_0_0t1
private theorem n3824_0_0j2 : SpanFeatureComponent (atomOwner ⟨3824,by decide⟩) 126 (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) (⟨2070299,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3824_0_0v (by simp) n3824_0_0t2
private theorem n3824_0_0j3 : SpanFeatureComponent (atomOwner ⟨3824,by decide⟩) 126 (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) (⟨2070299,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3824_0_0v (by simp) n3824_0_0t3
private theorem n3824_0_0j5 : SpanFeatureComponent (atomOwner ⟨3824,by decide⟩) 126 (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) (⟨2070299,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3824_0_0v (by simp) n3824_0_0t5
private theorem n3824_0_0j6 : SpanFeatureComponent (atomOwner ⟨3824,by decide⟩) 126 (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) (⟨2070299,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3824_0_0v (fun _ => activeSpan126) n3824_0_0t6
private theorem n3824_0_0j7 : SpanFeatureComponent (atomOwner ⟨3824,by decide⟩) 126 (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) (⟨2070299,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3824_0_0v (by simp) n3824_0_0t7
private theorem n3824_0_0j8 : SpanFeatureComponent (atomOwner ⟨3824,by decide⟩) 126 (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) (⟨2070299,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3824_0_0v (by simp) n3824_0_0t8
private theorem n3824_0_0j9 : SpanFeatureComponent (atomOwner ⟨3824,by decide⟩) 126 (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) (⟨2070299,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3824_0_0v (by simp) n3824_0_0t9
private theorem n3824_0_0j4 : SpanFeatureComponent (atomOwner ⟨3824,by decide⟩) 126 (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) (⟨2070299,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3824_valid endpointValue3825_valid endpointPass3824_4
private theorem n3824_0_0j10 : SpanFeatureComponent (atomOwner ⟨3824,by decide⟩) 126 (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) (⟨2070299,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3824_valid endpointValue3825_valid endpointPass3824_10
theorem atomReplay3824 : Numerics.SpanFeatureBounds (atomOwner ⟨3824,by decide⟩) (atomSpan ⟨3824,by decide⟩) (atomLeft ⟨3824,by decide⟩) (atomRight ⟨3824,by decide⟩) := by
  have hs : atomSpan ⟨3824,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3824,by decide⟩ = (⟨28619386777,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3824,by decide⟩ = (⟨2070299,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3824_0_0j0
  · exact n3824_0_0j1
  · exact n3824_0_0j2
  · exact n3824_0_0j3
  · exact n3824_0_0j4
  · exact n3824_0_0j5
  · exact n3824_0_0j6
  · exact n3824_0_0j7
  · exact n3824_0_0j8
  · exact n3824_0_0j9
  · exact n3824_0_0j10
private theorem n3825_0_0j0 : SpanFeatureComponent (atomOwner ⟨3825,by decide⟩) 126 (⟨2070299,3276800,by decide,by decide⟩ : ℚ) (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3825_0_0v (by simp) n3825_0_0t0
private theorem n3825_0_0j1 : SpanFeatureComponent (atomOwner ⟨3825,by decide⟩) 126 (⟨2070299,3276800,by decide,by decide⟩ : ℚ) (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3825_0_0v (by simp) n3825_0_0t1
private theorem n3825_0_0j2 : SpanFeatureComponent (atomOwner ⟨3825,by decide⟩) 126 (⟨2070299,3276800,by decide,by decide⟩ : ℚ) (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3825_0_0v (by simp) n3825_0_0t2
private theorem n3825_0_0j3 : SpanFeatureComponent (atomOwner ⟨3825,by decide⟩) 126 (⟨2070299,3276800,by decide,by decide⟩ : ℚ) (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3825_0_0v (by simp) n3825_0_0t3
private theorem n3825_0_0j5 : SpanFeatureComponent (atomOwner ⟨3825,by decide⟩) 126 (⟨2070299,3276800,by decide,by decide⟩ : ℚ) (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3825_0_0v (by simp) n3825_0_0t5
private theorem n3825_0_0j6 : SpanFeatureComponent (atomOwner ⟨3825,by decide⟩) 126 (⟨2070299,3276800,by decide,by decide⟩ : ℚ) (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3825_0_0v (fun _ => activeSpan126) n3825_0_0t6
private theorem n3825_0_0j7 : SpanFeatureComponent (atomOwner ⟨3825,by decide⟩) 126 (⟨2070299,3276800,by decide,by decide⟩ : ℚ) (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3825_0_0v (by simp) n3825_0_0t7
private theorem n3825_0_0j8 : SpanFeatureComponent (atomOwner ⟨3825,by decide⟩) 126 (⟨2070299,3276800,by decide,by decide⟩ : ℚ) (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3825_0_0v (by simp) n3825_0_0t8
private theorem n3825_0_0j9 : SpanFeatureComponent (atomOwner ⟨3825,by decide⟩) 126 (⟨2070299,3276800,by decide,by decide⟩ : ℚ) (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3825_0_0v (by simp) n3825_0_0t9
private theorem n3825_0_0j4 : SpanFeatureComponent (atomOwner ⟨3825,by decide⟩) 126 (⟨2070299,3276800,by decide,by decide⟩ : ℚ) (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3825_valid endpointValue3826_valid endpointPass3825_4
private theorem n3825_0_0j10 : SpanFeatureComponent (atomOwner ⟨3825,by decide⟩) 126 (⟨2070299,3276800,by decide,by decide⟩ : ℚ) (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3825_valid endpointValue3826_valid endpointPass3825_10
theorem atomReplay3825 : Numerics.SpanFeatureBounds (atomOwner ⟨3825,by decide⟩) (atomSpan ⟨3825,by decide⟩) (atomLeft ⟨3825,by decide⟩) (atomRight ⟨3825,by decide⟩) := by
  have hs : atomSpan ⟨3825,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3825,by decide⟩ = (⟨2070299,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3825,by decide⟩ = (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3825_0_0j0
  · exact n3825_0_0j1
  · exact n3825_0_0j2
  · exact n3825_0_0j3
  · exact n3825_0_0j4
  · exact n3825_0_0j5
  · exact n3825_0_0j6
  · exact n3825_0_0j7
  · exact n3825_0_0j8
  · exact n3825_0_0j9
  · exact n3825_0_0j10
private theorem n3826_0_0j0 : SpanFeatureComponent (atomOwner ⟨3826,by decide⟩) 126 (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3826_0_0v (by simp) n3826_0_0t0
private theorem n3826_0_0j1 : SpanFeatureComponent (atomOwner ⟨3826,by decide⟩) 126 (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3826_0_0v (by simp) n3826_0_0t1
private theorem n3826_0_0j2 : SpanFeatureComponent (atomOwner ⟨3826,by decide⟩) 126 (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3826_0_0v (by simp) n3826_0_0t2
private theorem n3826_0_0j3 : SpanFeatureComponent (atomOwner ⟨3826,by decide⟩) 126 (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3826_0_0v (by simp) n3826_0_0t3
private theorem n3826_0_0j5 : SpanFeatureComponent (atomOwner ⟨3826,by decide⟩) 126 (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3826_0_0v (by simp) n3826_0_0t5
private theorem n3826_0_0j6 : SpanFeatureComponent (atomOwner ⟨3826,by decide⟩) 126 (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3826_0_0v (fun _ => activeSpan126) n3826_0_0t6
private theorem n3826_0_0j7 : SpanFeatureComponent (atomOwner ⟨3826,by decide⟩) 126 (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3826_0_0v (by simp) n3826_0_0t7
private theorem n3826_0_0j8 : SpanFeatureComponent (atomOwner ⟨3826,by decide⟩) 126 (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3826_0_0v (by simp) n3826_0_0t8
private theorem n3826_0_0j9 : SpanFeatureComponent (atomOwner ⟨3826,by decide⟩) 126 (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3826_0_0v (by simp) n3826_0_0t9
private theorem n3826_0_0j4 : SpanFeatureComponent (atomOwner ⟨3826,by decide⟩) 126 (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3826_valid endpointValue3827_valid endpointPass3826_4
private theorem n3826_0_0j10 : SpanFeatureComponent (atomOwner ⟨3826,by decide⟩) 126 (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3826_valid endpointValue3827_valid endpointPass3826_10
theorem atomReplay3826 : Numerics.SpanFeatureBounds (atomOwner ⟨3826,by decide⟩) (atomSpan ⟨3826,by decide⟩) (atomLeft ⟨3826,by decide⟩) (atomRight ⟨3826,by decide⟩) := by
  have hs : atomSpan ⟨3826,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3826,by decide⟩ = (⟨28620240407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3826,by decide⟩ = (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3826_0_0j0
  · exact n3826_0_0j1
  · exact n3826_0_0j2
  · exact n3826_0_0j3
  · exact n3826_0_0j4
  · exact n3826_0_0j5
  · exact n3826_0_0j6
  · exact n3826_0_0j7
  · exact n3826_0_0j8
  · exact n3826_0_0j9
  · exact n3826_0_0j10
private theorem n3827_0_0j0 : SpanFeatureComponent (atomOwner ⟨3827,by decide⟩) 126 (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3827_0_0v (by simp) n3827_0_0t0
private theorem n3827_0_0j1 : SpanFeatureComponent (atomOwner ⟨3827,by decide⟩) 126 (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3827_0_0v (by simp) n3827_0_0t1
private theorem n3827_0_0j2 : SpanFeatureComponent (atomOwner ⟨3827,by decide⟩) 126 (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3827_0_0v (by simp) n3827_0_0t2
private theorem n3827_0_0j3 : SpanFeatureComponent (atomOwner ⟨3827,by decide⟩) 126 (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3827_0_0v (by simp) n3827_0_0t3
private theorem n3827_0_0j5 : SpanFeatureComponent (atomOwner ⟨3827,by decide⟩) 126 (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3827_0_0v (by simp) n3827_0_0t5
private theorem n3827_0_0j6 : SpanFeatureComponent (atomOwner ⟨3827,by decide⟩) 126 (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3827_0_0v (fun _ => activeSpan126) n3827_0_0t6
private theorem n3827_0_0j7 : SpanFeatureComponent (atomOwner ⟨3827,by decide⟩) 126 (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3827_0_0v (by simp) n3827_0_0t7
private theorem n3827_0_0j8 : SpanFeatureComponent (atomOwner ⟨3827,by decide⟩) 126 (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3827_0_0v (by simp) n3827_0_0t8
private theorem n3827_0_0j9 : SpanFeatureComponent (atomOwner ⟨3827,by decide⟩) 126 (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3827_0_0v (by simp) n3827_0_0t9
private theorem n3827_0_0j4 : SpanFeatureComponent (atomOwner ⟨3827,by decide⟩) 126 (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3827_valid endpointValue3828_valid endpointPass3827_4
private theorem n3827_0_0j10 : SpanFeatureComponent (atomOwner ⟨3827,by decide⟩) 126 (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3827_valid endpointValue3828_valid endpointPass3827_10
theorem atomReplay3827 : Numerics.SpanFeatureBounds (atomOwner ⟨3827,by decide⟩) (atomSpan ⟨3827,by decide⟩) (atomLeft ⟨3827,by decide⟩) (atomRight ⟨3827,by decide⟩) := by
  have hs : atomSpan ⟨3827,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3827,by decide⟩ = (⟨3577583483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3827,by decide⟩ = (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3827_0_0j0
  · exact n3827_0_0j1
  · exact n3827_0_0j2
  · exact n3827_0_0j3
  · exact n3827_0_0j4
  · exact n3827_0_0j5
  · exact n3827_0_0j6
  · exact n3827_0_0j7
  · exact n3827_0_0j8
  · exact n3827_0_0j9
  · exact n3827_0_0j10
private theorem n3828_0_0j0 : SpanFeatureComponent (atomOwner ⟨3828,by decide⟩) 126 (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) (⟨447211313,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3828_0_0v (by simp) n3828_0_0t0
private theorem n3828_0_0j1 : SpanFeatureComponent (atomOwner ⟨3828,by decide⟩) 126 (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) (⟨447211313,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3828_0_0v (by simp) n3828_0_0t1
private theorem n3828_0_0j2 : SpanFeatureComponent (atomOwner ⟨3828,by decide⟩) 126 (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) (⟨447211313,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3828_0_0v (by simp) n3828_0_0t2
private theorem n3828_0_0j3 : SpanFeatureComponent (atomOwner ⟨3828,by decide⟩) 126 (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) (⟨447211313,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3828_0_0v (by simp) n3828_0_0t3
private theorem n3828_0_0j5 : SpanFeatureComponent (atomOwner ⟨3828,by decide⟩) 126 (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) (⟨447211313,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3828_0_0v (by simp) n3828_0_0t5
private theorem n3828_0_0j6 : SpanFeatureComponent (atomOwner ⟨3828,by decide⟩) 126 (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) (⟨447211313,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3828_0_0v (fun _ => activeSpan126) n3828_0_0t6
private theorem n3828_0_0j7 : SpanFeatureComponent (atomOwner ⟨3828,by decide⟩) 126 (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) (⟨447211313,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3828_0_0v (by simp) n3828_0_0t7
private theorem n3828_0_0j8 : SpanFeatureComponent (atomOwner ⟨3828,by decide⟩) 126 (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) (⟨447211313,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3828_0_0v (by simp) n3828_0_0t8
private theorem n3828_0_0j9 : SpanFeatureComponent (atomOwner ⟨3828,by decide⟩) 126 (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) (⟨447211313,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3828_0_0v (by simp) n3828_0_0t9
private theorem n3828_0_0j4 : SpanFeatureComponent (atomOwner ⟨3828,by decide⟩) 126 (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) (⟨447211313,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3828_valid endpointValue3829_valid endpointPass3828_4
private theorem n3828_0_0j10 : SpanFeatureComponent (atomOwner ⟨3828,by decide⟩) 126 (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) (⟨447211313,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3828_valid endpointValue3829_valid endpointPass3828_10
theorem atomReplay3828 : Numerics.SpanFeatureBounds (atomOwner ⟨3828,by decide⟩) (atomSpan ⟨3828,by decide⟩) (atomLeft ⟨3828,by decide⟩) (atomRight ⟨3828,by decide⟩) := by
  have hs : atomSpan ⟨3828,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3828,by decide⟩ = (⟨1060040583,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3828,by decide⟩ = (⟨447211313,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3828_0_0j0
  · exact n3828_0_0j1
  · exact n3828_0_0j2
  · exact n3828_0_0j3
  · exact n3828_0_0j4
  · exact n3828_0_0j5
  · exact n3828_0_0j6
  · exact n3828_0_0j7
  · exact n3828_0_0j8
  · exact n3828_0_0j9
  · exact n3828_0_0j10
private theorem n3829_0_0j0 : SpanFeatureComponent (atomOwner ⟨3829,by decide⟩) 126 (⟨447211313,707788800,by decide,by decide⟩ : ℚ) (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3829_0_0v (by simp) n3829_0_0t0
private theorem n3829_0_0j1 : SpanFeatureComponent (atomOwner ⟨3829,by decide⟩) 126 (⟨447211313,707788800,by decide,by decide⟩ : ℚ) (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3829_0_0v (by simp) n3829_0_0t1
private theorem n3829_0_0j2 : SpanFeatureComponent (atomOwner ⟨3829,by decide⟩) 126 (⟨447211313,707788800,by decide,by decide⟩ : ℚ) (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3829_0_0v (by simp) n3829_0_0t2
private theorem n3829_0_0j3 : SpanFeatureComponent (atomOwner ⟨3829,by decide⟩) 126 (⟨447211313,707788800,by decide,by decide⟩ : ℚ) (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3829_0_0v (by simp) n3829_0_0t3
private theorem n3829_0_0j5 : SpanFeatureComponent (atomOwner ⟨3829,by decide⟩) 126 (⟨447211313,707788800,by decide,by decide⟩ : ℚ) (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3829_0_0v (by simp) n3829_0_0t5
private theorem n3829_0_0j6 : SpanFeatureComponent (atomOwner ⟨3829,by decide⟩) 126 (⟨447211313,707788800,by decide,by decide⟩ : ℚ) (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3829_0_0v (fun _ => activeSpan126) n3829_0_0t6
private theorem n3829_0_0j7 : SpanFeatureComponent (atomOwner ⟨3829,by decide⟩) 126 (⟨447211313,707788800,by decide,by decide⟩ : ℚ) (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3829_0_0v (by simp) n3829_0_0t7
private theorem n3829_0_0j8 : SpanFeatureComponent (atomOwner ⟨3829,by decide⟩) 126 (⟨447211313,707788800,by decide,by decide⟩ : ℚ) (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3829_0_0v (by simp) n3829_0_0t8
private theorem n3829_0_0j9 : SpanFeatureComponent (atomOwner ⟨3829,by decide⟩) 126 (⟨447211313,707788800,by decide,by decide⟩ : ℚ) (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3829_0_0v (by simp) n3829_0_0t9
private theorem n3829_0_0j4 : SpanFeatureComponent (atomOwner ⟨3829,by decide⟩) 126 (⟨447211313,707788800,by decide,by decide⟩ : ℚ) (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3829_valid endpointValue3830_valid endpointPass3829_4
private theorem n3829_0_0j10 : SpanFeatureComponent (atomOwner ⟨3829,by decide⟩) 126 (⟨447211313,707788800,by decide,by decide⟩ : ℚ) (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3829_valid endpointValue3830_valid endpointPass3829_10
theorem atomReplay3829 : Numerics.SpanFeatureBounds (atomOwner ⟨3829,by decide⟩) (atomSpan ⟨3829,by decide⟩) (atomLeft ⟨3829,by decide⟩) (atomRight ⟨3829,by decide⟩) := by
  have hs : atomSpan ⟨3829,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3829,by decide⟩ = (⟨447211313,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3829,by decide⟩ = (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3829_0_0j0
  · exact n3829_0_0j1
  · exact n3829_0_0j2
  · exact n3829_0_0j3
  · exact n3829_0_0j4
  · exact n3829_0_0j5
  · exact n3829_0_0j6
  · exact n3829_0_0j7
  · exact n3829_0_0j8
  · exact n3829_0_0j9
  · exact n3829_0_0j10
private theorem n3830_0_0j0 : SpanFeatureComponent (atomOwner ⟨3830,by decide⟩) 126 (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) (⟨132511027,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3830_0_0v (by simp) n3830_0_0t0
private theorem n3830_0_0j1 : SpanFeatureComponent (atomOwner ⟨3830,by decide⟩) 126 (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) (⟨132511027,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3830_0_0v (by simp) n3830_0_0t1
private theorem n3830_0_0j2 : SpanFeatureComponent (atomOwner ⟨3830,by decide⟩) 126 (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) (⟨132511027,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3830_0_0v (by simp) n3830_0_0t2
private theorem n3830_0_0j3 : SpanFeatureComponent (atomOwner ⟨3830,by decide⟩) 126 (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) (⟨132511027,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3830_0_0v (by simp) n3830_0_0t3
private theorem n3830_0_0j5 : SpanFeatureComponent (atomOwner ⟨3830,by decide⟩) 126 (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) (⟨132511027,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3830_0_0v (by simp) n3830_0_0t5
private theorem n3830_0_0j6 : SpanFeatureComponent (atomOwner ⟨3830,by decide⟩) 126 (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) (⟨132511027,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3830_0_0v (fun _ => activeSpan126) n3830_0_0t6
private theorem n3830_0_0j7 : SpanFeatureComponent (atomOwner ⟨3830,by decide⟩) 126 (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) (⟨132511027,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3830_0_0v (by simp) n3830_0_0t7
private theorem n3830_0_0j8 : SpanFeatureComponent (atomOwner ⟨3830,by decide⟩) 126 (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) (⟨132511027,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3830_0_0v (by simp) n3830_0_0t8
private theorem n3830_0_0j9 : SpanFeatureComponent (atomOwner ⟨3830,by decide⟩) 126 (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) (⟨132511027,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3830_0_0v (by simp) n3830_0_0t9
private theorem n3830_0_0j4 : SpanFeatureComponent (atomOwner ⟨3830,by decide⟩) 126 (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) (⟨132511027,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3830_valid endpointValue3831_valid endpointPass3830_4
private theorem n3830_0_0j10 : SpanFeatureComponent (atomOwner ⟨3830,by decide⟩) 126 (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) (⟨132511027,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3830_valid endpointValue3831_valid endpointPass3830_10
theorem atomReplay3830 : Numerics.SpanFeatureBounds (atomOwner ⟨3830,by decide⟩) (atomSpan ⟨3830,by decide⟩) (atomLeft ⟨3830,by decide⟩) (atomRight ⟨3830,by decide⟩) := by
  have hs : atomSpan ⟨3830,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3830,by decide⟩ = (⟨28621952731,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3830,by decide⟩ = (⟨132511027,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3830_0_0j0
  · exact n3830_0_0j1
  · exact n3830_0_0j2
  · exact n3830_0_0j3
  · exact n3830_0_0j4
  · exact n3830_0_0j5
  · exact n3830_0_0j6
  · exact n3830_0_0j7
  · exact n3830_0_0j8
  · exact n3830_0_0j9
  · exact n3830_0_0j10
private theorem n3831_0_0j0 : SpanFeatureComponent (atomOwner ⟨3831,by decide⟩) 126 (⟨132511027,209715200,by decide,by decide⟩ : ℚ) (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3831_0_0v (by simp) n3831_0_0t0
private theorem n3831_0_0j1 : SpanFeatureComponent (atomOwner ⟨3831,by decide⟩) 126 (⟨132511027,209715200,by decide,by decide⟩ : ℚ) (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3831_0_0v (by simp) n3831_0_0t1
private theorem n3831_0_0j2 : SpanFeatureComponent (atomOwner ⟨3831,by decide⟩) 126 (⟨132511027,209715200,by decide,by decide⟩ : ℚ) (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3831_0_0v (by simp) n3831_0_0t2
private theorem n3831_0_0j3 : SpanFeatureComponent (atomOwner ⟨3831,by decide⟩) 126 (⟨132511027,209715200,by decide,by decide⟩ : ℚ) (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3831_0_0v (by simp) n3831_0_0t3
private theorem n3831_0_0j5 : SpanFeatureComponent (atomOwner ⟨3831,by decide⟩) 126 (⟨132511027,209715200,by decide,by decide⟩ : ℚ) (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3831_0_0v (by simp) n3831_0_0t5
private theorem n3831_0_0j6 : SpanFeatureComponent (atomOwner ⟨3831,by decide⟩) 126 (⟨132511027,209715200,by decide,by decide⟩ : ℚ) (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3831_0_0v (fun _ => activeSpan126) n3831_0_0t6
private theorem n3831_0_0j7 : SpanFeatureComponent (atomOwner ⟨3831,by decide⟩) 126 (⟨132511027,209715200,by decide,by decide⟩ : ℚ) (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3831_0_0v (by simp) n3831_0_0t7
private theorem n3831_0_0j8 : SpanFeatureComponent (atomOwner ⟨3831,by decide⟩) 126 (⟨132511027,209715200,by decide,by decide⟩ : ℚ) (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3831_0_0v (by simp) n3831_0_0t8
private theorem n3831_0_0j9 : SpanFeatureComponent (atomOwner ⟨3831,by decide⟩) 126 (⟨132511027,209715200,by decide,by decide⟩ : ℚ) (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3831_0_0v (by simp) n3831_0_0t9
private theorem n3831_0_0j4 : SpanFeatureComponent (atomOwner ⟨3831,by decide⟩) 126 (⟨132511027,209715200,by decide,by decide⟩ : ℚ) (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3831_valid endpointValue3832_valid endpointPass3831_4
private theorem n3831_0_0j10 : SpanFeatureComponent (atomOwner ⟨3831,by decide⟩) 126 (⟨132511027,209715200,by decide,by decide⟩ : ℚ) (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3831_valid endpointValue3832_valid endpointPass3831_10
theorem atomReplay3831 : Numerics.SpanFeatureBounds (atomOwner ⟨3831,by decide⟩) (atomSpan ⟨3831,by decide⟩) (atomLeft ⟨3831,by decide⟩) (atomRight ⟨3831,by decide⟩) := by
  have hs : atomSpan ⟨3831,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3831,by decide⟩ = (⟨132511027,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3831,by decide⟩ = (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3831_0_0j0
  · exact n3831_0_0j1
  · exact n3831_0_0j2
  · exact n3831_0_0j3
  · exact n3831_0_0j4
  · exact n3831_0_0j5
  · exact n3831_0_0j6
  · exact n3831_0_0j7
  · exact n3831_0_0j8
  · exact n3831_0_0j9
  · exact n3831_0_0j10
private theorem n3832_0_0j0 : SpanFeatureComponent (atomOwner ⟨3832,by decide⟩) 126 (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) (⟨109189,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3832_0_0v (by simp) n3832_0_0t0
private theorem n3832_0_0j1 : SpanFeatureComponent (atomOwner ⟨3832,by decide⟩) 126 (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) (⟨109189,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3832_0_0v (by simp) n3832_0_0t1
private theorem n3832_0_0j2 : SpanFeatureComponent (atomOwner ⟨3832,by decide⟩) 126 (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) (⟨109189,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3832_0_0v (by simp) n3832_0_0t2
private theorem n3832_0_0j3 : SpanFeatureComponent (atomOwner ⟨3832,by decide⟩) 126 (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) (⟨109189,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3832_0_0v (by simp) n3832_0_0t3
private theorem n3832_0_0j5 : SpanFeatureComponent (atomOwner ⟨3832,by decide⟩) 126 (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) (⟨109189,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3832_0_0v (by simp) n3832_0_0t5
private theorem n3832_0_0j6 : SpanFeatureComponent (atomOwner ⟨3832,by decide⟩) 126 (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) (⟨109189,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3832_0_0v (fun _ => activeSpan126) n3832_0_0t6
private theorem n3832_0_0j7 : SpanFeatureComponent (atomOwner ⟨3832,by decide⟩) 126 (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) (⟨109189,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3832_0_0v (by simp) n3832_0_0t7
private theorem n3832_0_0j8 : SpanFeatureComponent (atomOwner ⟨3832,by decide⟩) 126 (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) (⟨109189,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3832_0_0v (by simp) n3832_0_0t8
private theorem n3832_0_0j9 : SpanFeatureComponent (atomOwner ⟨3832,by decide⟩) 126 (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) (⟨109189,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3832_0_0v (by simp) n3832_0_0t9
private theorem n3832_0_0j4 : SpanFeatureComponent (atomOwner ⟨3832,by decide⟩) 126 (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) (⟨109189,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3832_valid endpointValue3833_valid endpointPass3832_4
private theorem n3832_0_0j10 : SpanFeatureComponent (atomOwner ⟨3832,by decide⟩) 126 (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) (⟨109189,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3832_valid endpointValue3833_valid endpointPass3832_10
theorem atomReplay3832 : Numerics.SpanFeatureBounds (atomOwner ⟨3832,by decide⟩) (atomSpan ⟨3832,by decide⟩) (atomLeft ⟨3832,by decide⟩) (atomRight ⟨3832,by decide⟩) := by
  have hs : atomSpan ⟨3832,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3832,by decide⟩ = (⟨28622811329,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3832,by decide⟩ = (⟨109189,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3832_0_0j0
  · exact n3832_0_0j1
  · exact n3832_0_0j2
  · exact n3832_0_0j3
  · exact n3832_0_0j4
  · exact n3832_0_0j5
  · exact n3832_0_0j6
  · exact n3832_0_0j7
  · exact n3832_0_0j8
  · exact n3832_0_0j9
  · exact n3832_0_0j10
private theorem n3833_0_0j0 : SpanFeatureComponent (atomOwner ⟨3833,by decide⟩) 126 (⟨109189,172800,by decide,by decide⟩ : ℚ) (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3833_0_0v (by simp) n3833_0_0t0
private theorem n3833_0_0j1 : SpanFeatureComponent (atomOwner ⟨3833,by decide⟩) 126 (⟨109189,172800,by decide,by decide⟩ : ℚ) (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3833_0_0v (by simp) n3833_0_0t1
private theorem n3833_0_0j2 : SpanFeatureComponent (atomOwner ⟨3833,by decide⟩) 126 (⟨109189,172800,by decide,by decide⟩ : ℚ) (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3833_0_0v (by simp) n3833_0_0t2
private theorem n3833_0_0j3 : SpanFeatureComponent (atomOwner ⟨3833,by decide⟩) 126 (⟨109189,172800,by decide,by decide⟩ : ℚ) (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3833_0_0v (by simp) n3833_0_0t3
private theorem n3833_0_0j5 : SpanFeatureComponent (atomOwner ⟨3833,by decide⟩) 126 (⟨109189,172800,by decide,by decide⟩ : ℚ) (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3833_0_0v (by simp) n3833_0_0t5
private theorem n3833_0_0j6 : SpanFeatureComponent (atomOwner ⟨3833,by decide⟩) 126 (⟨109189,172800,by decide,by decide⟩ : ℚ) (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3833_0_0v (fun _ => activeSpan126) n3833_0_0t6
private theorem n3833_0_0j7 : SpanFeatureComponent (atomOwner ⟨3833,by decide⟩) 126 (⟨109189,172800,by decide,by decide⟩ : ℚ) (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3833_0_0v (by simp) n3833_0_0t7
private theorem n3833_0_0j8 : SpanFeatureComponent (atomOwner ⟨3833,by decide⟩) 126 (⟨109189,172800,by decide,by decide⟩ : ℚ) (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3833_0_0v (by simp) n3833_0_0t8
private theorem n3833_0_0j9 : SpanFeatureComponent (atomOwner ⟨3833,by decide⟩) 126 (⟨109189,172800,by decide,by decide⟩ : ℚ) (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3833_0_0v (by simp) n3833_0_0t9
private theorem n3833_0_0j4 : SpanFeatureComponent (atomOwner ⟨3833,by decide⟩) 126 (⟨109189,172800,by decide,by decide⟩ : ℚ) (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3833_valid endpointValue3834_valid endpointPass3833_4
private theorem n3833_0_0j10 : SpanFeatureComponent (atomOwner ⟨3833,by decide⟩) 126 (⟨109189,172800,by decide,by decide⟩ : ℚ) (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3833_valid endpointValue3834_valid endpointPass3833_10
theorem atomReplay3833 : Numerics.SpanFeatureBounds (atomOwner ⟨3833,by decide⟩) (atomSpan ⟨3833,by decide⟩) (atomLeft ⟨3833,by decide⟩) (atomRight ⟨3833,by decide⟩) := by
  have hs : atomSpan ⟨3833,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3833,by decide⟩ = (⟨109189,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3833,by decide⟩ = (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3833_0_0j0
  · exact n3833_0_0j1
  · exact n3833_0_0j2
  · exact n3833_0_0j3
  · exact n3833_0_0j4
  · exact n3833_0_0j5
  · exact n3833_0_0j6
  · exact n3833_0_0j7
  · exact n3833_0_0j8
  · exact n3833_0_0j9
  · exact n3833_0_0j10
private theorem n3834_0_0j0 : SpanFeatureComponent (atomOwner ⟨3834,by decide⟩) 126 (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3834_0_0v (by simp) n3834_0_0t0
private theorem n3834_0_0j1 : SpanFeatureComponent (atomOwner ⟨3834,by decide⟩) 126 (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3834_0_0v (by simp) n3834_0_0t1
private theorem n3834_0_0j2 : SpanFeatureComponent (atomOwner ⟨3834,by decide⟩) 126 (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3834_0_0v (by simp) n3834_0_0t2
private theorem n3834_0_0j3 : SpanFeatureComponent (atomOwner ⟨3834,by decide⟩) 126 (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3834_0_0v (by simp) n3834_0_0t3
private theorem n3834_0_0j5 : SpanFeatureComponent (atomOwner ⟨3834,by decide⟩) 126 (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3834_0_0v (by simp) n3834_0_0t5
private theorem n3834_0_0j6 : SpanFeatureComponent (atomOwner ⟨3834,by decide⟩) 126 (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3834_0_0v (fun _ => activeSpan126) n3834_0_0t6
private theorem n3834_0_0j7 : SpanFeatureComponent (atomOwner ⟨3834,by decide⟩) 126 (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3834_0_0v (by simp) n3834_0_0t7
private theorem n3834_0_0j8 : SpanFeatureComponent (atomOwner ⟨3834,by decide⟩) 126 (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3834_0_0v (by simp) n3834_0_0t8
private theorem n3834_0_0j9 : SpanFeatureComponent (atomOwner ⟨3834,by decide⟩) 126 (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3834_0_0v (by simp) n3834_0_0t9
private theorem n3834_0_0j4 : SpanFeatureComponent (atomOwner ⟨3834,by decide⟩) 126 (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3834_valid endpointValue3835_valid endpointPass3834_4
private theorem n3834_0_0j10 : SpanFeatureComponent (atomOwner ⟨3834,by decide⟩) 126 (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3834_valid endpointValue3835_valid endpointPass3834_10
theorem atomReplay3834 : Numerics.SpanFeatureBounds (atomOwner ⟨3834,by decide⟩) (atomSpan ⟨3834,by decide⟩) (atomLeft ⟨3834,by decide⟩) (atomRight ⟨3834,by decide⟩) := by
  have hs : atomSpan ⟨3834,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3834,by decide⟩ = (⟨1060135981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3834,by decide⟩ = (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3834_0_0j0
  · exact n3834_0_0j1
  · exact n3834_0_0j2
  · exact n3834_0_0j3
  · exact n3834_0_0j4
  · exact n3834_0_0j5
  · exact n3834_0_0j6
  · exact n3834_0_0j7
  · exact n3834_0_0j8
  · exact n3834_0_0j9
  · exact n3834_0_0j10
private theorem n3835_0_0j0 : SpanFeatureComponent (atomOwner ⟨3835,by decide⟩) 126 (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3835_0_0v (by simp) n3835_0_0t0
private theorem n3835_0_0j1 : SpanFeatureComponent (atomOwner ⟨3835,by decide⟩) 126 (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3835_0_0v (by simp) n3835_0_0t1
private theorem n3835_0_0j2 : SpanFeatureComponent (atomOwner ⟨3835,by decide⟩) 126 (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3835_0_0v (by simp) n3835_0_0t2
private theorem n3835_0_0j3 : SpanFeatureComponent (atomOwner ⟨3835,by decide⟩) 126 (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3835_0_0v (by simp) n3835_0_0t3
private theorem n3835_0_0j5 : SpanFeatureComponent (atomOwner ⟨3835,by decide⟩) 126 (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3835_0_0v (by simp) n3835_0_0t5
private theorem n3835_0_0j6 : SpanFeatureComponent (atomOwner ⟨3835,by decide⟩) 126 (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3835_0_0v (fun _ => activeSpan126) n3835_0_0t6
private theorem n3835_0_0j7 : SpanFeatureComponent (atomOwner ⟨3835,by decide⟩) 126 (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3835_0_0v (by simp) n3835_0_0t7
private theorem n3835_0_0j8 : SpanFeatureComponent (atomOwner ⟨3835,by decide⟩) 126 (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3835_0_0v (by simp) n3835_0_0t8
private theorem n3835_0_0j9 : SpanFeatureComponent (atomOwner ⟨3835,by decide⟩) 126 (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3835_0_0v (by simp) n3835_0_0t9
private theorem n3835_0_0j4 : SpanFeatureComponent (atomOwner ⟨3835,by decide⟩) 126 (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3835_valid endpointValue3836_valid endpointPass3835_4
private theorem n3835_0_0j10 : SpanFeatureComponent (atomOwner ⟨3835,by decide⟩) 126 (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3835_valid endpointValue3836_valid endpointPass3835_10
theorem atomReplay3835 : Numerics.SpanFeatureBounds (atomOwner ⟨3835,by decide⟩) (atomSpan ⟨3835,by decide⟩) (atomLeft ⟨3835,by decide⟩) (atomRight ⟨3835,by decide⟩) := by
  have hs : atomSpan ⟨3835,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3835,by decide⟩ = (⟨3578012767,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3835,by decide⟩ = (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3835_0_0j0
  · exact n3835_0_0j1
  · exact n3835_0_0j2
  · exact n3835_0_0j3
  · exact n3835_0_0j4
  · exact n3835_0_0j5
  · exact n3835_0_0j6
  · exact n3835_0_0j7
  · exact n3835_0_0j8
  · exact n3835_0_0j9
  · exact n3835_0_0j10
private theorem n3836_0_0j0 : SpanFeatureComponent (atomOwner ⟨3836,by decide⟩) 126 (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) (⟨16565373,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3836_0_0v (by simp) n3836_0_0t0
private theorem n3836_0_0j1 : SpanFeatureComponent (atomOwner ⟨3836,by decide⟩) 126 (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) (⟨16565373,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3836_0_0v (by simp) n3836_0_0t1
private theorem n3836_0_0j2 : SpanFeatureComponent (atomOwner ⟨3836,by decide⟩) 126 (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) (⟨16565373,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3836_0_0v (by simp) n3836_0_0t2
private theorem n3836_0_0j3 : SpanFeatureComponent (atomOwner ⟨3836,by decide⟩) 126 (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) (⟨16565373,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3836_0_0v (by simp) n3836_0_0t3
private theorem n3836_0_0j5 : SpanFeatureComponent (atomOwner ⟨3836,by decide⟩) 126 (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) (⟨16565373,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3836_0_0v (by simp) n3836_0_0t5
private theorem n3836_0_0j6 : SpanFeatureComponent (atomOwner ⟨3836,by decide⟩) 126 (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) (⟨16565373,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3836_0_0v (fun _ => activeSpan126) n3836_0_0t6
private theorem n3836_0_0j7 : SpanFeatureComponent (atomOwner ⟨3836,by decide⟩) 126 (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) (⟨16565373,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3836_0_0v (by simp) n3836_0_0t7
private theorem n3836_0_0j8 : SpanFeatureComponent (atomOwner ⟨3836,by decide⟩) 126 (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) (⟨16565373,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3836_0_0v (by simp) n3836_0_0t8
private theorem n3836_0_0j9 : SpanFeatureComponent (atomOwner ⟨3836,by decide⟩) 126 (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) (⟨16565373,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3836_0_0v (by simp) n3836_0_0t9
private theorem n3836_0_0j4 : SpanFeatureComponent (atomOwner ⟨3836,by decide⟩) 126 (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) (⟨16565373,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3836_valid endpointValue3837_valid endpointPass3836_4
private theorem n3836_0_0j10 : SpanFeatureComponent (atomOwner ⟨3836,by decide⟩) 126 (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) (⟨16565373,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3836_valid endpointValue3837_valid endpointPass3836_10
theorem atomReplay3836 : Numerics.SpanFeatureBounds (atomOwner ⟨3836,by decide⟩) (atomSpan ⟨3836,by decide⟩) (atomLeft ⟨3836,by decide⟩) (atomRight ⟨3836,by decide⟩) := by
  have hs : atomSpan ⟨3836,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3836,by decide⟩ = (⟨28624533157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3836,by decide⟩ = (⟨16565373,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3836_0_0j0
  · exact n3836_0_0j1
  · exact n3836_0_0j2
  · exact n3836_0_0j3
  · exact n3836_0_0j4
  · exact n3836_0_0j5
  · exact n3836_0_0j6
  · exact n3836_0_0j7
  · exact n3836_0_0j8
  · exact n3836_0_0j9
  · exact n3836_0_0j10
private theorem n3837_0_0j0 : SpanFeatureComponent (atomOwner ⟨3837,by decide⟩) 126 (⟨16565373,26214400,by decide,by decide⟩ : ℚ) (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3837_0_0v (by simp) n3837_0_0t0
private theorem n3837_0_0j1 : SpanFeatureComponent (atomOwner ⟨3837,by decide⟩) 126 (⟨16565373,26214400,by decide,by decide⟩ : ℚ) (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3837_0_0v (by simp) n3837_0_0t1
private theorem n3837_0_0j2 : SpanFeatureComponent (atomOwner ⟨3837,by decide⟩) 126 (⟨16565373,26214400,by decide,by decide⟩ : ℚ) (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3837_0_0v (by simp) n3837_0_0t2
private theorem n3837_0_0j3 : SpanFeatureComponent (atomOwner ⟨3837,by decide⟩) 126 (⟨16565373,26214400,by decide,by decide⟩ : ℚ) (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3837_0_0v (by simp) n3837_0_0t3
private theorem n3837_0_0j5 : SpanFeatureComponent (atomOwner ⟨3837,by decide⟩) 126 (⟨16565373,26214400,by decide,by decide⟩ : ℚ) (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3837_0_0v (by simp) n3837_0_0t5
private theorem n3837_0_0j6 : SpanFeatureComponent (atomOwner ⟨3837,by decide⟩) 126 (⟨16565373,26214400,by decide,by decide⟩ : ℚ) (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3837_0_0v (fun _ => activeSpan126) n3837_0_0t6
private theorem n3837_0_0j7 : SpanFeatureComponent (atomOwner ⟨3837,by decide⟩) 126 (⟨16565373,26214400,by decide,by decide⟩ : ℚ) (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3837_0_0v (by simp) n3837_0_0t7
private theorem n3837_0_0j8 : SpanFeatureComponent (atomOwner ⟨3837,by decide⟩) 126 (⟨16565373,26214400,by decide,by decide⟩ : ℚ) (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3837_0_0v (by simp) n3837_0_0t8
private theorem n3837_0_0j9 : SpanFeatureComponent (atomOwner ⟨3837,by decide⟩) 126 (⟨16565373,26214400,by decide,by decide⟩ : ℚ) (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3837_0_0v (by simp) n3837_0_0t9
private theorem n3837_0_0j4 : SpanFeatureComponent (atomOwner ⟨3837,by decide⟩) 126 (⟨16565373,26214400,by decide,by decide⟩ : ℚ) (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3837_valid endpointValue3838_valid endpointPass3837_4
private theorem n3837_0_0j10 : SpanFeatureComponent (atomOwner ⟨3837,by decide⟩) 126 (⟨16565373,26214400,by decide,by decide⟩ : ℚ) (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3837_valid endpointValue3838_valid endpointPass3837_10
theorem atomReplay3837 : Numerics.SpanFeatureBounds (atomOwner ⟨3837,by decide⟩) (atomSpan ⟨3837,by decide⟩) (atomLeft ⟨3837,by decide⟩) (atomRight ⟨3837,by decide⟩) := by
  have hs : atomSpan ⟨3837,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3837,by decide⟩ = (⟨16565373,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3837,by decide⟩ = (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3837_0_0j0
  · exact n3837_0_0j1
  · exact n3837_0_0j2
  · exact n3837_0_0j3
  · exact n3837_0_0j4
  · exact n3837_0_0j5
  · exact n3837_0_0j6
  · exact n3837_0_0j7
  · exact n3837_0_0j8
  · exact n3837_0_0j9
  · exact n3837_0_0j10
private theorem n3838_0_0j0 : SpanFeatureComponent (atomOwner ⟨3838,by decide⟩) 126 (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3838_0_0v (by simp) n3838_0_0t0
private theorem n3838_0_0j1 : SpanFeatureComponent (atomOwner ⟨3838,by decide⟩) 126 (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3838_0_0v (by simp) n3838_0_0t1
private theorem n3838_0_0j2 : SpanFeatureComponent (atomOwner ⟨3838,by decide⟩) 126 (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3838_0_0v (by simp) n3838_0_0t2
private theorem n3838_0_0j3 : SpanFeatureComponent (atomOwner ⟨3838,by decide⟩) 126 (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3838_0_0v (by simp) n3838_0_0t3
private theorem n3838_0_0j5 : SpanFeatureComponent (atomOwner ⟨3838,by decide⟩) 126 (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3838_0_0v (by simp) n3838_0_0t5
private theorem n3838_0_0j6 : SpanFeatureComponent (atomOwner ⟨3838,by decide⟩) 126 (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3838_0_0v (fun _ => activeSpan126) n3838_0_0t6
private theorem n3838_0_0j7 : SpanFeatureComponent (atomOwner ⟨3838,by decide⟩) 126 (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3838_0_0v (by simp) n3838_0_0t7
private theorem n3838_0_0j8 : SpanFeatureComponent (atomOwner ⟨3838,by decide⟩) 126 (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3838_0_0v (by simp) n3838_0_0t8
private theorem n3838_0_0j9 : SpanFeatureComponent (atomOwner ⟨3838,by decide⟩) 126 (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3838_0_0v (by simp) n3838_0_0t9
private theorem n3838_0_0j4 : SpanFeatureComponent (atomOwner ⟨3838,by decide⟩) 126 (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3838_valid endpointValue3839_valid endpointPass3838_4
private theorem n3838_0_0j10 : SpanFeatureComponent (atomOwner ⟨3838,by decide⟩) 126 (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3838_valid endpointValue3839_valid endpointPass3838_10
theorem atomReplay3838 : Numerics.SpanFeatureBounds (atomOwner ⟨3838,by decide⟩) (atomSpan ⟨3838,by decide⟩) (atomLeft ⟨3838,by decide⟩) (atomRight ⟨3838,by decide⟩) := by
  have hs : atomSpan ⟨3838,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3838,by decide⟩ = (⟨28625396291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3838,by decide⟩ = (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3838_0_0j0
  · exact n3838_0_0j1
  · exact n3838_0_0j2
  · exact n3838_0_0j3
  · exact n3838_0_0j4
  · exact n3838_0_0j5
  · exact n3838_0_0j6
  · exact n3838_0_0j7
  · exact n3838_0_0j8
  · exact n3838_0_0j9
  · exact n3838_0_0j10
private theorem n3839_0_0j0 : SpanFeatureComponent (atomOwner ⟨3839,by decide⟩) 126 (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3839_0_0v (by simp) n3839_0_0t0
private theorem n3839_0_0j1 : SpanFeatureComponent (atomOwner ⟨3839,by decide⟩) 126 (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3839_0_0v (by simp) n3839_0_0t1
private theorem n3839_0_0j2 : SpanFeatureComponent (atomOwner ⟨3839,by decide⟩) 126 (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3839_0_0v (by simp) n3839_0_0t2
private theorem n3839_0_0j3 : SpanFeatureComponent (atomOwner ⟨3839,by decide⟩) 126 (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3839_0_0v (by simp) n3839_0_0t3
private theorem n3839_0_0j5 : SpanFeatureComponent (atomOwner ⟨3839,by decide⟩) 126 (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3839_0_0v (by simp) n3839_0_0t5
private theorem n3839_0_0j6 : SpanFeatureComponent (atomOwner ⟨3839,by decide⟩) 126 (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3839_0_0v (fun _ => activeSpan126) n3839_0_0t6
private theorem n3839_0_0j7 : SpanFeatureComponent (atomOwner ⟨3839,by decide⟩) 126 (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3839_0_0v (by simp) n3839_0_0t7
private theorem n3839_0_0j8 : SpanFeatureComponent (atomOwner ⟨3839,by decide⟩) 126 (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3839_0_0v (by simp) n3839_0_0t8
private theorem n3839_0_0j9 : SpanFeatureComponent (atomOwner ⟨3839,by decide⟩) 126 (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3839_0_0v (by simp) n3839_0_0t9
private theorem n3839_0_0j4 : SpanFeatureComponent (atomOwner ⟨3839,by decide⟩) 126 (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3839_valid endpointValue3840_valid endpointPass3839_4
private theorem n3839_0_0j10 : SpanFeatureComponent (atomOwner ⟨3839,by decide⟩) 126 (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3839_valid endpointValue3840_valid endpointPass3839_10
theorem atomReplay3839 : Numerics.SpanFeatureBounds (atomOwner ⟨3839,by decide⟩) (atomSpan ⟨3839,by decide⟩) (atomLeft ⟨3839,by decide⟩) (atomRight ⟨3839,by decide⟩) := by
  have hs : atomSpan ⟨3839,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3839,by decide⟩ = (⟨3578228549,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3839,by decide⟩ = (⟨1060231883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3839_0_0j0
  · exact n3839_0_0j1
  · exact n3839_0_0j2
  · exact n3839_0_0j3
  · exact n3839_0_0j4
  · exact n3839_0_0j5
  · exact n3839_0_0j6
  · exact n3839_0_0j7
  · exact n3839_0_0j8
  · exact n3839_0_0j9
  · exact n3839_0_0j10

theorem replayPart119 : CoversIndices AtomReplayed 3808 3840 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3808 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3808
  · intro h
    exact atomReplay3809
  · intro h
    exact atomReplay3810
  · intro h
    exact atomReplay3811
  · intro h
    exact atomReplay3812
  · intro h
    exact atomReplay3813
  · intro h
    exact atomReplay3814
  · intro h
    exact atomReplay3815
  · intro h
    exact atomReplay3816
  · intro h
    exact atomReplay3817
  · intro h
    exact atomReplay3818
  · intro h
    exact atomReplay3819
  · intro h
    exact atomReplay3820
  · intro h
    exact atomReplay3821
  · intro h
    exact atomReplay3822
  · intro h
    exact atomReplay3823
  · intro h
    exact atomReplay3824
  · intro h
    exact atomReplay3825
  · intro h
    exact atomReplay3826
  · intro h
    exact atomReplay3827
  · intro h
    exact atomReplay3828
  · intro h
    exact atomReplay3829
  · intro h
    exact atomReplay3830
  · intro h
    exact atomReplay3831
  · intro h
    exact atomReplay3832
  · intro h
    exact atomReplay3833
  · intro h
    exact atomReplay3834
  · intro h
    exact atomReplay3835
  · intro h
    exact atomReplay3836
  · intro h
    exact atomReplay3837
  · intro h
    exact atomReplay3838
  · intro h
    exact atomReplay3839
end Frankl.CertificateFeature
