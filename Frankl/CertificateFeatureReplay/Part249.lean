import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part249
import Frankl.CertificateFeatureReplay.Part247
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7968_0_0j0 : SpanFeatureComponent (atomOwner ⟨7968,by decide⟩) 132 (⟨94129207,141557760,by decide,by decide⟩ : ℚ) (⟨58831469,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7968_0_0v (by simp) n7968_0_0t0
private theorem n7968_0_0j1 : SpanFeatureComponent (atomOwner ⟨7968,by decide⟩) 132 (⟨94129207,141557760,by decide,by decide⟩ : ℚ) (⟨58831469,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7968_0_0v (by simp) n7968_0_0t1
private theorem n7968_0_0j2 : SpanFeatureComponent (atomOwner ⟨7968,by decide⟩) 132 (⟨94129207,141557760,by decide,by decide⟩ : ℚ) (⟨58831469,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7968_0_0v (by simp) n7968_0_0t2
private theorem n7968_0_0j3 : SpanFeatureComponent (atomOwner ⟨7968,by decide⟩) 132 (⟨94129207,141557760,by decide,by decide⟩ : ℚ) (⟨58831469,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7968_0_0v (by simp) n7968_0_0t3
private theorem n7968_0_0j5 : SpanFeatureComponent (atomOwner ⟨7968,by decide⟩) 132 (⟨94129207,141557760,by decide,by decide⟩ : ℚ) (⟨58831469,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7968_0_0v (by simp) n7968_0_0t5
private theorem n7968_0_0j6 : SpanFeatureComponent (atomOwner ⟨7968,by decide⟩) 132 (⟨94129207,141557760,by decide,by decide⟩ : ℚ) (⟨58831469,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7968_0_0v (fun _ => activeSpan132) n7968_0_0t6
private theorem n7968_0_0j7 : SpanFeatureComponent (atomOwner ⟨7968,by decide⟩) 132 (⟨94129207,141557760,by decide,by decide⟩ : ℚ) (⟨58831469,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7968_0_0v (by simp) n7968_0_0t7
private theorem n7968_0_0j8 : SpanFeatureComponent (atomOwner ⟨7968,by decide⟩) 132 (⟨94129207,141557760,by decide,by decide⟩ : ℚ) (⟨58831469,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7968_0_0v (by simp) n7968_0_0t8
private theorem n7968_0_0j9 : SpanFeatureComponent (atomOwner ⟨7968,by decide⟩) 132 (⟨94129207,141557760,by decide,by decide⟩ : ℚ) (⟨58831469,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7968_0_0v (by simp) n7968_0_0t9
private theorem n7968_0_0j4 : SpanFeatureComponent (atomOwner ⟨7968,by decide⟩) 132 (⟨94129207,141557760,by decide,by decide⟩ : ℚ) (⟨58831469,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7968_valid endpointValue7969_valid endpointPass7968_4
private theorem n7968_0_0j10 : SpanFeatureComponent (atomOwner ⟨7968,by decide⟩) 132 (⟨94129207,141557760,by decide,by decide⟩ : ℚ) (⟨58831469,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7968_valid endpointValue7969_valid endpointPass7968_10
theorem atomReplay7968 : Numerics.SpanFeatureBounds (atomOwner ⟨7968,by decide⟩) (atomSpan ⟨7968,by decide⟩) (atomLeft ⟨7968,by decide⟩) (atomRight ⟨7968,by decide⟩) := by
  have hs : atomSpan ⟨7968,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7968,by decide⟩ = (⟨94129207,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7968,by decide⟩ = (⟨58831469,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7968_0_0j0
  · exact n7968_0_0j1
  · exact n7968_0_0j2
  · exact n7968_0_0j3
  · exact n7968_0_0j4
  · exact n7968_0_0j5
  · exact n7968_0_0j6
  · exact n7968_0_0j7
  · exact n7968_0_0j8
  · exact n7968_0_0j9
  · exact n7968_0_0j10
private theorem n7969_0_0j0 : SpanFeatureComponent (atomOwner ⟨7969,by decide⟩) 132 (⟨58831469,88473600,by decide,by decide⟩ : ℚ) (⟨919261,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7969_0_0v (by simp) n7969_0_0t0
private theorem n7969_0_0j1 : SpanFeatureComponent (atomOwner ⟨7969,by decide⟩) 132 (⟨58831469,88473600,by decide,by decide⟩ : ℚ) (⟨919261,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7969_0_0v (by simp) n7969_0_0t1
private theorem n7969_0_0j2 : SpanFeatureComponent (atomOwner ⟨7969,by decide⟩) 132 (⟨58831469,88473600,by decide,by decide⟩ : ℚ) (⟨919261,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7969_0_0v (by simp) n7969_0_0t2
private theorem n7969_0_0j3 : SpanFeatureComponent (atomOwner ⟨7969,by decide⟩) 132 (⟨58831469,88473600,by decide,by decide⟩ : ℚ) (⟨919261,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7969_0_0v (by simp) n7969_0_0t3
private theorem n7969_0_0j5 : SpanFeatureComponent (atomOwner ⟨7969,by decide⟩) 132 (⟨58831469,88473600,by decide,by decide⟩ : ℚ) (⟨919261,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7969_0_0v (by simp) n7969_0_0t5
private theorem n7969_0_0j6 : SpanFeatureComponent (atomOwner ⟨7969,by decide⟩) 132 (⟨58831469,88473600,by decide,by decide⟩ : ℚ) (⟨919261,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7969_0_0v (fun _ => activeSpan132) n7969_0_0t6
private theorem n7969_0_0j7 : SpanFeatureComponent (atomOwner ⟨7969,by decide⟩) 132 (⟨58831469,88473600,by decide,by decide⟩ : ℚ) (⟨919261,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7969_0_0v (by simp) n7969_0_0t7
private theorem n7969_0_0j8 : SpanFeatureComponent (atomOwner ⟨7969,by decide⟩) 132 (⟨58831469,88473600,by decide,by decide⟩ : ℚ) (⟨919261,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7969_0_0v (by simp) n7969_0_0t8
private theorem n7969_0_0j9 : SpanFeatureComponent (atomOwner ⟨7969,by decide⟩) 132 (⟨58831469,88473600,by decide,by decide⟩ : ℚ) (⟨919261,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7969_0_0v (by simp) n7969_0_0t9
private theorem n7969_0_0j4 : SpanFeatureComponent (atomOwner ⟨7969,by decide⟩) 132 (⟨58831469,88473600,by decide,by decide⟩ : ℚ) (⟨919261,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7969_valid endpointValue7970_valid endpointPass7969_4
private theorem n7969_0_0j10 : SpanFeatureComponent (atomOwner ⟨7969,by decide⟩) 132 (⟨58831469,88473600,by decide,by decide⟩ : ℚ) (⟨919261,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7969_valid endpointValue7970_valid endpointPass7969_10
theorem atomReplay7969 : Numerics.SpanFeatureBounds (atomOwner ⟨7969,by decide⟩) (atomSpan ⟨7969,by decide⟩) (atomLeft ⟨7969,by decide⟩) (atomRight ⟨7969,by decide⟩) := by
  have hs : atomSpan ⟨7969,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7969,by decide⟩ = (⟨58831469,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7969,by decide⟩ = (⟨919261,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7969_0_0j0
  · exact n7969_0_0j1
  · exact n7969_0_0j2
  · exact n7969_0_0j3
  · exact n7969_0_0j4
  · exact n7969_0_0j5
  · exact n7969_0_0j6
  · exact n7969_0_0j7
  · exact n7969_0_0j8
  · exact n7969_0_0j9
  · exact n7969_0_0j10
private theorem n7970_0_0j0 : SpanFeatureComponent (atomOwner ⟨7970,by decide⟩) 132 (⟨919261,1382400,by decide,by decide⟩ : ℚ) (⟨87161,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7970_0_0v (by simp) n7970_0_0t0
private theorem n7970_0_0j1 : SpanFeatureComponent (atomOwner ⟨7970,by decide⟩) 132 (⟨919261,1382400,by decide,by decide⟩ : ℚ) (⟨87161,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7970_0_0v (by simp) n7970_0_0t1
private theorem n7970_0_0j2 : SpanFeatureComponent (atomOwner ⟨7970,by decide⟩) 132 (⟨919261,1382400,by decide,by decide⟩ : ℚ) (⟨87161,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7970_0_0v (by simp) n7970_0_0t2
private theorem n7970_0_0j3 : SpanFeatureComponent (atomOwner ⟨7970,by decide⟩) 132 (⟨919261,1382400,by decide,by decide⟩ : ℚ) (⟨87161,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7970_0_0v (by simp) n7970_0_0t3
private theorem n7970_0_0j5 : SpanFeatureComponent (atomOwner ⟨7970,by decide⟩) 132 (⟨919261,1382400,by decide,by decide⟩ : ℚ) (⟨87161,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7970_0_0v (by simp) n7970_0_0t5
private theorem n7970_0_0j6 : SpanFeatureComponent (atomOwner ⟨7970,by decide⟩) 132 (⟨919261,1382400,by decide,by decide⟩ : ℚ) (⟨87161,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7970_0_0v (fun _ => activeSpan132) n7970_0_0t6
private theorem n7970_0_0j7 : SpanFeatureComponent (atomOwner ⟨7970,by decide⟩) 132 (⟨919261,1382400,by decide,by decide⟩ : ℚ) (⟨87161,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7970_0_0v (by simp) n7970_0_0t7
private theorem n7970_0_0j8 : SpanFeatureComponent (atomOwner ⟨7970,by decide⟩) 132 (⟨919261,1382400,by decide,by decide⟩ : ℚ) (⟨87161,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7970_0_0v (by simp) n7970_0_0t8
private theorem n7970_0_0j9 : SpanFeatureComponent (atomOwner ⟨7970,by decide⟩) 132 (⟨919261,1382400,by decide,by decide⟩ : ℚ) (⟨87161,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7970_0_0v (by simp) n7970_0_0t9
private theorem n7970_0_0j4 : SpanFeatureComponent (atomOwner ⟨7970,by decide⟩) 132 (⟨919261,1382400,by decide,by decide⟩ : ℚ) (⟨87161,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7970_valid endpointValue7971_valid endpointPass7970_4
private theorem n7970_0_0j10 : SpanFeatureComponent (atomOwner ⟨7970,by decide⟩) 132 (⟨919261,1382400,by decide,by decide⟩ : ℚ) (⟨87161,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7970_valid endpointValue7971_valid endpointPass7970_10
theorem atomReplay7970 : Numerics.SpanFeatureBounds (atomOwner ⟨7970,by decide⟩) (atomSpan ⟨7970,by decide⟩) (atomLeft ⟨7970,by decide⟩) (atomRight ⟨7970,by decide⟩) := by
  have hs : atomSpan ⟨7970,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7970,by decide⟩ = (⟨919261,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7970,by decide⟩ = (⟨87161,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7970_0_0j0
  · exact n7970_0_0j1
  · exact n7970_0_0j2
  · exact n7970_0_0j3
  · exact n7970_0_0j4
  · exact n7970_0_0j5
  · exact n7970_0_0j6
  · exact n7970_0_0j7
  · exact n7970_0_0j8
  · exact n7970_0_0j9
  · exact n7970_0_0j10
private theorem n7971_0_0j0 : SpanFeatureComponent (atomOwner ⟨7971,by decide⟩) 132 (⟨87161,131072,by decide,by decide⟩ : ℚ) (⟨7354297,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7971_0_0v (by simp) n7971_0_0t0
private theorem n7971_0_0j1 : SpanFeatureComponent (atomOwner ⟨7971,by decide⟩) 132 (⟨87161,131072,by decide,by decide⟩ : ℚ) (⟨7354297,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7971_0_0v (by simp) n7971_0_0t1
private theorem n7971_0_0j2 : SpanFeatureComponent (atomOwner ⟨7971,by decide⟩) 132 (⟨87161,131072,by decide,by decide⟩ : ℚ) (⟨7354297,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7971_0_0v (by simp) n7971_0_0t2
private theorem n7971_0_0j3 : SpanFeatureComponent (atomOwner ⟨7971,by decide⟩) 132 (⟨87161,131072,by decide,by decide⟩ : ℚ) (⟨7354297,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7971_0_0v (by simp) n7971_0_0t3
private theorem n7971_0_0j5 : SpanFeatureComponent (atomOwner ⟨7971,by decide⟩) 132 (⟨87161,131072,by decide,by decide⟩ : ℚ) (⟨7354297,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7971_0_0v (by simp) n7971_0_0t5
private theorem n7971_0_0j6 : SpanFeatureComponent (atomOwner ⟨7971,by decide⟩) 132 (⟨87161,131072,by decide,by decide⟩ : ℚ) (⟨7354297,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7971_0_0v (fun _ => activeSpan132) n7971_0_0t6
private theorem n7971_0_0j7 : SpanFeatureComponent (atomOwner ⟨7971,by decide⟩) 132 (⟨87161,131072,by decide,by decide⟩ : ℚ) (⟨7354297,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7971_0_0v (by simp) n7971_0_0t7
private theorem n7971_0_0j8 : SpanFeatureComponent (atomOwner ⟨7971,by decide⟩) 132 (⟨87161,131072,by decide,by decide⟩ : ℚ) (⟨7354297,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7971_0_0v (by simp) n7971_0_0t8
private theorem n7971_0_0j9 : SpanFeatureComponent (atomOwner ⟨7971,by decide⟩) 132 (⟨87161,131072,by decide,by decide⟩ : ℚ) (⟨7354297,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7971_0_0v (by simp) n7971_0_0t9
private theorem n7971_0_0j4 : SpanFeatureComponent (atomOwner ⟨7971,by decide⟩) 132 (⟨87161,131072,by decide,by decide⟩ : ℚ) (⟨7354297,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7971_valid endpointValue7972_valid endpointPass7971_4
private theorem n7971_0_0j10 : SpanFeatureComponent (atomOwner ⟨7971,by decide⟩) 132 (⟨87161,131072,by decide,by decide⟩ : ℚ) (⟨7354297,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7971_valid endpointValue7972_valid endpointPass7971_10
theorem atomReplay7971 : Numerics.SpanFeatureBounds (atomOwner ⟨7971,by decide⟩) (atomSpan ⟨7971,by decide⟩) (atomLeft ⟨7971,by decide⟩) (atomRight ⟨7971,by decide⟩) := by
  have hs : atomSpan ⟨7971,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7971,by decide⟩ = (⟨87161,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7971,by decide⟩ = (⟨7354297,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7971_0_0j0
  · exact n7971_0_0j1
  · exact n7971_0_0j2
  · exact n7971_0_0j3
  · exact n7971_0_0j4
  · exact n7971_0_0j5
  · exact n7971_0_0j6
  · exact n7971_0_0j7
  · exact n7971_0_0j8
  · exact n7971_0_0j9
  · exact n7971_0_0j10
private theorem n7972_0_0j0 : SpanFeatureComponent (atomOwner ⟨7972,by decide⟩) 132 (⟨7354297,11059200,by decide,by decide⟩ : ℚ) (⟨133,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7972_0_0v (by simp) n7972_0_0t0
private theorem n7972_0_0j1 : SpanFeatureComponent (atomOwner ⟨7972,by decide⟩) 132 (⟨7354297,11059200,by decide,by decide⟩ : ℚ) (⟨133,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7972_0_0v (by simp) n7972_0_0t1
private theorem n7972_0_0j2 : SpanFeatureComponent (atomOwner ⟨7972,by decide⟩) 132 (⟨7354297,11059200,by decide,by decide⟩ : ℚ) (⟨133,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7972_0_0v (by simp) n7972_0_0t2
private theorem n7972_0_0j3 : SpanFeatureComponent (atomOwner ⟨7972,by decide⟩) 132 (⟨7354297,11059200,by decide,by decide⟩ : ℚ) (⟨133,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7972_0_0v (by simp) n7972_0_0t3
private theorem n7972_0_0j5 : SpanFeatureComponent (atomOwner ⟨7972,by decide⟩) 132 (⟨7354297,11059200,by decide,by decide⟩ : ℚ) (⟨133,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7972_0_0v (by simp) n7972_0_0t5
private theorem n7972_0_0j6 : SpanFeatureComponent (atomOwner ⟨7972,by decide⟩) 132 (⟨7354297,11059200,by decide,by decide⟩ : ℚ) (⟨133,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7972_0_0v (fun _ => activeSpan132) n7972_0_0t6
private theorem n7972_0_0j7 : SpanFeatureComponent (atomOwner ⟨7972,by decide⟩) 132 (⟨7354297,11059200,by decide,by decide⟩ : ℚ) (⟨133,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7972_0_0v (by simp) n7972_0_0t7
private theorem n7972_0_0j8 : SpanFeatureComponent (atomOwner ⟨7972,by decide⟩) 132 (⟨7354297,11059200,by decide,by decide⟩ : ℚ) (⟨133,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7972_0_0v (by simp) n7972_0_0t8
private theorem n7972_0_0j9 : SpanFeatureComponent (atomOwner ⟨7972,by decide⟩) 132 (⟨7354297,11059200,by decide,by decide⟩ : ℚ) (⟨133,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7972_0_0v (by simp) n7972_0_0t9
private theorem n7972_0_0j4 : SpanFeatureComponent (atomOwner ⟨7972,by decide⟩) 132 (⟨7354297,11059200,by decide,by decide⟩ : ℚ) (⟨133,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7972_valid endpointValue7973_valid endpointPass7972_4
private theorem n7972_0_0j10 : SpanFeatureComponent (atomOwner ⟨7972,by decide⟩) 132 (⟨7354297,11059200,by decide,by decide⟩ : ℚ) (⟨133,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7972_valid endpointValue7973_valid endpointPass7972_10
theorem atomReplay7972 : Numerics.SpanFeatureBounds (atomOwner ⟨7972,by decide⟩) (atomSpan ⟨7972,by decide⟩) (atomLeft ⟨7972,by decide⟩) (atomRight ⟨7972,by decide⟩) := by
  have hs : atomSpan ⟨7972,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7972,by decide⟩ = (⟨7354297,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7972,by decide⟩ = (⟨133,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7972_0_0j0
  · exact n7972_0_0j1
  · exact n7972_0_0j2
  · exact n7972_0_0j3
  · exact n7972_0_0j4
  · exact n7972_0_0j5
  · exact n7972_0_0j6
  · exact n7972_0_0j7
  · exact n7972_0_0j8
  · exact n7972_0_0j9
  · exact n7972_0_0j10
private theorem n7973_0_0j0 : SpanFeatureComponent (atomOwner ⟨7973,by decide⟩) 133 (⟨133,200,by decide,by decide⟩ : ℚ) (⟨7354439,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7973_0_0v (by simp) n7973_0_0t0
private theorem n7973_0_0j1 : SpanFeatureComponent (atomOwner ⟨7973,by decide⟩) 133 (⟨133,200,by decide,by decide⟩ : ℚ) (⟨7354439,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7973_0_0v (by simp) n7973_0_0t1
private theorem n7973_0_0j2 : SpanFeatureComponent (atomOwner ⟨7973,by decide⟩) 133 (⟨133,200,by decide,by decide⟩ : ℚ) (⟨7354439,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7973_0_0v (by simp) n7973_0_0t2
private theorem n7973_0_0j3 : SpanFeatureComponent (atomOwner ⟨7973,by decide⟩) 133 (⟨133,200,by decide,by decide⟩ : ℚ) (⟨7354439,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7973_0_0v (by simp) n7973_0_0t3
private theorem n7973_0_0j5 : SpanFeatureComponent (atomOwner ⟨7973,by decide⟩) 133 (⟨133,200,by decide,by decide⟩ : ℚ) (⟨7354439,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7973_0_0v (by simp) n7973_0_0t5
private theorem n7973_0_0j6 : SpanFeatureComponent (atomOwner ⟨7973,by decide⟩) 133 (⟨133,200,by decide,by decide⟩ : ℚ) (⟨7354439,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7973_0_0v (fun _ => activeSpan133) n7973_0_0t6
private theorem n7973_0_0j7 : SpanFeatureComponent (atomOwner ⟨7973,by decide⟩) 133 (⟨133,200,by decide,by decide⟩ : ℚ) (⟨7354439,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7973_0_0v (by simp) n7973_0_0t7
private theorem n7973_0_0j8 : SpanFeatureComponent (atomOwner ⟨7973,by decide⟩) 133 (⟨133,200,by decide,by decide⟩ : ℚ) (⟨7354439,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7973_0_0v (by simp) n7973_0_0t8
private theorem n7973_0_0j9 : SpanFeatureComponent (atomOwner ⟨7973,by decide⟩) 133 (⟨133,200,by decide,by decide⟩ : ℚ) (⟨7354439,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7973_0_0v (by simp) n7973_0_0t9
private theorem n7973_0_0j4 : SpanFeatureComponent (atomOwner ⟨7973,by decide⟩) 133 (⟨133,200,by decide,by decide⟩ : ℚ) (⟨7354439,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7973_valid endpointValue7974_valid endpointPass7973_4
private theorem n7973_0_0j10 : SpanFeatureComponent (atomOwner ⟨7973,by decide⟩) 133 (⟨133,200,by decide,by decide⟩ : ℚ) (⟨7354439,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7973_valid endpointValue7974_valid endpointPass7973_10
theorem atomReplay7973 : Numerics.SpanFeatureBounds (atomOwner ⟨7973,by decide⟩) (atomSpan ⟨7973,by decide⟩) (atomLeft ⟨7973,by decide⟩) (atomRight ⟨7973,by decide⟩) := by
  have hs : atomSpan ⟨7973,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7973,by decide⟩ = (⟨133,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7973,by decide⟩ = (⟨7354439,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7973_0_0j0
  · exact n7973_0_0j1
  · exact n7973_0_0j2
  · exact n7973_0_0j3
  · exact n7973_0_0j4
  · exact n7973_0_0j5
  · exact n7973_0_0j6
  · exact n7973_0_0j7
  · exact n7973_0_0j8
  · exact n7973_0_0j9
  · exact n7973_0_0j10
private theorem n7974_0_0j0 : SpanFeatureComponent (atomOwner ⟨7974,by decide⟩) 133 (⟨7354439,11059200,by decide,by decide⟩ : ℚ) (⟨2179119,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7974_0_0v (by simp) n7974_0_0t0
private theorem n7974_0_0j1 : SpanFeatureComponent (atomOwner ⟨7974,by decide⟩) 133 (⟨7354439,11059200,by decide,by decide⟩ : ℚ) (⟨2179119,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7974_0_0v (by simp) n7974_0_0t1
private theorem n7974_0_0j2 : SpanFeatureComponent (atomOwner ⟨7974,by decide⟩) 133 (⟨7354439,11059200,by decide,by decide⟩ : ℚ) (⟨2179119,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7974_0_0v (by simp) n7974_0_0t2
private theorem n7974_0_0j3 : SpanFeatureComponent (atomOwner ⟨7974,by decide⟩) 133 (⟨7354439,11059200,by decide,by decide⟩ : ℚ) (⟨2179119,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7974_0_0v (by simp) n7974_0_0t3
private theorem n7974_0_0j5 : SpanFeatureComponent (atomOwner ⟨7974,by decide⟩) 133 (⟨7354439,11059200,by decide,by decide⟩ : ℚ) (⟨2179119,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7974_0_0v (by simp) n7974_0_0t5
private theorem n7974_0_0j6 : SpanFeatureComponent (atomOwner ⟨7974,by decide⟩) 133 (⟨7354439,11059200,by decide,by decide⟩ : ℚ) (⟨2179119,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7974_0_0v (fun _ => activeSpan133) n7974_0_0t6
private theorem n7974_0_0j7 : SpanFeatureComponent (atomOwner ⟨7974,by decide⟩) 133 (⟨7354439,11059200,by decide,by decide⟩ : ℚ) (⟨2179119,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7974_0_0v (by simp) n7974_0_0t7
private theorem n7974_0_0j8 : SpanFeatureComponent (atomOwner ⟨7974,by decide⟩) 133 (⟨7354439,11059200,by decide,by decide⟩ : ℚ) (⟨2179119,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7974_0_0v (by simp) n7974_0_0t8
private theorem n7974_0_0j9 : SpanFeatureComponent (atomOwner ⟨7974,by decide⟩) 133 (⟨7354439,11059200,by decide,by decide⟩ : ℚ) (⟨2179119,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7974_0_0v (by simp) n7974_0_0t9
private theorem n7974_0_0j4 : SpanFeatureComponent (atomOwner ⟨7974,by decide⟩) 133 (⟨7354439,11059200,by decide,by decide⟩ : ℚ) (⟨2179119,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7974_valid endpointValue7975_valid endpointPass7974_4
private theorem n7974_0_0j10 : SpanFeatureComponent (atomOwner ⟨7974,by decide⟩) 133 (⟨7354439,11059200,by decide,by decide⟩ : ℚ) (⟨2179119,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7974_valid endpointValue7975_valid endpointPass7974_10
theorem atomReplay7974 : Numerics.SpanFeatureBounds (atomOwner ⟨7974,by decide⟩) (atomSpan ⟨7974,by decide⟩) (atomLeft ⟨7974,by decide⟩) (atomRight ⟨7974,by decide⟩) := by
  have hs : atomSpan ⟨7974,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7974,by decide⟩ = (⟨7354439,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7974,by decide⟩ = (⟨2179119,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7974_0_0j0
  · exact n7974_0_0j1
  · exact n7974_0_0j2
  · exact n7974_0_0j3
  · exact n7974_0_0j4
  · exact n7974_0_0j5
  · exact n7974_0_0j6
  · exact n7974_0_0j7
  · exact n7974_0_0j8
  · exact n7974_0_0j9
  · exact n7974_0_0j10
private theorem n7975_0_0j0 : SpanFeatureComponent (atomOwner ⟨7975,by decide⟩) 133 (⟨2179119,3276800,by decide,by decide⟩ : ℚ) (⟨919331,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7975_0_0v (by simp) n7975_0_0t0
private theorem n7975_0_0j1 : SpanFeatureComponent (atomOwner ⟨7975,by decide⟩) 133 (⟨2179119,3276800,by decide,by decide⟩ : ℚ) (⟨919331,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7975_0_0v (by simp) n7975_0_0t1
private theorem n7975_0_0j2 : SpanFeatureComponent (atomOwner ⟨7975,by decide⟩) 133 (⟨2179119,3276800,by decide,by decide⟩ : ℚ) (⟨919331,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7975_0_0v (by simp) n7975_0_0t2
private theorem n7975_0_0j3 : SpanFeatureComponent (atomOwner ⟨7975,by decide⟩) 133 (⟨2179119,3276800,by decide,by decide⟩ : ℚ) (⟨919331,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7975_0_0v (by simp) n7975_0_0t3
private theorem n7975_0_0j5 : SpanFeatureComponent (atomOwner ⟨7975,by decide⟩) 133 (⟨2179119,3276800,by decide,by decide⟩ : ℚ) (⟨919331,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7975_0_0v (by simp) n7975_0_0t5
private theorem n7975_0_0j6 : SpanFeatureComponent (atomOwner ⟨7975,by decide⟩) 133 (⟨2179119,3276800,by decide,by decide⟩ : ℚ) (⟨919331,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7975_0_0v (fun _ => activeSpan133) n7975_0_0t6
private theorem n7975_0_0j7 : SpanFeatureComponent (atomOwner ⟨7975,by decide⟩) 133 (⟨2179119,3276800,by decide,by decide⟩ : ℚ) (⟨919331,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7975_0_0v (by simp) n7975_0_0t7
private theorem n7975_0_0j8 : SpanFeatureComponent (atomOwner ⟨7975,by decide⟩) 133 (⟨2179119,3276800,by decide,by decide⟩ : ℚ) (⟨919331,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7975_0_0v (by simp) n7975_0_0t8
private theorem n7975_0_0j9 : SpanFeatureComponent (atomOwner ⟨7975,by decide⟩) 133 (⟨2179119,3276800,by decide,by decide⟩ : ℚ) (⟨919331,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7975_0_0v (by simp) n7975_0_0t9
private theorem n7975_0_0j4 : SpanFeatureComponent (atomOwner ⟨7975,by decide⟩) 133 (⟨2179119,3276800,by decide,by decide⟩ : ℚ) (⟨919331,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7975_valid endpointValue7976_valid endpointPass7975_4
private theorem n7975_0_0j10 : SpanFeatureComponent (atomOwner ⟨7975,by decide⟩) 133 (⟨2179119,3276800,by decide,by decide⟩ : ℚ) (⟨919331,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7975_valid endpointValue7976_valid endpointPass7975_10
theorem atomReplay7975 : Numerics.SpanFeatureBounds (atomOwner ⟨7975,by decide⟩) (atomSpan ⟨7975,by decide⟩) (atomLeft ⟨7975,by decide⟩) (atomRight ⟨7975,by decide⟩) := by
  have hs : atomSpan ⟨7975,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7975,by decide⟩ = (⟨2179119,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7975,by decide⟩ = (⟨919331,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7975_0_0j0
  · exact n7975_0_0j1
  · exact n7975_0_0j2
  · exact n7975_0_0j3
  · exact n7975_0_0j4
  · exact n7975_0_0j5
  · exact n7975_0_0j6
  · exact n7975_0_0j7
  · exact n7975_0_0j8
  · exact n7975_0_0j9
  · exact n7975_0_0j10
private theorem n7976_0_0j0 : SpanFeatureComponent (atomOwner ⟨7976,by decide⟩) 133 (⟨919331,1382400,by decide,by decide⟩ : ℚ) (⟨58838419,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7976_0_0v (by simp) n7976_0_0t0
private theorem n7976_0_0j1 : SpanFeatureComponent (atomOwner ⟨7976,by decide⟩) 133 (⟨919331,1382400,by decide,by decide⟩ : ℚ) (⟨58838419,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7976_0_0v (by simp) n7976_0_0t1
private theorem n7976_0_0j2 : SpanFeatureComponent (atomOwner ⟨7976,by decide⟩) 133 (⟨919331,1382400,by decide,by decide⟩ : ℚ) (⟨58838419,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7976_0_0v (by simp) n7976_0_0t2
private theorem n7976_0_0j3 : SpanFeatureComponent (atomOwner ⟨7976,by decide⟩) 133 (⟨919331,1382400,by decide,by decide⟩ : ℚ) (⟨58838419,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7976_0_0v (by simp) n7976_0_0t3
private theorem n7976_0_0j5 : SpanFeatureComponent (atomOwner ⟨7976,by decide⟩) 133 (⟨919331,1382400,by decide,by decide⟩ : ℚ) (⟨58838419,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7976_0_0v (by simp) n7976_0_0t5
private theorem n7976_0_0j6 : SpanFeatureComponent (atomOwner ⟨7976,by decide⟩) 133 (⟨919331,1382400,by decide,by decide⟩ : ℚ) (⟨58838419,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7976_0_0v (fun _ => activeSpan133) n7976_0_0t6
private theorem n7976_0_0j7 : SpanFeatureComponent (atomOwner ⟨7976,by decide⟩) 133 (⟨919331,1382400,by decide,by decide⟩ : ℚ) (⟨58838419,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7976_0_0v (by simp) n7976_0_0t7
private theorem n7976_0_0j8 : SpanFeatureComponent (atomOwner ⟨7976,by decide⟩) 133 (⟨919331,1382400,by decide,by decide⟩ : ℚ) (⟨58838419,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7976_0_0v (by simp) n7976_0_0t8
private theorem n7976_0_0j9 : SpanFeatureComponent (atomOwner ⟨7976,by decide⟩) 133 (⟨919331,1382400,by decide,by decide⟩ : ℚ) (⟨58838419,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7976_0_0v (by simp) n7976_0_0t9
private theorem n7976_0_0j4 : SpanFeatureComponent (atomOwner ⟨7976,by decide⟩) 133 (⟨919331,1382400,by decide,by decide⟩ : ℚ) (⟨58838419,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7976_valid endpointValue7977_valid endpointPass7976_4
private theorem n7976_0_0j10 : SpanFeatureComponent (atomOwner ⟨7976,by decide⟩) 133 (⟨919331,1382400,by decide,by decide⟩ : ℚ) (⟨58838419,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7976_valid endpointValue7977_valid endpointPass7976_10
theorem atomReplay7976 : Numerics.SpanFeatureBounds (atomOwner ⟨7976,by decide⟩) (atomSpan ⟨7976,by decide⟩) (atomLeft ⟨7976,by decide⟩) (atomRight ⟨7976,by decide⟩) := by
  have hs : atomSpan ⟨7976,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7976,by decide⟩ = (⟨919331,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7976,by decide⟩ = (⟨58838419,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7976_0_0j0
  · exact n7976_0_0j1
  · exact n7976_0_0j2
  · exact n7976_0_0j3
  · exact n7976_0_0j4
  · exact n7976_0_0j5
  · exact n7976_0_0j6
  · exact n7976_0_0j7
  · exact n7976_0_0j8
  · exact n7976_0_0j9
  · exact n7976_0_0j10
private theorem n7977_0_0j0 : SpanFeatureComponent (atomOwner ⟨7977,by decide⟩) 133 (⟨58838419,88473600,by decide,by decide⟩ : ℚ) (⟨470713069,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7977_0_0v (by simp) n7977_0_0t0
private theorem n7977_0_0j1 : SpanFeatureComponent (atomOwner ⟨7977,by decide⟩) 133 (⟨58838419,88473600,by decide,by decide⟩ : ℚ) (⟨470713069,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7977_0_0v (by simp) n7977_0_0t1
private theorem n7977_0_0j2 : SpanFeatureComponent (atomOwner ⟨7977,by decide⟩) 133 (⟨58838419,88473600,by decide,by decide⟩ : ℚ) (⟨470713069,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7977_0_0v (by simp) n7977_0_0t2
private theorem n7977_0_0j3 : SpanFeatureComponent (atomOwner ⟨7977,by decide⟩) 133 (⟨58838419,88473600,by decide,by decide⟩ : ℚ) (⟨470713069,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7977_0_0v (by simp) n7977_0_0t3
private theorem n7977_0_0j5 : SpanFeatureComponent (atomOwner ⟨7977,by decide⟩) 133 (⟨58838419,88473600,by decide,by decide⟩ : ℚ) (⟨470713069,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7977_0_0v (by simp) n7977_0_0t5
private theorem n7977_0_0j6 : SpanFeatureComponent (atomOwner ⟨7977,by decide⟩) 133 (⟨58838419,88473600,by decide,by decide⟩ : ℚ) (⟨470713069,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7977_0_0v (fun _ => activeSpan133) n7977_0_0t6
private theorem n7977_0_0j7 : SpanFeatureComponent (atomOwner ⟨7977,by decide⟩) 133 (⟨58838419,88473600,by decide,by decide⟩ : ℚ) (⟨470713069,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7977_0_0v (by simp) n7977_0_0t7
private theorem n7977_0_0j8 : SpanFeatureComponent (atomOwner ⟨7977,by decide⟩) 133 (⟨58838419,88473600,by decide,by decide⟩ : ℚ) (⟨470713069,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7977_0_0v (by simp) n7977_0_0t8
private theorem n7977_0_0j9 : SpanFeatureComponent (atomOwner ⟨7977,by decide⟩) 133 (⟨58838419,88473600,by decide,by decide⟩ : ℚ) (⟨470713069,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7977_0_0v (by simp) n7977_0_0t9
private theorem n7977_0_0j4 : SpanFeatureComponent (atomOwner ⟨7977,by decide⟩) 133 (⟨58838419,88473600,by decide,by decide⟩ : ℚ) (⟨470713069,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7977_valid endpointValue7978_valid endpointPass7977_4
private theorem n7977_0_0j10 : SpanFeatureComponent (atomOwner ⟨7977,by decide⟩) 133 (⟨58838419,88473600,by decide,by decide⟩ : ℚ) (⟨470713069,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7977_valid endpointValue7978_valid endpointPass7977_10
theorem atomReplay7977 : Numerics.SpanFeatureBounds (atomOwner ⟨7977,by decide⟩) (atomSpan ⟨7977,by decide⟩) (atomLeft ⟨7977,by decide⟩) (atomRight ⟨7977,by decide⟩) := by
  have hs : atomSpan ⟨7977,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7977,by decide⟩ = (⟨58838419,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7977,by decide⟩ = (⟨470713069,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7977_0_0j0
  · exact n7977_0_0j1
  · exact n7977_0_0j2
  · exact n7977_0_0j3
  · exact n7977_0_0j4
  · exact n7977_0_0j5
  · exact n7977_0_0j6
  · exact n7977_0_0j7
  · exact n7977_0_0j8
  · exact n7977_0_0j9
  · exact n7977_0_0j10
private theorem n7978_0_0j0 : SpanFeatureComponent (atomOwner ⟨7978,by decide⟩) 133 (⟨470713069,707788800,by decide,by decide⟩ : ℚ) (⟨272407,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7978_0_0v (by simp) n7978_0_0t0
private theorem n7978_0_0j1 : SpanFeatureComponent (atomOwner ⟨7978,by decide⟩) 133 (⟨470713069,707788800,by decide,by decide⟩ : ℚ) (⟨272407,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7978_0_0v (by simp) n7978_0_0t1
private theorem n7978_0_0j2 : SpanFeatureComponent (atomOwner ⟨7978,by decide⟩) 133 (⟨470713069,707788800,by decide,by decide⟩ : ℚ) (⟨272407,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7978_0_0v (by simp) n7978_0_0t2
private theorem n7978_0_0j3 : SpanFeatureComponent (atomOwner ⟨7978,by decide⟩) 133 (⟨470713069,707788800,by decide,by decide⟩ : ℚ) (⟨272407,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7978_0_0v (by simp) n7978_0_0t3
private theorem n7978_0_0j5 : SpanFeatureComponent (atomOwner ⟨7978,by decide⟩) 133 (⟨470713069,707788800,by decide,by decide⟩ : ℚ) (⟨272407,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7978_0_0v (by simp) n7978_0_0t5
private theorem n7978_0_0j6 : SpanFeatureComponent (atomOwner ⟨7978,by decide⟩) 133 (⟨470713069,707788800,by decide,by decide⟩ : ℚ) (⟨272407,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7978_0_0v (fun _ => activeSpan133) n7978_0_0t6
private theorem n7978_0_0j7 : SpanFeatureComponent (atomOwner ⟨7978,by decide⟩) 133 (⟨470713069,707788800,by decide,by decide⟩ : ℚ) (⟨272407,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7978_0_0v (by simp) n7978_0_0t7
private theorem n7978_0_0j8 : SpanFeatureComponent (atomOwner ⟨7978,by decide⟩) 133 (⟨470713069,707788800,by decide,by decide⟩ : ℚ) (⟨272407,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7978_0_0v (by simp) n7978_0_0t8
private theorem n7978_0_0j9 : SpanFeatureComponent (atomOwner ⟨7978,by decide⟩) 133 (⟨470713069,707788800,by decide,by decide⟩ : ℚ) (⟨272407,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7978_0_0v (by simp) n7978_0_0t9
private theorem n7978_0_0j4 : SpanFeatureComponent (atomOwner ⟨7978,by decide⟩) 133 (⟨470713069,707788800,by decide,by decide⟩ : ℚ) (⟨272407,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7978_valid endpointValue7979_valid endpointPass7978_4
private theorem n7978_0_0j10 : SpanFeatureComponent (atomOwner ⟨7978,by decide⟩) 133 (⟨470713069,707788800,by decide,by decide⟩ : ℚ) (⟨272407,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7978_valid endpointValue7979_valid endpointPass7978_10
theorem atomReplay7978 : Numerics.SpanFeatureBounds (atomOwner ⟨7978,by decide⟩) (atomSpan ⟨7978,by decide⟩) (atomLeft ⟨7978,by decide⟩) (atomRight ⟨7978,by decide⟩) := by
  have hs : atomSpan ⟨7978,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7978,by decide⟩ = (⟨470713069,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7978,by decide⟩ = (⟨272407,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7978_0_0j0
  · exact n7978_0_0j1
  · exact n7978_0_0j2
  · exact n7978_0_0j3
  · exact n7978_0_0j4
  · exact n7978_0_0j5
  · exact n7978_0_0j6
  · exact n7978_0_0j7
  · exact n7978_0_0j8
  · exact n7978_0_0j9
  · exact n7978_0_0j10
private theorem n7979_0_0j0 : SpanFeatureComponent (atomOwner ⟨7979,by decide⟩) 133 (⟨272407,409600,by decide,by decide⟩ : ℚ) (⟨470726027,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7979_0_0v (by simp) n7979_0_0t0
private theorem n7979_0_0j1 : SpanFeatureComponent (atomOwner ⟨7979,by decide⟩) 133 (⟨272407,409600,by decide,by decide⟩ : ℚ) (⟨470726027,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7979_0_0v (by simp) n7979_0_0t1
private theorem n7979_0_0j2 : SpanFeatureComponent (atomOwner ⟨7979,by decide⟩) 133 (⟨272407,409600,by decide,by decide⟩ : ℚ) (⟨470726027,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7979_0_0v (by simp) n7979_0_0t2
private theorem n7979_0_0j3 : SpanFeatureComponent (atomOwner ⟨7979,by decide⟩) 133 (⟨272407,409600,by decide,by decide⟩ : ℚ) (⟨470726027,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7979_0_0v (by simp) n7979_0_0t3
private theorem n7979_0_0j5 : SpanFeatureComponent (atomOwner ⟨7979,by decide⟩) 133 (⟨272407,409600,by decide,by decide⟩ : ℚ) (⟨470726027,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7979_0_0v (by simp) n7979_0_0t5
private theorem n7979_0_0j6 : SpanFeatureComponent (atomOwner ⟨7979,by decide⟩) 133 (⟨272407,409600,by decide,by decide⟩ : ℚ) (⟨470726027,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7979_0_0v (fun _ => activeSpan133) n7979_0_0t6
private theorem n7979_0_0j7 : SpanFeatureComponent (atomOwner ⟨7979,by decide⟩) 133 (⟨272407,409600,by decide,by decide⟩ : ℚ) (⟨470726027,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7979_0_0v (by simp) n7979_0_0t7
private theorem n7979_0_0j8 : SpanFeatureComponent (atomOwner ⟨7979,by decide⟩) 133 (⟨272407,409600,by decide,by decide⟩ : ℚ) (⟨470726027,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7979_0_0v (by simp) n7979_0_0t8
private theorem n7979_0_0j9 : SpanFeatureComponent (atomOwner ⟨7979,by decide⟩) 133 (⟨272407,409600,by decide,by decide⟩ : ℚ) (⟨470726027,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7979_0_0v (by simp) n7979_0_0t9
private theorem n7979_0_0j4 : SpanFeatureComponent (atomOwner ⟨7979,by decide⟩) 133 (⟨272407,409600,by decide,by decide⟩ : ℚ) (⟨470726027,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7979_valid endpointValue7980_valid endpointPass7979_4
private theorem n7979_0_0j10 : SpanFeatureComponent (atomOwner ⟨7979,by decide⟩) 133 (⟨272407,409600,by decide,by decide⟩ : ℚ) (⟨470726027,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7979_valid endpointValue7980_valid endpointPass7979_10
theorem atomReplay7979 : Numerics.SpanFeatureBounds (atomOwner ⟨7979,by decide⟩) (atomSpan ⟨7979,by decide⟩) (atomLeft ⟨7979,by decide⟩) (atomRight ⟨7979,by decide⟩) := by
  have hs : atomSpan ⟨7979,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7979,by decide⟩ = (⟨272407,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7979,by decide⟩ = (⟨470726027,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7979_0_0j0
  · exact n7979_0_0j1
  · exact n7979_0_0j2
  · exact n7979_0_0j3
  · exact n7979_0_0j4
  · exact n7979_0_0j5
  · exact n7979_0_0j6
  · exact n7979_0_0j7
  · exact n7979_0_0j8
  · exact n7979_0_0j9
  · exact n7979_0_0j10
private theorem n7980_0_0j0 : SpanFeatureComponent (atomOwner ⟨7980,by decide⟩) 133 (⟨470726027,707788800,by decide,by decide⟩ : ℚ) (⟨58841657,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7980_0_0v (by simp) n7980_0_0t0
private theorem n7980_0_0j1 : SpanFeatureComponent (atomOwner ⟨7980,by decide⟩) 133 (⟨470726027,707788800,by decide,by decide⟩ : ℚ) (⟨58841657,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7980_0_0v (by simp) n7980_0_0t1
private theorem n7980_0_0j2 : SpanFeatureComponent (atomOwner ⟨7980,by decide⟩) 133 (⟨470726027,707788800,by decide,by decide⟩ : ℚ) (⟨58841657,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7980_0_0v (by simp) n7980_0_0t2
private theorem n7980_0_0j3 : SpanFeatureComponent (atomOwner ⟨7980,by decide⟩) 133 (⟨470726027,707788800,by decide,by decide⟩ : ℚ) (⟨58841657,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7980_0_0v (by simp) n7980_0_0t3
private theorem n7980_0_0j5 : SpanFeatureComponent (atomOwner ⟨7980,by decide⟩) 133 (⟨470726027,707788800,by decide,by decide⟩ : ℚ) (⟨58841657,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7980_0_0v (by simp) n7980_0_0t5
private theorem n7980_0_0j6 : SpanFeatureComponent (atomOwner ⟨7980,by decide⟩) 133 (⟨470726027,707788800,by decide,by decide⟩ : ℚ) (⟨58841657,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7980_0_0v (fun _ => activeSpan133) n7980_0_0t6
private theorem n7980_0_0j7 : SpanFeatureComponent (atomOwner ⟨7980,by decide⟩) 133 (⟨470726027,707788800,by decide,by decide⟩ : ℚ) (⟨58841657,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7980_0_0v (by simp) n7980_0_0t7
private theorem n7980_0_0j8 : SpanFeatureComponent (atomOwner ⟨7980,by decide⟩) 133 (⟨470726027,707788800,by decide,by decide⟩ : ℚ) (⟨58841657,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7980_0_0v (by simp) n7980_0_0t8
private theorem n7980_0_0j9 : SpanFeatureComponent (atomOwner ⟨7980,by decide⟩) 133 (⟨470726027,707788800,by decide,by decide⟩ : ℚ) (⟨58841657,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7980_0_0v (by simp) n7980_0_0t9
private theorem n7980_0_0j4 : SpanFeatureComponent (atomOwner ⟨7980,by decide⟩) 133 (⟨470726027,707788800,by decide,by decide⟩ : ℚ) (⟨58841657,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7980_valid endpointValue7981_valid endpointPass7980_4
private theorem n7980_0_0j10 : SpanFeatureComponent (atomOwner ⟨7980,by decide⟩) 133 (⟨470726027,707788800,by decide,by decide⟩ : ℚ) (⟨58841657,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7980_valid endpointValue7981_valid endpointPass7980_10
theorem atomReplay7980 : Numerics.SpanFeatureBounds (atomOwner ⟨7980,by decide⟩) (atomSpan ⟨7980,by decide⟩) (atomLeft ⟨7980,by decide⟩) (atomRight ⟨7980,by decide⟩) := by
  have hs : atomSpan ⟨7980,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7980,by decide⟩ = (⟨470726027,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7980,by decide⟩ = (⟨58841657,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7980_0_0j0
  · exact n7980_0_0j1
  · exact n7980_0_0j2
  · exact n7980_0_0j3
  · exact n7980_0_0j4
  · exact n7980_0_0j5
  · exact n7980_0_0j6
  · exact n7980_0_0j7
  · exact n7980_0_0j8
  · exact n7980_0_0j9
  · exact n7980_0_0j10
private theorem n7981_0_0j0 : SpanFeatureComponent (atomOwner ⟨7981,by decide⟩) 133 (⟨58841657,88473600,by decide,by decide⟩ : ℚ) (⟨17434851,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7981_0_0v (by simp) n7981_0_0t0
private theorem n7981_0_0j1 : SpanFeatureComponent (atomOwner ⟨7981,by decide⟩) 133 (⟨58841657,88473600,by decide,by decide⟩ : ℚ) (⟨17434851,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7981_0_0v (by simp) n7981_0_0t1
private theorem n7981_0_0j2 : SpanFeatureComponent (atomOwner ⟨7981,by decide⟩) 133 (⟨58841657,88473600,by decide,by decide⟩ : ℚ) (⟨17434851,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7981_0_0v (by simp) n7981_0_0t2
private theorem n7981_0_0j3 : SpanFeatureComponent (atomOwner ⟨7981,by decide⟩) 133 (⟨58841657,88473600,by decide,by decide⟩ : ℚ) (⟨17434851,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7981_0_0v (by simp) n7981_0_0t3
private theorem n7981_0_0j5 : SpanFeatureComponent (atomOwner ⟨7981,by decide⟩) 133 (⟨58841657,88473600,by decide,by decide⟩ : ℚ) (⟨17434851,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7981_0_0v (by simp) n7981_0_0t5
private theorem n7981_0_0j6 : SpanFeatureComponent (atomOwner ⟨7981,by decide⟩) 133 (⟨58841657,88473600,by decide,by decide⟩ : ℚ) (⟨17434851,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7981_0_0v (fun _ => activeSpan133) n7981_0_0t6
private theorem n7981_0_0j7 : SpanFeatureComponent (atomOwner ⟨7981,by decide⟩) 133 (⟨58841657,88473600,by decide,by decide⟩ : ℚ) (⟨17434851,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7981_0_0v (by simp) n7981_0_0t7
private theorem n7981_0_0j8 : SpanFeatureComponent (atomOwner ⟨7981,by decide⟩) 133 (⟨58841657,88473600,by decide,by decide⟩ : ℚ) (⟨17434851,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7981_0_0v (by simp) n7981_0_0t8
private theorem n7981_0_0j9 : SpanFeatureComponent (atomOwner ⟨7981,by decide⟩) 133 (⟨58841657,88473600,by decide,by decide⟩ : ℚ) (⟨17434851,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7981_0_0v (by simp) n7981_0_0t9
private theorem n7981_0_0j4 : SpanFeatureComponent (atomOwner ⟨7981,by decide⟩) 133 (⟨58841657,88473600,by decide,by decide⟩ : ℚ) (⟨17434851,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7981_valid endpointValue7982_valid endpointPass7981_4
private theorem n7981_0_0j10 : SpanFeatureComponent (atomOwner ⟨7981,by decide⟩) 133 (⟨58841657,88473600,by decide,by decide⟩ : ℚ) (⟨17434851,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7981_valid endpointValue7982_valid endpointPass7981_10
theorem atomReplay7981 : Numerics.SpanFeatureBounds (atomOwner ⟨7981,by decide⟩) (atomSpan ⟨7981,by decide⟩) (atomLeft ⟨7981,by decide⟩) (atomRight ⟨7981,by decide⟩) := by
  have hs : atomSpan ⟨7981,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7981,by decide⟩ = (⟨58841657,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7981,by decide⟩ = (⟨17434851,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7981_0_0j0
  · exact n7981_0_0j1
  · exact n7981_0_0j2
  · exact n7981_0_0j3
  · exact n7981_0_0j4
  · exact n7981_0_0j5
  · exact n7981_0_0j6
  · exact n7981_0_0j7
  · exact n7981_0_0j8
  · exact n7981_0_0j9
  · exact n7981_0_0j10
private theorem n7982_0_0j0 : SpanFeatureComponent (atomOwner ⟨7982,by decide⟩) 133 (⟨17434851,26214400,by decide,by decide⟩ : ℚ) (⟨114929,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7982_0_0v (by simp) n7982_0_0t0
private theorem n7982_0_0j1 : SpanFeatureComponent (atomOwner ⟨7982,by decide⟩) 133 (⟨17434851,26214400,by decide,by decide⟩ : ℚ) (⟨114929,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7982_0_0v (by simp) n7982_0_0t1
private theorem n7982_0_0j2 : SpanFeatureComponent (atomOwner ⟨7982,by decide⟩) 133 (⟨17434851,26214400,by decide,by decide⟩ : ℚ) (⟨114929,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7982_0_0v (by simp) n7982_0_0t2
private theorem n7982_0_0j3 : SpanFeatureComponent (atomOwner ⟨7982,by decide⟩) 133 (⟨17434851,26214400,by decide,by decide⟩ : ℚ) (⟨114929,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7982_0_0v (by simp) n7982_0_0t3
private theorem n7982_0_0j5 : SpanFeatureComponent (atomOwner ⟨7982,by decide⟩) 133 (⟨17434851,26214400,by decide,by decide⟩ : ℚ) (⟨114929,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7982_0_0v (by simp) n7982_0_0t5
private theorem n7982_0_0j6 : SpanFeatureComponent (atomOwner ⟨7982,by decide⟩) 133 (⟨17434851,26214400,by decide,by decide⟩ : ℚ) (⟨114929,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7982_0_0v (fun _ => activeSpan133) n7982_0_0t6
private theorem n7982_0_0j7 : SpanFeatureComponent (atomOwner ⟨7982,by decide⟩) 133 (⟨17434851,26214400,by decide,by decide⟩ : ℚ) (⟨114929,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7982_0_0v (by simp) n7982_0_0t7
private theorem n7982_0_0j8 : SpanFeatureComponent (atomOwner ⟨7982,by decide⟩) 133 (⟨17434851,26214400,by decide,by decide⟩ : ℚ) (⟨114929,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7982_0_0v (by simp) n7982_0_0t8
private theorem n7982_0_0j9 : SpanFeatureComponent (atomOwner ⟨7982,by decide⟩) 133 (⟨17434851,26214400,by decide,by decide⟩ : ℚ) (⟨114929,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7982_0_0v (by simp) n7982_0_0t9
private theorem n7982_0_0j4 : SpanFeatureComponent (atomOwner ⟨7982,by decide⟩) 133 (⟨17434851,26214400,by decide,by decide⟩ : ℚ) (⟨114929,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7982_valid endpointValue7983_valid endpointPass7982_4
private theorem n7982_0_0j10 : SpanFeatureComponent (atomOwner ⟨7982,by decide⟩) 133 (⟨17434851,26214400,by decide,by decide⟩ : ℚ) (⟨114929,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7982_valid endpointValue7983_valid endpointPass7982_10
theorem atomReplay7982 : Numerics.SpanFeatureBounds (atomOwner ⟨7982,by decide⟩) (atomSpan ⟨7982,by decide⟩) (atomLeft ⟨7982,by decide⟩) (atomRight ⟨7982,by decide⟩) := by
  have hs : atomSpan ⟨7982,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7982,by decide⟩ = (⟨17434851,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7982,by decide⟩ = (⟨114929,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7982_0_0j0
  · exact n7982_0_0j1
  · exact n7982_0_0j2
  · exact n7982_0_0j3
  · exact n7982_0_0j4
  · exact n7982_0_0j5
  · exact n7982_0_0j6
  · exact n7982_0_0j7
  · exact n7982_0_0j8
  · exact n7982_0_0j9
  · exact n7982_0_0j10
private theorem n7983_0_0j0 : SpanFeatureComponent (atomOwner ⟨7983,by decide⟩) 133 (⟨114929,172800,by decide,by decide⟩ : ℚ) (⟨470757871,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7983_0_0v (by simp) n7983_0_0t0
private theorem n7983_0_0j1 : SpanFeatureComponent (atomOwner ⟨7983,by decide⟩) 133 (⟨114929,172800,by decide,by decide⟩ : ℚ) (⟨470757871,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7983_0_0v (by simp) n7983_0_0t1
private theorem n7983_0_0j2 : SpanFeatureComponent (atomOwner ⟨7983,by decide⟩) 133 (⟨114929,172800,by decide,by decide⟩ : ℚ) (⟨470757871,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7983_0_0v (by simp) n7983_0_0t2
private theorem n7983_0_0j3 : SpanFeatureComponent (atomOwner ⟨7983,by decide⟩) 133 (⟨114929,172800,by decide,by decide⟩ : ℚ) (⟨470757871,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7983_0_0v (by simp) n7983_0_0t3
private theorem n7983_0_0j5 : SpanFeatureComponent (atomOwner ⟨7983,by decide⟩) 133 (⟨114929,172800,by decide,by decide⟩ : ℚ) (⟨470757871,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7983_0_0v (by simp) n7983_0_0t5
private theorem n7983_0_0j6 : SpanFeatureComponent (atomOwner ⟨7983,by decide⟩) 133 (⟨114929,172800,by decide,by decide⟩ : ℚ) (⟨470757871,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7983_0_0v (fun _ => activeSpan133) n7983_0_0t6
private theorem n7983_0_0j7 : SpanFeatureComponent (atomOwner ⟨7983,by decide⟩) 133 (⟨114929,172800,by decide,by decide⟩ : ℚ) (⟨470757871,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7983_0_0v (by simp) n7983_0_0t7
private theorem n7983_0_0j8 : SpanFeatureComponent (atomOwner ⟨7983,by decide⟩) 133 (⟨114929,172800,by decide,by decide⟩ : ℚ) (⟨470757871,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7983_0_0v (by simp) n7983_0_0t8
private theorem n7983_0_0j9 : SpanFeatureComponent (atomOwner ⟨7983,by decide⟩) 133 (⟨114929,172800,by decide,by decide⟩ : ℚ) (⟨470757871,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7983_0_0v (by simp) n7983_0_0t9
private theorem n7983_0_0j4 : SpanFeatureComponent (atomOwner ⟨7983,by decide⟩) 133 (⟨114929,172800,by decide,by decide⟩ : ℚ) (⟨470757871,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7983_valid endpointValue7984_valid endpointPass7983_4
private theorem n7983_0_0j10 : SpanFeatureComponent (atomOwner ⟨7983,by decide⟩) 133 (⟨114929,172800,by decide,by decide⟩ : ℚ) (⟨470757871,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7983_valid endpointValue7984_valid endpointPass7983_10
theorem atomReplay7983 : Numerics.SpanFeatureBounds (atomOwner ⟨7983,by decide⟩) (atomSpan ⟨7983,by decide⟩) (atomLeft ⟨7983,by decide⟩) (atomRight ⟨7983,by decide⟩) := by
  have hs : atomSpan ⟨7983,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7983,by decide⟩ = (⟨114929,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7983,by decide⟩ = (⟨470757871,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7983_0_0j0
  · exact n7983_0_0j1
  · exact n7983_0_0j2
  · exact n7983_0_0j3
  · exact n7983_0_0j4
  · exact n7983_0_0j5
  · exact n7983_0_0j6
  · exact n7983_0_0j7
  · exact n7983_0_0j8
  · exact n7983_0_0j9
  · exact n7983_0_0j10
private theorem n7984_0_0j0 : SpanFeatureComponent (atomOwner ⟨7984,by decide⟩) 133 (⟨470757871,707788800,by decide,by decide⟩ : ℚ) (⟨2179477,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7984_0_0v (by simp) n7984_0_0t0
private theorem n7984_0_0j1 : SpanFeatureComponent (atomOwner ⟨7984,by decide⟩) 133 (⟨470757871,707788800,by decide,by decide⟩ : ℚ) (⟨2179477,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7984_0_0v (by simp) n7984_0_0t1
private theorem n7984_0_0j2 : SpanFeatureComponent (atomOwner ⟨7984,by decide⟩) 133 (⟨470757871,707788800,by decide,by decide⟩ : ℚ) (⟨2179477,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7984_0_0v (by simp) n7984_0_0t2
private theorem n7984_0_0j3 : SpanFeatureComponent (atomOwner ⟨7984,by decide⟩) 133 (⟨470757871,707788800,by decide,by decide⟩ : ℚ) (⟨2179477,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7984_0_0v (by simp) n7984_0_0t3
private theorem n7984_0_0j5 : SpanFeatureComponent (atomOwner ⟨7984,by decide⟩) 133 (⟨470757871,707788800,by decide,by decide⟩ : ℚ) (⟨2179477,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7984_0_0v (by simp) n7984_0_0t5
private theorem n7984_0_0j6 : SpanFeatureComponent (atomOwner ⟨7984,by decide⟩) 133 (⟨470757871,707788800,by decide,by decide⟩ : ℚ) (⟨2179477,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7984_0_0v (fun _ => activeSpan133) n7984_0_0t6
private theorem n7984_0_0j7 : SpanFeatureComponent (atomOwner ⟨7984,by decide⟩) 133 (⟨470757871,707788800,by decide,by decide⟩ : ℚ) (⟨2179477,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7984_0_0v (by simp) n7984_0_0t7
private theorem n7984_0_0j8 : SpanFeatureComponent (atomOwner ⟨7984,by decide⟩) 133 (⟨470757871,707788800,by decide,by decide⟩ : ℚ) (⟨2179477,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7984_0_0v (by simp) n7984_0_0t8
private theorem n7984_0_0j9 : SpanFeatureComponent (atomOwner ⟨7984,by decide⟩) 133 (⟨470757871,707788800,by decide,by decide⟩ : ℚ) (⟨2179477,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7984_0_0v (by simp) n7984_0_0t9
private theorem n7984_0_0j4 : SpanFeatureComponent (atomOwner ⟨7984,by decide⟩) 133 (⟨470757871,707788800,by decide,by decide⟩ : ℚ) (⟨2179477,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7984_valid endpointValue7985_valid endpointPass7984_4
private theorem n7984_0_0j10 : SpanFeatureComponent (atomOwner ⟨7984,by decide⟩) 133 (⟨470757871,707788800,by decide,by decide⟩ : ℚ) (⟨2179477,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7984_valid endpointValue7985_valid endpointPass7984_10
theorem atomReplay7984 : Numerics.SpanFeatureBounds (atomOwner ⟨7984,by decide⟩) (atomSpan ⟨7984,by decide⟩) (atomLeft ⟨7984,by decide⟩) (atomRight ⟨7984,by decide⟩) := by
  have hs : atomSpan ⟨7984,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7984,by decide⟩ = (⟨470757871,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7984,by decide⟩ = (⟨2179477,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7984_0_0j0
  · exact n7984_0_0j1
  · exact n7984_0_0j2
  · exact n7984_0_0j3
  · exact n7984_0_0j4
  · exact n7984_0_0j5
  · exact n7984_0_0j6
  · exact n7984_0_0j7
  · exact n7984_0_0j8
  · exact n7984_0_0j9
  · exact n7984_0_0j10
private theorem n7985_0_0j0 : SpanFeatureComponent (atomOwner ⟨7985,by decide⟩) 133 (⟨2179477,3276800,by decide,by decide⟩ : ℚ) (⟨470776661,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7985_0_0v (by simp) n7985_0_0t0
private theorem n7985_0_0j1 : SpanFeatureComponent (atomOwner ⟨7985,by decide⟩) 133 (⟨2179477,3276800,by decide,by decide⟩ : ℚ) (⟨470776661,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7985_0_0v (by simp) n7985_0_0t1
private theorem n7985_0_0j2 : SpanFeatureComponent (atomOwner ⟨7985,by decide⟩) 133 (⟨2179477,3276800,by decide,by decide⟩ : ℚ) (⟨470776661,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7985_0_0v (by simp) n7985_0_0t2
private theorem n7985_0_0j3 : SpanFeatureComponent (atomOwner ⟨7985,by decide⟩) 133 (⟨2179477,3276800,by decide,by decide⟩ : ℚ) (⟨470776661,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7985_0_0v (by simp) n7985_0_0t3
private theorem n7985_0_0j5 : SpanFeatureComponent (atomOwner ⟨7985,by decide⟩) 133 (⟨2179477,3276800,by decide,by decide⟩ : ℚ) (⟨470776661,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7985_0_0v (by simp) n7985_0_0t5
private theorem n7985_0_0j6 : SpanFeatureComponent (atomOwner ⟨7985,by decide⟩) 133 (⟨2179477,3276800,by decide,by decide⟩ : ℚ) (⟨470776661,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7985_0_0v (fun _ => activeSpan133) n7985_0_0t6
private theorem n7985_0_0j7 : SpanFeatureComponent (atomOwner ⟨7985,by decide⟩) 133 (⟨2179477,3276800,by decide,by decide⟩ : ℚ) (⟨470776661,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7985_0_0v (by simp) n7985_0_0t7
private theorem n7985_0_0j8 : SpanFeatureComponent (atomOwner ⟨7985,by decide⟩) 133 (⟨2179477,3276800,by decide,by decide⟩ : ℚ) (⟨470776661,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7985_0_0v (by simp) n7985_0_0t8
private theorem n7985_0_0j9 : SpanFeatureComponent (atomOwner ⟨7985,by decide⟩) 133 (⟨2179477,3276800,by decide,by decide⟩ : ℚ) (⟨470776661,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7985_0_0v (by simp) n7985_0_0t9
private theorem n7985_0_0j4 : SpanFeatureComponent (atomOwner ⟨7985,by decide⟩) 133 (⟨2179477,3276800,by decide,by decide⟩ : ℚ) (⟨470776661,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7985_valid endpointValue7986_valid endpointPass7985_4
private theorem n7985_0_0j10 : SpanFeatureComponent (atomOwner ⟨7985,by decide⟩) 133 (⟨2179477,3276800,by decide,by decide⟩ : ℚ) (⟨470776661,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7985_valid endpointValue7986_valid endpointPass7985_10
theorem atomReplay7985 : Numerics.SpanFeatureBounds (atomOwner ⟨7985,by decide⟩) (atomSpan ⟨7985,by decide⟩) (atomLeft ⟨7985,by decide⟩) (atomRight ⟨7985,by decide⟩) := by
  have hs : atomSpan ⟨7985,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7985,by decide⟩ = (⟨2179477,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7985,by decide⟩ = (⟨470776661,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7985_0_0j0
  · exact n7985_0_0j1
  · exact n7985_0_0j2
  · exact n7985_0_0j3
  · exact n7985_0_0j4
  · exact n7985_0_0j5
  · exact n7985_0_0j6
  · exact n7985_0_0j7
  · exact n7985_0_0j8
  · exact n7985_0_0j9
  · exact n7985_0_0j10
private theorem n7986_0_0j0 : SpanFeatureComponent (atomOwner ⟨7986,by decide⟩) 133 (⟨470776661,707788800,by decide,by decide⟩ : ℚ) (⟨7356043,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7986_0_0v (by simp) n7986_0_0t0
private theorem n7986_0_0j1 : SpanFeatureComponent (atomOwner ⟨7986,by decide⟩) 133 (⟨470776661,707788800,by decide,by decide⟩ : ℚ) (⟨7356043,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7986_0_0v (by simp) n7986_0_0t1
private theorem n7986_0_0j2 : SpanFeatureComponent (atomOwner ⟨7986,by decide⟩) 133 (⟨470776661,707788800,by decide,by decide⟩ : ℚ) (⟨7356043,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7986_0_0v (by simp) n7986_0_0t2
private theorem n7986_0_0j3 : SpanFeatureComponent (atomOwner ⟨7986,by decide⟩) 133 (⟨470776661,707788800,by decide,by decide⟩ : ℚ) (⟨7356043,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7986_0_0v (by simp) n7986_0_0t3
private theorem n7986_0_0j5 : SpanFeatureComponent (atomOwner ⟨7986,by decide⟩) 133 (⟨470776661,707788800,by decide,by decide⟩ : ℚ) (⟨7356043,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7986_0_0v (by simp) n7986_0_0t5
private theorem n7986_0_0j6 : SpanFeatureComponent (atomOwner ⟨7986,by decide⟩) 133 (⟨470776661,707788800,by decide,by decide⟩ : ℚ) (⟨7356043,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7986_0_0v (fun _ => activeSpan133) n7986_0_0t6
private theorem n7986_0_0j7 : SpanFeatureComponent (atomOwner ⟨7986,by decide⟩) 133 (⟨470776661,707788800,by decide,by decide⟩ : ℚ) (⟨7356043,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7986_0_0v (by simp) n7986_0_0t7
private theorem n7986_0_0j8 : SpanFeatureComponent (atomOwner ⟨7986,by decide⟩) 133 (⟨470776661,707788800,by decide,by decide⟩ : ℚ) (⟨7356043,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7986_0_0v (by simp) n7986_0_0t8
private theorem n7986_0_0j9 : SpanFeatureComponent (atomOwner ⟨7986,by decide⟩) 133 (⟨470776661,707788800,by decide,by decide⟩ : ℚ) (⟨7356043,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7986_0_0v (by simp) n7986_0_0t9
private theorem n7986_0_0j4 : SpanFeatureComponent (atomOwner ⟨7986,by decide⟩) 133 (⟨470776661,707788800,by decide,by decide⟩ : ℚ) (⟨7356043,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7986_valid endpointValue7987_valid endpointPass7986_4
private theorem n7986_0_0j10 : SpanFeatureComponent (atomOwner ⟨7986,by decide⟩) 133 (⟨470776661,707788800,by decide,by decide⟩ : ℚ) (⟨7356043,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7986_valid endpointValue7987_valid endpointPass7986_10
theorem atomReplay7986 : Numerics.SpanFeatureBounds (atomOwner ⟨7986,by decide⟩) (atomSpan ⟨7986,by decide⟩) (atomLeft ⟨7986,by decide⟩) (atomRight ⟨7986,by decide⟩) := by
  have hs : atomSpan ⟨7986,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7986,by decide⟩ = (⟨470776661,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7986,by decide⟩ = (⟨7356043,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7986_0_0j0
  · exact n7986_0_0j1
  · exact n7986_0_0j2
  · exact n7986_0_0j3
  · exact n7986_0_0j4
  · exact n7986_0_0j5
  · exact n7986_0_0j6
  · exact n7986_0_0j7
  · exact n7986_0_0j8
  · exact n7986_0_0j9
  · exact n7986_0_0j10
private theorem n7987_0_0j0 : SpanFeatureComponent (atomOwner ⟨7987,by decide⟩) 133 (⟨7356043,11059200,by decide,by decide⟩ : ℚ) (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7987_0_0v (by simp) n7987_0_0t0
private theorem n7987_0_0j1 : SpanFeatureComponent (atomOwner ⟨7987,by decide⟩) 133 (⟨7356043,11059200,by decide,by decide⟩ : ℚ) (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7987_0_0v (by simp) n7987_0_0t1
private theorem n7987_0_0j2 : SpanFeatureComponent (atomOwner ⟨7987,by decide⟩) 133 (⟨7356043,11059200,by decide,by decide⟩ : ℚ) (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7987_0_0v (by simp) n7987_0_0t2
private theorem n7987_0_0j3 : SpanFeatureComponent (atomOwner ⟨7987,by decide⟩) 133 (⟨7356043,11059200,by decide,by decide⟩ : ℚ) (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7987_0_0v (by simp) n7987_0_0t3
private theorem n7987_0_0j5 : SpanFeatureComponent (atomOwner ⟨7987,by decide⟩) 133 (⟨7356043,11059200,by decide,by decide⟩ : ℚ) (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7987_0_0v (by simp) n7987_0_0t5
private theorem n7987_0_0j6 : SpanFeatureComponent (atomOwner ⟨7987,by decide⟩) 133 (⟨7356043,11059200,by decide,by decide⟩ : ℚ) (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7987_0_0v (fun _ => activeSpan133) n7987_0_0t6
private theorem n7987_0_0j7 : SpanFeatureComponent (atomOwner ⟨7987,by decide⟩) 133 (⟨7356043,11059200,by decide,by decide⟩ : ℚ) (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7987_0_0v (by simp) n7987_0_0t7
private theorem n7987_0_0j8 : SpanFeatureComponent (atomOwner ⟨7987,by decide⟩) 133 (⟨7356043,11059200,by decide,by decide⟩ : ℚ) (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7987_0_0v (by simp) n7987_0_0t8
private theorem n7987_0_0j9 : SpanFeatureComponent (atomOwner ⟨7987,by decide⟩) 133 (⟨7356043,11059200,by decide,by decide⟩ : ℚ) (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7987_0_0v (by simp) n7987_0_0t9
private theorem n7987_0_0j4 : SpanFeatureComponent (atomOwner ⟨7987,by decide⟩) 133 (⟨7356043,11059200,by decide,by decide⟩ : ℚ) (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7987_valid endpointValue7988_valid endpointPass7987_4
private theorem n7987_0_0j10 : SpanFeatureComponent (atomOwner ⟨7987,by decide⟩) 133 (⟨7356043,11059200,by decide,by decide⟩ : ℚ) (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7987_valid endpointValue7988_valid endpointPass7987_10
theorem atomReplay7987 : Numerics.SpanFeatureBounds (atomOwner ⟨7987,by decide⟩) (atomSpan ⟨7987,by decide⟩) (atomLeft ⟨7987,by decide⟩) (atomRight ⟨7987,by decide⟩) := by
  have hs : atomSpan ⟨7987,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7987,by decide⟩ = (⟨7356043,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7987,by decide⟩ = (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7987_0_0j0
  · exact n7987_0_0j1
  · exact n7987_0_0j2
  · exact n7987_0_0j3
  · exact n7987_0_0j4
  · exact n7987_0_0j5
  · exact n7987_0_0j6
  · exact n7987_0_0j7
  · exact n7987_0_0j8
  · exact n7987_0_0j9
  · exact n7987_0_0j10
private theorem n7988_0_0j0 : SpanFeatureComponent (atomOwner ⟨7988,by decide⟩) 133 (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) (⟨17436937,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7988_0_0v (by simp) n7988_0_0t0
private theorem n7988_0_0j1 : SpanFeatureComponent (atomOwner ⟨7988,by decide⟩) 133 (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) (⟨17436937,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7988_0_0v (by simp) n7988_0_0t1
private theorem n7988_0_0j2 : SpanFeatureComponent (atomOwner ⟨7988,by decide⟩) 133 (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) (⟨17436937,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7988_0_0v (by simp) n7988_0_0t2
private theorem n7988_0_0j3 : SpanFeatureComponent (atomOwner ⟨7988,by decide⟩) 133 (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) (⟨17436937,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7988_0_0v (by simp) n7988_0_0t3
private theorem n7988_0_0j5 : SpanFeatureComponent (atomOwner ⟨7988,by decide⟩) 133 (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) (⟨17436937,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7988_0_0v (by simp) n7988_0_0t5
private theorem n7988_0_0j6 : SpanFeatureComponent (atomOwner ⟨7988,by decide⟩) 133 (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) (⟨17436937,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7988_0_0v (fun _ => activeSpan133) n7988_0_0t6
private theorem n7988_0_0j7 : SpanFeatureComponent (atomOwner ⟨7988,by decide⟩) 133 (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) (⟨17436937,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7988_0_0v (by simp) n7988_0_0t7
private theorem n7988_0_0j8 : SpanFeatureComponent (atomOwner ⟨7988,by decide⟩) 133 (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) (⟨17436937,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7988_0_0v (by simp) n7988_0_0t8
private theorem n7988_0_0j9 : SpanFeatureComponent (atomOwner ⟨7988,by decide⟩) 133 (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) (⟨17436937,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7988_0_0v (by simp) n7988_0_0t9
private theorem n7988_0_0j4 : SpanFeatureComponent (atomOwner ⟨7988,by decide⟩) 133 (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) (⟨17436937,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7988_valid endpointValue7989_valid endpointPass7988_4
private theorem n7988_0_0j10 : SpanFeatureComponent (atomOwner ⟨7988,by decide⟩) 133 (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) (⟨17436937,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7988_valid endpointValue7989_valid endpointPass7988_10
theorem atomReplay7988 : Numerics.SpanFeatureBounds (atomOwner ⟨7988,by decide⟩) (atomSpan ⟨7988,by decide⟩) (atomLeft ⟨7988,by decide⟩) (atomRight ⟨7988,by decide⟩) := by
  have hs : atomSpan ⟨7988,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7988,by decide⟩ = (⟨3766335751,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7988,by decide⟩ = (⟨17436937,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7988_0_0j0
  · exact n7988_0_0j1
  · exact n7988_0_0j2
  · exact n7988_0_0j3
  · exact n7988_0_0j4
  · exact n7988_0_0j5
  · exact n7988_0_0j6
  · exact n7988_0_0j7
  · exact n7988_0_0j8
  · exact n7988_0_0j9
  · exact n7988_0_0j10
private theorem n7989_0_0j0 : SpanFeatureComponent (atomOwner ⟨7989,by decide⟩) 133 (⟨17436937,26214400,by decide,by decide⟩ : ℚ) (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7989_0_0v (by simp) n7989_0_0t0
private theorem n7989_0_0j1 : SpanFeatureComponent (atomOwner ⟨7989,by decide⟩) 133 (⟨17436937,26214400,by decide,by decide⟩ : ℚ) (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7989_0_0v (by simp) n7989_0_0t1
private theorem n7989_0_0j2 : SpanFeatureComponent (atomOwner ⟨7989,by decide⟩) 133 (⟨17436937,26214400,by decide,by decide⟩ : ℚ) (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7989_0_0v (by simp) n7989_0_0t2
private theorem n7989_0_0j3 : SpanFeatureComponent (atomOwner ⟨7989,by decide⟩) 133 (⟨17436937,26214400,by decide,by decide⟩ : ℚ) (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7989_0_0v (by simp) n7989_0_0t3
private theorem n7989_0_0j5 : SpanFeatureComponent (atomOwner ⟨7989,by decide⟩) 133 (⟨17436937,26214400,by decide,by decide⟩ : ℚ) (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7989_0_0v (by simp) n7989_0_0t5
private theorem n7989_0_0j6 : SpanFeatureComponent (atomOwner ⟨7989,by decide⟩) 133 (⟨17436937,26214400,by decide,by decide⟩ : ℚ) (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7989_0_0v (fun _ => activeSpan133) n7989_0_0t6
private theorem n7989_0_0j7 : SpanFeatureComponent (atomOwner ⟨7989,by decide⟩) 133 (⟨17436937,26214400,by decide,by decide⟩ : ℚ) (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7989_0_0v (by simp) n7989_0_0t7
private theorem n7989_0_0j8 : SpanFeatureComponent (atomOwner ⟨7989,by decide⟩) 133 (⟨17436937,26214400,by decide,by decide⟩ : ℚ) (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7989_0_0v (by simp) n7989_0_0t8
private theorem n7989_0_0j9 : SpanFeatureComponent (atomOwner ⟨7989,by decide⟩) 133 (⟨17436937,26214400,by decide,by decide⟩ : ℚ) (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7989_0_0v (by simp) n7989_0_0t9
private theorem n7989_0_0j4 : SpanFeatureComponent (atomOwner ⟨7989,by decide⟩) 133 (⟨17436937,26214400,by decide,by decide⟩ : ℚ) (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7989_valid endpointValue7990_valid endpointPass7989_4
private theorem n7989_0_0j10 : SpanFeatureComponent (atomOwner ⟨7989,by decide⟩) 133 (⟨17436937,26214400,by decide,by decide⟩ : ℚ) (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7989_valid endpointValue7990_valid endpointPass7989_10
theorem atomReplay7989 : Numerics.SpanFeatureBounds (atomOwner ⟨7989,by decide⟩) (atomSpan ⟨7989,by decide⟩) (atomLeft ⟨7989,by decide⟩) (atomRight ⟨7989,by decide⟩) := by
  have hs : atomSpan ⟨7989,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7989,by decide⟩ = (⟨17436937,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7989,by decide⟩ = (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7989_0_0j0
  · exact n7989_0_0j1
  · exact n7989_0_0j2
  · exact n7989_0_0j3
  · exact n7989_0_0j4
  · exact n7989_0_0j5
  · exact n7989_0_0j6
  · exact n7989_0_0j7
  · exact n7989_0_0j8
  · exact n7989_0_0j9
  · exact n7989_0_0j10
private theorem n7990_0_0j0 : SpanFeatureComponent (atomOwner ⟨7990,by decide⟩) 133 (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) (⟨58851037,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7990_0_0v (by simp) n7990_0_0t0
private theorem n7990_0_0j1 : SpanFeatureComponent (atomOwner ⟨7990,by decide⟩) 133 (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) (⟨58851037,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7990_0_0v (by simp) n7990_0_0t1
private theorem n7990_0_0j2 : SpanFeatureComponent (atomOwner ⟨7990,by decide⟩) 133 (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) (⟨58851037,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7990_0_0v (by simp) n7990_0_0t2
private theorem n7990_0_0j3 : SpanFeatureComponent (atomOwner ⟨7990,by decide⟩) 133 (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) (⟨58851037,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7990_0_0v (by simp) n7990_0_0t3
private theorem n7990_0_0j5 : SpanFeatureComponent (atomOwner ⟨7990,by decide⟩) 133 (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) (⟨58851037,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7990_0_0v (by simp) n7990_0_0t5
private theorem n7990_0_0j6 : SpanFeatureComponent (atomOwner ⟨7990,by decide⟩) 133 (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) (⟨58851037,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7990_0_0v (fun _ => activeSpan133) n7990_0_0t6
private theorem n7990_0_0j7 : SpanFeatureComponent (atomOwner ⟨7990,by decide⟩) 133 (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) (⟨58851037,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7990_0_0v (by simp) n7990_0_0t7
private theorem n7990_0_0j8 : SpanFeatureComponent (atomOwner ⟨7990,by decide⟩) 133 (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) (⟨58851037,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7990_0_0v (by simp) n7990_0_0t8
private theorem n7990_0_0j9 : SpanFeatureComponent (atomOwner ⟨7990,by decide⟩) 133 (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) (⟨58851037,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7990_0_0v (by simp) n7990_0_0t9
private theorem n7990_0_0j4 : SpanFeatureComponent (atomOwner ⟨7990,by decide⟩) 133 (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) (⟨58851037,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7990_valid endpointValue7991_valid endpointPass7990_4
private theorem n7990_0_0j10 : SpanFeatureComponent (atomOwner ⟨7990,by decide⟩) 133 (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) (⟨58851037,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7990_valid endpointValue7991_valid endpointPass7990_10
theorem atomReplay7990 : Numerics.SpanFeatureBounds (atomOwner ⟨7990,by decide⟩) (atomSpan ⟨7990,by decide⟩) (atomLeft ⟨7990,by decide⟩) (atomRight ⟨7990,by decide⟩) := by
  have hs : atomSpan ⟨7990,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7990,by decide⟩ = (⟨3766421933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7990,by decide⟩ = (⟨58851037,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7990_0_0j0
  · exact n7990_0_0j1
  · exact n7990_0_0j2
  · exact n7990_0_0j3
  · exact n7990_0_0j4
  · exact n7990_0_0j5
  · exact n7990_0_0j6
  · exact n7990_0_0j7
  · exact n7990_0_0j8
  · exact n7990_0_0j9
  · exact n7990_0_0j10
private theorem n7991_0_0j0 : SpanFeatureComponent (atomOwner ⟨7991,by decide⟩) 133 (⟨58851037,88473600,by decide,by decide⟩ : ℚ) (⟨139500433,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7991_0_0v (by simp) n7991_0_0t0
private theorem n7991_0_0j1 : SpanFeatureComponent (atomOwner ⟨7991,by decide⟩) 133 (⟨58851037,88473600,by decide,by decide⟩ : ℚ) (⟨139500433,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7991_0_0v (by simp) n7991_0_0t1
private theorem n7991_0_0j2 : SpanFeatureComponent (atomOwner ⟨7991,by decide⟩) 133 (⟨58851037,88473600,by decide,by decide⟩ : ℚ) (⟨139500433,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7991_0_0v (by simp) n7991_0_0t2
private theorem n7991_0_0j3 : SpanFeatureComponent (atomOwner ⟨7991,by decide⟩) 133 (⟨58851037,88473600,by decide,by decide⟩ : ℚ) (⟨139500433,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7991_0_0v (by simp) n7991_0_0t3
private theorem n7991_0_0j5 : SpanFeatureComponent (atomOwner ⟨7991,by decide⟩) 133 (⟨58851037,88473600,by decide,by decide⟩ : ℚ) (⟨139500433,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7991_0_0v (by simp) n7991_0_0t5
private theorem n7991_0_0j6 : SpanFeatureComponent (atomOwner ⟨7991,by decide⟩) 133 (⟨58851037,88473600,by decide,by decide⟩ : ℚ) (⟨139500433,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7991_0_0v (fun _ => activeSpan133) n7991_0_0t6
private theorem n7991_0_0j7 : SpanFeatureComponent (atomOwner ⟨7991,by decide⟩) 133 (⟨58851037,88473600,by decide,by decide⟩ : ℚ) (⟨139500433,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7991_0_0v (by simp) n7991_0_0t7
private theorem n7991_0_0j8 : SpanFeatureComponent (atomOwner ⟨7991,by decide⟩) 133 (⟨58851037,88473600,by decide,by decide⟩ : ℚ) (⟨139500433,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7991_0_0v (by simp) n7991_0_0t8
private theorem n7991_0_0j9 : SpanFeatureComponent (atomOwner ⟨7991,by decide⟩) 133 (⟨58851037,88473600,by decide,by decide⟩ : ℚ) (⟨139500433,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7991_0_0v (by simp) n7991_0_0t9
private theorem n7991_0_0j4 : SpanFeatureComponent (atomOwner ⟨7991,by decide⟩) 133 (⟨58851037,88473600,by decide,by decide⟩ : ℚ) (⟨139500433,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7991_valid endpointValue7992_valid endpointPass7991_4
private theorem n7991_0_0j10 : SpanFeatureComponent (atomOwner ⟨7991,by decide⟩) 133 (⟨58851037,88473600,by decide,by decide⟩ : ℚ) (⟨139500433,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7991_valid endpointValue7992_valid endpointPass7991_10
theorem atomReplay7991 : Numerics.SpanFeatureBounds (atomOwner ⟨7991,by decide⟩) (atomSpan ⟨7991,by decide⟩) (atomLeft ⟨7991,by decide⟩) (atomRight ⟨7991,by decide⟩) := by
  have hs : atomSpan ⟨7991,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7991,by decide⟩ = (⟨58851037,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7991,by decide⟩ = (⟨139500433,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7991_0_0j0
  · exact n7991_0_0j1
  · exact n7991_0_0j2
  · exact n7991_0_0j3
  · exact n7991_0_0j4
  · exact n7991_0_0j5
  · exact n7991_0_0j6
  · exact n7991_0_0j7
  · exact n7991_0_0j8
  · exact n7991_0_0j9
  · exact n7991_0_0j10
private theorem n7992_0_0j0 : SpanFeatureComponent (atomOwner ⟨7992,by decide⟩) 133 (⟨139500433,209715200,by decide,by decide⟩ : ℚ) (⟨470819737,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7992_0_0v (by simp) n7992_0_0t0
private theorem n7992_0_0j1 : SpanFeatureComponent (atomOwner ⟨7992,by decide⟩) 133 (⟨139500433,209715200,by decide,by decide⟩ : ℚ) (⟨470819737,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7992_0_0v (by simp) n7992_0_0t1
private theorem n7992_0_0j2 : SpanFeatureComponent (atomOwner ⟨7992,by decide⟩) 133 (⟨139500433,209715200,by decide,by decide⟩ : ℚ) (⟨470819737,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7992_0_0v (by simp) n7992_0_0t2
private theorem n7992_0_0j3 : SpanFeatureComponent (atomOwner ⟨7992,by decide⟩) 133 (⟨139500433,209715200,by decide,by decide⟩ : ℚ) (⟨470819737,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7992_0_0v (by simp) n7992_0_0t3
private theorem n7992_0_0j5 : SpanFeatureComponent (atomOwner ⟨7992,by decide⟩) 133 (⟨139500433,209715200,by decide,by decide⟩ : ℚ) (⟨470819737,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7992_0_0v (by simp) n7992_0_0t5
private theorem n7992_0_0j6 : SpanFeatureComponent (atomOwner ⟨7992,by decide⟩) 133 (⟨139500433,209715200,by decide,by decide⟩ : ℚ) (⟨470819737,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7992_0_0v (fun _ => activeSpan133) n7992_0_0t6
private theorem n7992_0_0j7 : SpanFeatureComponent (atomOwner ⟨7992,by decide⟩) 133 (⟨139500433,209715200,by decide,by decide⟩ : ℚ) (⟨470819737,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7992_0_0v (by simp) n7992_0_0t7
private theorem n7992_0_0j8 : SpanFeatureComponent (atomOwner ⟨7992,by decide⟩) 133 (⟨139500433,209715200,by decide,by decide⟩ : ℚ) (⟨470819737,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7992_0_0v (by simp) n7992_0_0t8
private theorem n7992_0_0j9 : SpanFeatureComponent (atomOwner ⟨7992,by decide⟩) 133 (⟨139500433,209715200,by decide,by decide⟩ : ℚ) (⟨470819737,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7992_0_0v (by simp) n7992_0_0t9
private theorem n7992_0_0j4 : SpanFeatureComponent (atomOwner ⟨7992,by decide⟩) 133 (⟨139500433,209715200,by decide,by decide⟩ : ℚ) (⟨470819737,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7992_valid endpointValue7993_valid endpointPass7992_4
private theorem n7992_0_0j10 : SpanFeatureComponent (atomOwner ⟨7992,by decide⟩) 133 (⟨139500433,209715200,by decide,by decide⟩ : ℚ) (⟨470819737,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7992_valid endpointValue7993_valid endpointPass7992_10
theorem atomReplay7992 : Numerics.SpanFeatureBounds (atomOwner ⟨7992,by decide⟩) (atomSpan ⟨7992,by decide⟩) (atomLeft ⟨7992,by decide⟩) (atomRight ⟨7992,by decide⟩) := by
  have hs : atomSpan ⟨7992,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7992,by decide⟩ = (⟨139500433,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7992,by decide⟩ = (⟨470819737,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7992_0_0j0
  · exact n7992_0_0j1
  · exact n7992_0_0j2
  · exact n7992_0_0j3
  · exact n7992_0_0j4
  · exact n7992_0_0j5
  · exact n7992_0_0j6
  · exact n7992_0_0j7
  · exact n7992_0_0j8
  · exact n7992_0_0j9
  · exact n7992_0_0j10
private theorem n7993_0_0j0 : SpanFeatureComponent (atomOwner ⟨7993,by decide⟩) 133 (⟨470819737,707788800,by decide,by decide⟩ : ℚ) (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7993_0_0v (by simp) n7993_0_0t0
private theorem n7993_0_0j1 : SpanFeatureComponent (atomOwner ⟨7993,by decide⟩) 133 (⟨470819737,707788800,by decide,by decide⟩ : ℚ) (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7993_0_0v (by simp) n7993_0_0t1
private theorem n7993_0_0j2 : SpanFeatureComponent (atomOwner ⟨7993,by decide⟩) 133 (⟨470819737,707788800,by decide,by decide⟩ : ℚ) (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7993_0_0v (by simp) n7993_0_0t2
private theorem n7993_0_0j3 : SpanFeatureComponent (atomOwner ⟨7993,by decide⟩) 133 (⟨470819737,707788800,by decide,by decide⟩ : ℚ) (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7993_0_0v (by simp) n7993_0_0t3
private theorem n7993_0_0j5 : SpanFeatureComponent (atomOwner ⟨7993,by decide⟩) 133 (⟨470819737,707788800,by decide,by decide⟩ : ℚ) (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7993_0_0v (by simp) n7993_0_0t5
private theorem n7993_0_0j6 : SpanFeatureComponent (atomOwner ⟨7993,by decide⟩) 133 (⟨470819737,707788800,by decide,by decide⟩ : ℚ) (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7993_0_0v (fun _ => activeSpan133) n7993_0_0t6
private theorem n7993_0_0j7 : SpanFeatureComponent (atomOwner ⟨7993,by decide⟩) 133 (⟨470819737,707788800,by decide,by decide⟩ : ℚ) (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7993_0_0v (by simp) n7993_0_0t7
private theorem n7993_0_0j8 : SpanFeatureComponent (atomOwner ⟨7993,by decide⟩) 133 (⟨470819737,707788800,by decide,by decide⟩ : ℚ) (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7993_0_0v (by simp) n7993_0_0t8
private theorem n7993_0_0j9 : SpanFeatureComponent (atomOwner ⟨7993,by decide⟩) 133 (⟨470819737,707788800,by decide,by decide⟩ : ℚ) (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7993_0_0v (by simp) n7993_0_0t9
private theorem n7993_0_0j4 : SpanFeatureComponent (atomOwner ⟨7993,by decide⟩) 133 (⟨470819737,707788800,by decide,by decide⟩ : ℚ) (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7993_valid endpointValue7994_valid endpointPass7993_4
private theorem n7993_0_0j10 : SpanFeatureComponent (atomOwner ⟨7993,by decide⟩) 133 (⟨470819737,707788800,by decide,by decide⟩ : ℚ) (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7993_valid endpointValue7994_valid endpointPass7993_10
theorem atomReplay7993 : Numerics.SpanFeatureBounds (atomOwner ⟨7993,by decide⟩) (atomSpan ⟨7993,by decide⟩) (atomLeft ⟨7993,by decide⟩) (atomRight ⟨7993,by decide⟩) := by
  have hs : atomSpan ⟨7993,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7993,by decide⟩ = (⟨470819737,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7993,by decide⟩ = (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7993_0_0j0
  · exact n7993_0_0j1
  · exact n7993_0_0j2
  · exact n7993_0_0j3
  · exact n7993_0_0j4
  · exact n7993_0_0j5
  · exact n7993_0_0j6
  · exact n7993_0_0j7
  · exact n7993_0_0j8
  · exact n7993_0_0j9
  · exact n7993_0_0j10
private theorem n7994_0_0j0 : SpanFeatureComponent (atomOwner ⟨7994,by decide⟩) 133 (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) (⟨34059,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7994_0_0v (by simp) n7994_0_0t0
private theorem n7994_0_0j1 : SpanFeatureComponent (atomOwner ⟨7994,by decide⟩) 133 (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) (⟨34059,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7994_0_0v (by simp) n7994_0_0t1
private theorem n7994_0_0j2 : SpanFeatureComponent (atomOwner ⟨7994,by decide⟩) 133 (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) (⟨34059,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7994_0_0v (by simp) n7994_0_0t2
private theorem n7994_0_0j3 : SpanFeatureComponent (atomOwner ⟨7994,by decide⟩) 133 (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) (⟨34059,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7994_0_0v (by simp) n7994_0_0t3
private theorem n7994_0_0j5 : SpanFeatureComponent (atomOwner ⟨7994,by decide⟩) 133 (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) (⟨34059,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7994_0_0v (by simp) n7994_0_0t5
private theorem n7994_0_0j6 : SpanFeatureComponent (atomOwner ⟨7994,by decide⟩) 133 (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) (⟨34059,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7994_0_0v (fun _ => activeSpan133) n7994_0_0t6
private theorem n7994_0_0j7 : SpanFeatureComponent (atomOwner ⟨7994,by decide⟩) 133 (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) (⟨34059,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7994_0_0v (by simp) n7994_0_0t7
private theorem n7994_0_0j8 : SpanFeatureComponent (atomOwner ⟨7994,by decide⟩) 133 (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) (⟨34059,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7994_0_0v (by simp) n7994_0_0t8
private theorem n7994_0_0j9 : SpanFeatureComponent (atomOwner ⟨7994,by decide⟩) 133 (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) (⟨34059,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7994_0_0v (by simp) n7994_0_0t9
private theorem n7994_0_0j4 : SpanFeatureComponent (atomOwner ⟨7994,by decide⟩) 133 (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) (⟨34059,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7994_valid endpointValue7995_valid endpointPass7994_4
private theorem n7994_0_0j10 : SpanFeatureComponent (atomOwner ⟨7994,by decide⟩) 133 (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) (⟨34059,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7994_valid endpointValue7995_valid endpointPass7994_10
theorem atomReplay7994 : Numerics.SpanFeatureBounds (atomOwner ⟨7994,by decide⟩) (atomSpan ⟨7994,by decide⟩) (atomLeft ⟨7994,by decide⟩) (atomRight ⟨7994,by decide⟩) := by
  have hs : atomSpan ⟨7994,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7994,by decide⟩ = (⟨3766604977,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7994,by decide⟩ = (⟨34059,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7994_0_0j0
  · exact n7994_0_0j1
  · exact n7994_0_0j2
  · exact n7994_0_0j3
  · exact n7994_0_0j4
  · exact n7994_0_0j5
  · exact n7994_0_0j6
  · exact n7994_0_0j7
  · exact n7994_0_0j8
  · exact n7994_0_0j9
  · exact n7994_0_0j10
private theorem n7995_0_0j0 : SpanFeatureComponent (atomOwner ⟨7995,by decide⟩) 133 (⟨34059,51200,by decide,by decide⟩ : ℚ) (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7995_0_0v (by simp) n7995_0_0t0
private theorem n7995_0_0j1 : SpanFeatureComponent (atomOwner ⟨7995,by decide⟩) 133 (⟨34059,51200,by decide,by decide⟩ : ℚ) (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7995_0_0v (by simp) n7995_0_0t1
private theorem n7995_0_0j2 : SpanFeatureComponent (atomOwner ⟨7995,by decide⟩) 133 (⟨34059,51200,by decide,by decide⟩ : ℚ) (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7995_0_0v (by simp) n7995_0_0t2
private theorem n7995_0_0j3 : SpanFeatureComponent (atomOwner ⟨7995,by decide⟩) 133 (⟨34059,51200,by decide,by decide⟩ : ℚ) (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7995_0_0v (by simp) n7995_0_0t3
private theorem n7995_0_0j5 : SpanFeatureComponent (atomOwner ⟨7995,by decide⟩) 133 (⟨34059,51200,by decide,by decide⟩ : ℚ) (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7995_0_0v (by simp) n7995_0_0t5
private theorem n7995_0_0j6 : SpanFeatureComponent (atomOwner ⟨7995,by decide⟩) 133 (⟨34059,51200,by decide,by decide⟩ : ℚ) (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7995_0_0v (fun _ => activeSpan133) n7995_0_0t6
private theorem n7995_0_0j7 : SpanFeatureComponent (atomOwner ⟨7995,by decide⟩) 133 (⟨34059,51200,by decide,by decide⟩ : ℚ) (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7995_0_0v (by simp) n7995_0_0t7
private theorem n7995_0_0j8 : SpanFeatureComponent (atomOwner ⟨7995,by decide⟩) 133 (⟨34059,51200,by decide,by decide⟩ : ℚ) (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7995_0_0v (by simp) n7995_0_0t8
private theorem n7995_0_0j9 : SpanFeatureComponent (atomOwner ⟨7995,by decide⟩) 133 (⟨34059,51200,by decide,by decide⟩ : ℚ) (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7995_0_0v (by simp) n7995_0_0t9
private theorem n7995_0_0j4 : SpanFeatureComponent (atomOwner ⟨7995,by decide⟩) 133 (⟨34059,51200,by decide,by decide⟩ : ℚ) (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7995_valid endpointValue7996_valid endpointPass7995_4
private theorem n7995_0_0j10 : SpanFeatureComponent (atomOwner ⟨7995,by decide⟩) 133 (⟨34059,51200,by decide,by decide⟩ : ℚ) (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7995_valid endpointValue7996_valid endpointPass7995_10
theorem atomReplay7995 : Numerics.SpanFeatureBounds (atomOwner ⟨7995,by decide⟩) (atomSpan ⟨7995,by decide⟩) (atomLeft ⟨7995,by decide⟩) (atomRight ⟨7995,by decide⟩) := by
  have hs : atomSpan ⟨7995,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7995,by decide⟩ = (⟨34059,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7995,by decide⟩ = (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7995_0_0j0
  · exact n7995_0_0j1
  · exact n7995_0_0j2
  · exact n7995_0_0j3
  · exact n7995_0_0j4
  · exact n7995_0_0j5
  · exact n7995_0_0j6
  · exact n7995_0_0j7
  · exact n7995_0_0j8
  · exact n7995_0_0j9
  · exact n7995_0_0j10
private theorem n7996_0_0j0 : SpanFeatureComponent (atomOwner ⟨7996,by decide⟩) 133 (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) (⟨470843927,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7996_0_0v (by simp) n7996_0_0t0
private theorem n7996_0_0j1 : SpanFeatureComponent (atomOwner ⟨7996,by decide⟩) 133 (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) (⟨470843927,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7996_0_0v (by simp) n7996_0_0t1
private theorem n7996_0_0j2 : SpanFeatureComponent (atomOwner ⟨7996,by decide⟩) 133 (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) (⟨470843927,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7996_0_0v (by simp) n7996_0_0t2
private theorem n7996_0_0j3 : SpanFeatureComponent (atomOwner ⟨7996,by decide⟩) 133 (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) (⟨470843927,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7996_0_0v (by simp) n7996_0_0t3
private theorem n7996_0_0j5 : SpanFeatureComponent (atomOwner ⟨7996,by decide⟩) 133 (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) (⟨470843927,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7996_0_0v (by simp) n7996_0_0t5
private theorem n7996_0_0j6 : SpanFeatureComponent (atomOwner ⟨7996,by decide⟩) 133 (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) (⟨470843927,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7996_0_0v (fun _ => activeSpan133) n7996_0_0t6
private theorem n7996_0_0j7 : SpanFeatureComponent (atomOwner ⟨7996,by decide⟩) 133 (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) (⟨470843927,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7996_0_0v (by simp) n7996_0_0t7
private theorem n7996_0_0j8 : SpanFeatureComponent (atomOwner ⟨7996,by decide⟩) 133 (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) (⟨470843927,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7996_0_0v (by simp) n7996_0_0t8
private theorem n7996_0_0j9 : SpanFeatureComponent (atomOwner ⟨7996,by decide⟩) 133 (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) (⟨470843927,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7996_0_0v (by simp) n7996_0_0t9
private theorem n7996_0_0j4 : SpanFeatureComponent (atomOwner ⟨7996,by decide⟩) 133 (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) (⟨470843927,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7996_valid endpointValue7997_valid endpointPass7996_4
private theorem n7996_0_0j10 : SpanFeatureComponent (atomOwner ⟨7996,by decide⟩) 133 (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) (⟨470843927,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7996_valid endpointValue7997_valid endpointPass7996_10
theorem atomReplay7996 : Numerics.SpanFeatureBounds (atomOwner ⟨7996,by decide⟩) (atomSpan ⟨7996,by decide⟩) (atomLeft ⟨7996,by decide⟩) (atomRight ⟨7996,by decide⟩) := by
  have hs : atomSpan ⟨7996,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7996,by decide⟩ = (⟨3766701743,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7996,by decide⟩ = (⟨470843927,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7996_0_0j0
  · exact n7996_0_0j1
  · exact n7996_0_0j2
  · exact n7996_0_0j3
  · exact n7996_0_0j4
  · exact n7996_0_0j5
  · exact n7996_0_0j6
  · exact n7996_0_0j7
  · exact n7996_0_0j8
  · exact n7996_0_0j9
  · exact n7996_0_0j10
private theorem n7997_0_0j0 : SpanFeatureComponent (atomOwner ⟨7997,by decide⟩) 133 (⟨470843927,707788800,by decide,by decide⟩ : ℚ) (⟨139511183,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7997_0_0v (by simp) n7997_0_0t0
private theorem n7997_0_0j1 : SpanFeatureComponent (atomOwner ⟨7997,by decide⟩) 133 (⟨470843927,707788800,by decide,by decide⟩ : ℚ) (⟨139511183,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7997_0_0v (by simp) n7997_0_0t1
private theorem n7997_0_0j2 : SpanFeatureComponent (atomOwner ⟨7997,by decide⟩) 133 (⟨470843927,707788800,by decide,by decide⟩ : ℚ) (⟨139511183,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7997_0_0v (by simp) n7997_0_0t2
private theorem n7997_0_0j3 : SpanFeatureComponent (atomOwner ⟨7997,by decide⟩) 133 (⟨470843927,707788800,by decide,by decide⟩ : ℚ) (⟨139511183,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7997_0_0v (by simp) n7997_0_0t3
private theorem n7997_0_0j5 : SpanFeatureComponent (atomOwner ⟨7997,by decide⟩) 133 (⟨470843927,707788800,by decide,by decide⟩ : ℚ) (⟨139511183,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7997_0_0v (by simp) n7997_0_0t5
private theorem n7997_0_0j6 : SpanFeatureComponent (atomOwner ⟨7997,by decide⟩) 133 (⟨470843927,707788800,by decide,by decide⟩ : ℚ) (⟨139511183,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7997_0_0v (fun _ => activeSpan133) n7997_0_0t6
private theorem n7997_0_0j7 : SpanFeatureComponent (atomOwner ⟨7997,by decide⟩) 133 (⟨470843927,707788800,by decide,by decide⟩ : ℚ) (⟨139511183,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7997_0_0v (by simp) n7997_0_0t7
private theorem n7997_0_0j8 : SpanFeatureComponent (atomOwner ⟨7997,by decide⟩) 133 (⟨470843927,707788800,by decide,by decide⟩ : ℚ) (⟨139511183,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7997_0_0v (by simp) n7997_0_0t8
private theorem n7997_0_0j9 : SpanFeatureComponent (atomOwner ⟨7997,by decide⟩) 133 (⟨470843927,707788800,by decide,by decide⟩ : ℚ) (⟨139511183,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7997_0_0v (by simp) n7997_0_0t9
private theorem n7997_0_0j4 : SpanFeatureComponent (atomOwner ⟨7997,by decide⟩) 133 (⟨470843927,707788800,by decide,by decide⟩ : ℚ) (⟨139511183,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7997_valid endpointValue7998_valid endpointPass7997_4
private theorem n7997_0_0j10 : SpanFeatureComponent (atomOwner ⟨7997,by decide⟩) 133 (⟨470843927,707788800,by decide,by decide⟩ : ℚ) (⟨139511183,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7997_valid endpointValue7998_valid endpointPass7997_10
theorem atomReplay7997 : Numerics.SpanFeatureBounds (atomOwner ⟨7997,by decide⟩) (atomSpan ⟨7997,by decide⟩) (atomLeft ⟨7997,by decide⟩) (atomRight ⟨7997,by decide⟩) := by
  have hs : atomSpan ⟨7997,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7997,by decide⟩ = (⟨470843927,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7997,by decide⟩ = (⟨139511183,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7997_0_0j0
  · exact n7997_0_0j1
  · exact n7997_0_0j2
  · exact n7997_0_0j3
  · exact n7997_0_0j4
  · exact n7997_0_0j5
  · exact n7997_0_0j6
  · exact n7997_0_0j7
  · exact n7997_0_0j8
  · exact n7997_0_0j9
  · exact n7997_0_0j10
private theorem n7998_0_0j0 : SpanFeatureComponent (atomOwner ⟨7998,by decide⟩) 133 (⟨139511183,209715200,by decide,by decide⟩ : ℚ) (⟨58857083,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7998_0_0v (by simp) n7998_0_0t0
private theorem n7998_0_0j1 : SpanFeatureComponent (atomOwner ⟨7998,by decide⟩) 133 (⟨139511183,209715200,by decide,by decide⟩ : ℚ) (⟨58857083,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7998_0_0v (by simp) n7998_0_0t1
private theorem n7998_0_0j2 : SpanFeatureComponent (atomOwner ⟨7998,by decide⟩) 133 (⟨139511183,209715200,by decide,by decide⟩ : ℚ) (⟨58857083,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7998_0_0v (by simp) n7998_0_0t2
private theorem n7998_0_0j3 : SpanFeatureComponent (atomOwner ⟨7998,by decide⟩) 133 (⟨139511183,209715200,by decide,by decide⟩ : ℚ) (⟨58857083,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7998_0_0v (by simp) n7998_0_0t3
private theorem n7998_0_0j5 : SpanFeatureComponent (atomOwner ⟨7998,by decide⟩) 133 (⟨139511183,209715200,by decide,by decide⟩ : ℚ) (⟨58857083,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7998_0_0v (by simp) n7998_0_0t5
private theorem n7998_0_0j6 : SpanFeatureComponent (atomOwner ⟨7998,by decide⟩) 133 (⟨139511183,209715200,by decide,by decide⟩ : ℚ) (⟨58857083,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7998_0_0v (fun _ => activeSpan133) n7998_0_0t6
private theorem n7998_0_0j7 : SpanFeatureComponent (atomOwner ⟨7998,by decide⟩) 133 (⟨139511183,209715200,by decide,by decide⟩ : ℚ) (⟨58857083,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7998_0_0v (by simp) n7998_0_0t7
private theorem n7998_0_0j8 : SpanFeatureComponent (atomOwner ⟨7998,by decide⟩) 133 (⟨139511183,209715200,by decide,by decide⟩ : ℚ) (⟨58857083,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7998_0_0v (by simp) n7998_0_0t8
private theorem n7998_0_0j9 : SpanFeatureComponent (atomOwner ⟨7998,by decide⟩) 133 (⟨139511183,209715200,by decide,by decide⟩ : ℚ) (⟨58857083,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7998_0_0v (by simp) n7998_0_0t9
private theorem n7998_0_0j4 : SpanFeatureComponent (atomOwner ⟨7998,by decide⟩) 133 (⟨139511183,209715200,by decide,by decide⟩ : ℚ) (⟨58857083,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7998_valid endpointValue7999_valid endpointPass7998_4
private theorem n7998_0_0j10 : SpanFeatureComponent (atomOwner ⟨7998,by decide⟩) 133 (⟨139511183,209715200,by decide,by decide⟩ : ℚ) (⟨58857083,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7998_valid endpointValue7999_valid endpointPass7998_10
theorem atomReplay7998 : Numerics.SpanFeatureBounds (atomOwner ⟨7998,by decide⟩) (atomSpan ⟨7998,by decide⟩) (atomLeft ⟨7998,by decide⟩) (atomRight ⟨7998,by decide⟩) := by
  have hs : atomSpan ⟨7998,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7998,by decide⟩ = (⟨139511183,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7998,by decide⟩ = (⟨58857083,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7998_0_0j0
  · exact n7998_0_0j1
  · exact n7998_0_0j2
  · exact n7998_0_0j3
  · exact n7998_0_0j4
  · exact n7998_0_0j5
  · exact n7998_0_0j6
  · exact n7998_0_0j7
  · exact n7998_0_0j8
  · exact n7998_0_0j9
  · exact n7998_0_0j10
private theorem n7999_0_0j0 : SpanFeatureComponent (atomOwner ⟨7999,by decide⟩) 133 (⟨58857083,88473600,by decide,by decide⟩ : ℚ) (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7999_0_0v (by simp) n7999_0_0t0
private theorem n7999_0_0j1 : SpanFeatureComponent (atomOwner ⟨7999,by decide⟩) 133 (⟨58857083,88473600,by decide,by decide⟩ : ℚ) (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7999_0_0v (by simp) n7999_0_0t1
private theorem n7999_0_0j2 : SpanFeatureComponent (atomOwner ⟨7999,by decide⟩) 133 (⟨58857083,88473600,by decide,by decide⟩ : ℚ) (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7999_0_0v (by simp) n7999_0_0t2
private theorem n7999_0_0j3 : SpanFeatureComponent (atomOwner ⟨7999,by decide⟩) 133 (⟨58857083,88473600,by decide,by decide⟩ : ℚ) (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7999_0_0v (by simp) n7999_0_0t3
private theorem n7999_0_0j5 : SpanFeatureComponent (atomOwner ⟨7999,by decide⟩) 133 (⟨58857083,88473600,by decide,by decide⟩ : ℚ) (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7999_0_0v (by simp) n7999_0_0t5
private theorem n7999_0_0j6 : SpanFeatureComponent (atomOwner ⟨7999,by decide⟩) 133 (⟨58857083,88473600,by decide,by decide⟩ : ℚ) (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n7999_0_0v (fun _ => activeSpan133) n7999_0_0t6
private theorem n7999_0_0j7 : SpanFeatureComponent (atomOwner ⟨7999,by decide⟩) 133 (⟨58857083,88473600,by decide,by decide⟩ : ℚ) (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7999_0_0v (by simp) n7999_0_0t7
private theorem n7999_0_0j8 : SpanFeatureComponent (atomOwner ⟨7999,by decide⟩) 133 (⟨58857083,88473600,by decide,by decide⟩ : ℚ) (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7999_0_0v (by simp) n7999_0_0t8
private theorem n7999_0_0j9 : SpanFeatureComponent (atomOwner ⟨7999,by decide⟩) 133 (⟨58857083,88473600,by decide,by decide⟩ : ℚ) (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7999_0_0v (by simp) n7999_0_0t9
private theorem n7999_0_0j4 : SpanFeatureComponent (atomOwner ⟨7999,by decide⟩) 133 (⟨58857083,88473600,by decide,by decide⟩ : ℚ) (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7999_valid endpointValue8000_valid endpointPass7999_4
private theorem n7999_0_0j10 : SpanFeatureComponent (atomOwner ⟨7999,by decide⟩) 133 (⟨58857083,88473600,by decide,by decide⟩ : ℚ) (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7999_valid endpointValue8000_valid endpointPass7999_10
theorem atomReplay7999 : Numerics.SpanFeatureBounds (atomOwner ⟨7999,by decide⟩) (atomSpan ⟨7999,by decide⟩) (atomLeft ⟨7999,by decide⟩) (atomRight ⟨7999,by decide⟩) := by
  have hs : atomSpan ⟨7999,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨7999,by decide⟩ = (⟨58857083,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7999,by decide⟩ = (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7999_0_0j0
  · exact n7999_0_0j1
  · exact n7999_0_0j2
  · exact n7999_0_0j3
  · exact n7999_0_0j4
  · exact n7999_0_0j5
  · exact n7999_0_0j6
  · exact n7999_0_0j7
  · exact n7999_0_0j8
  · exact n7999_0_0j9
  · exact n7999_0_0j10

theorem replayPart249 : CoversIndices AtomReplayed 7968 8000 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7968 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7968
  · intro h
    exact atomReplay7969
  · intro h
    exact atomReplay7970
  · intro h
    exact atomReplay7971
  · intro h
    exact atomReplay7972
  · intro h
    exact atomReplay7973
  · intro h
    exact atomReplay7974
  · intro h
    exact atomReplay7975
  · intro h
    exact atomReplay7976
  · intro h
    exact atomReplay7977
  · intro h
    exact atomReplay7978
  · intro h
    exact atomReplay7979
  · intro h
    exact atomReplay7980
  · intro h
    exact atomReplay7981
  · intro h
    exact atomReplay7982
  · intro h
    exact atomReplay7983
  · intro h
    exact atomReplay7984
  · intro h
    exact atomReplay7985
  · intro h
    exact atomReplay7986
  · intro h
    exact atomReplay7987
  · intro h
    exact atomReplay7988
  · intro h
    exact atomReplay7989
  · intro h
    exact atomReplay7990
  · intro h
    exact atomReplay7991
  · intro h
    exact atomReplay7992
  · intro h
    exact atomReplay7993
  · intro h
    exact atomReplay7994
  · intro h
    exact atomReplay7995
  · intro h
    exact atomReplay7996
  · intro h
    exact atomReplay7997
  · intro h
    exact atomReplay7998
  · intro h
    exact atomReplay7999
end Frankl.CertificateFeature
