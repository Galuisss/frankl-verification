import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part389
import Frankl.CertificateFeatureReplay.Part387
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12448_0_0j0 : SpanFeatureComponent (atomOwner ⟨12448,by decide⟩) 141 (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) (⟨18531453,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12448_0_0v (by simp) n12448_0_0t0
private theorem n12448_0_0j1 : SpanFeatureComponent (atomOwner ⟨12448,by decide⟩) 141 (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) (⟨18531453,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12448_0_0v (by simp) n12448_0_0t1
private theorem n12448_0_0j2 : SpanFeatureComponent (atomOwner ⟨12448,by decide⟩) 141 (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) (⟨18531453,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12448_0_0v (by simp) n12448_0_0t2
private theorem n12448_0_0j3 : SpanFeatureComponent (atomOwner ⟨12448,by decide⟩) 141 (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) (⟨18531453,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12448_0_0v (by simp) n12448_0_0t3
private theorem n12448_0_0j5 : SpanFeatureComponent (atomOwner ⟨12448,by decide⟩) 141 (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) (⟨18531453,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12448_0_0v (by simp) n12448_0_0t5
private theorem n12448_0_0j6 : SpanFeatureComponent (atomOwner ⟨12448,by decide⟩) 141 (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) (⟨18531453,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12448_0_0v (fun _ => activeSpan141) n12448_0_0t6
private theorem n12448_0_0j7 : SpanFeatureComponent (atomOwner ⟨12448,by decide⟩) 141 (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) (⟨18531453,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12448_0_0v (by simp) n12448_0_0t7
private theorem n12448_0_0j8 : SpanFeatureComponent (atomOwner ⟨12448,by decide⟩) 141 (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) (⟨18531453,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12448_0_0v (by simp) n12448_0_0t8
private theorem n12448_0_0j9 : SpanFeatureComponent (atomOwner ⟨12448,by decide⟩) 141 (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) (⟨18531453,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12448_0_0v (by simp) n12448_0_0t9
private theorem n12448_0_0j4 : SpanFeatureComponent (atomOwner ⟨12448,by decide⟩) 141 (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) (⟨18531453,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12448_valid endpointValue12449_valid endpointPass12448_4
private theorem n12448_0_0j10 : SpanFeatureComponent (atomOwner ⟨12448,by decide⟩) 141 (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) (⟨18531453,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12448_valid endpointValue12449_valid endpointPass12448_10
theorem atomReplay12448 : Numerics.SpanFeatureBounds (atomOwner ⟨12448,by decide⟩) (atomSpan ⟨12448,by decide⟩) (atomLeft ⟨12448,by decide⟩) (atomRight ⟨12448,by decide⟩) := by
  have hs : atomSpan ⟨12448,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12448,by decide⟩ = (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12448,by decide⟩ = (⟨18531453,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12448_0_0j0
  · exact n12448_0_0j1
  · exact n12448_0_0j2
  · exact n12448_0_0j3
  · exact n12448_0_0j4
  · exact n12448_0_0j5
  · exact n12448_0_0j6
  · exact n12448_0_0j7
  · exact n12448_0_0j8
  · exact n12448_0_0j9
  · exact n12448_0_0j10
private theorem n12449_0_0j0 : SpanFeatureComponent (atomOwner ⟨12449,by decide⟩) 141 (⟨18531453,26214400,by decide,by decide⟩ : ℚ) (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12449_0_0v (by simp) n12449_0_0t0
private theorem n12449_0_0j1 : SpanFeatureComponent (atomOwner ⟨12449,by decide⟩) 141 (⟨18531453,26214400,by decide,by decide⟩ : ℚ) (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12449_0_0v (by simp) n12449_0_0t1
private theorem n12449_0_0j2 : SpanFeatureComponent (atomOwner ⟨12449,by decide⟩) 141 (⟨18531453,26214400,by decide,by decide⟩ : ℚ) (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12449_0_0v (by simp) n12449_0_0t2
private theorem n12449_0_0j3 : SpanFeatureComponent (atomOwner ⟨12449,by decide⟩) 141 (⟨18531453,26214400,by decide,by decide⟩ : ℚ) (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12449_0_0v (by simp) n12449_0_0t3
private theorem n12449_0_0j5 : SpanFeatureComponent (atomOwner ⟨12449,by decide⟩) 141 (⟨18531453,26214400,by decide,by decide⟩ : ℚ) (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12449_0_0v (by simp) n12449_0_0t5
private theorem n12449_0_0j6 : SpanFeatureComponent (atomOwner ⟨12449,by decide⟩) 141 (⟨18531453,26214400,by decide,by decide⟩ : ℚ) (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12449_0_0v (fun _ => activeSpan141) n12449_0_0t6
private theorem n12449_0_0j7 : SpanFeatureComponent (atomOwner ⟨12449,by decide⟩) 141 (⟨18531453,26214400,by decide,by decide⟩ : ℚ) (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12449_0_0v (by simp) n12449_0_0t7
private theorem n12449_0_0j8 : SpanFeatureComponent (atomOwner ⟨12449,by decide⟩) 141 (⟨18531453,26214400,by decide,by decide⟩ : ℚ) (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12449_0_0v (by simp) n12449_0_0t8
private theorem n12449_0_0j9 : SpanFeatureComponent (atomOwner ⟨12449,by decide⟩) 141 (⟨18531453,26214400,by decide,by decide⟩ : ℚ) (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12449_0_0v (by simp) n12449_0_0t9
private theorem n12449_0_0j4 : SpanFeatureComponent (atomOwner ⟨12449,by decide⟩) 141 (⟨18531453,26214400,by decide,by decide⟩ : ℚ) (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12449_valid endpointValue12450_valid endpointPass12449_4
private theorem n12449_0_0j10 : SpanFeatureComponent (atomOwner ⟨12449,by decide⟩) 141 (⟨18531453,26214400,by decide,by decide⟩ : ℚ) (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12449_valid endpointValue12450_valid endpointPass12449_10
theorem atomReplay12449 : Numerics.SpanFeatureBounds (atomOwner ⟨12449,by decide⟩) (atomSpan ⟨12449,by decide⟩) (atomLeft ⟨12449,by decide⟩) (atomRight ⟨12449,by decide⟩) := by
  have hs : atomSpan ⟨12449,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12449,by decide⟩ = (⟨18531453,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12449,by decide⟩ = (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12449_0_0j0
  · exact n12449_0_0j1
  · exact n12449_0_0j2
  · exact n12449_0_0j3
  · exact n12449_0_0j4
  · exact n12449_0_0j5
  · exact n12449_0_0j6
  · exact n12449_0_0j7
  · exact n12449_0_0j8
  · exact n12449_0_0j9
  · exact n12449_0_0j10
private theorem n12450_0_0j0 : SpanFeatureComponent (atomOwner ⟨12450,by decide⟩) 141 (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) (⟨62547031,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12450_0_0v (by simp) n12450_0_0t0
private theorem n12450_0_0j1 : SpanFeatureComponent (atomOwner ⟨12450,by decide⟩) 141 (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) (⟨62547031,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12450_0_0v (by simp) n12450_0_0t1
private theorem n12450_0_0j2 : SpanFeatureComponent (atomOwner ⟨12450,by decide⟩) 141 (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) (⟨62547031,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12450_0_0v (by simp) n12450_0_0t2
private theorem n12450_0_0j3 : SpanFeatureComponent (atomOwner ⟨12450,by decide⟩) 141 (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) (⟨62547031,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12450_0_0v (by simp) n12450_0_0t3
private theorem n12450_0_0j5 : SpanFeatureComponent (atomOwner ⟨12450,by decide⟩) 141 (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) (⟨62547031,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12450_0_0v (by simp) n12450_0_0t5
private theorem n12450_0_0j6 : SpanFeatureComponent (atomOwner ⟨12450,by decide⟩) 141 (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) (⟨62547031,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12450_0_0v (fun _ => activeSpan141) n12450_0_0t6
private theorem n12450_0_0j7 : SpanFeatureComponent (atomOwner ⟨12450,by decide⟩) 141 (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) (⟨62547031,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12450_0_0v (by simp) n12450_0_0t7
private theorem n12450_0_0j8 : SpanFeatureComponent (atomOwner ⟨12450,by decide⟩) 141 (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) (⟨62547031,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12450_0_0v (by simp) n12450_0_0t8
private theorem n12450_0_0j9 : SpanFeatureComponent (atomOwner ⟨12450,by decide⟩) 141 (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) (⟨62547031,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12450_0_0v (by simp) n12450_0_0t9
private theorem n12450_0_0j4 : SpanFeatureComponent (atomOwner ⟨12450,by decide⟩) 141 (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) (⟨62547031,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12450_valid endpointValue12451_valid endpointPass12450_4
private theorem n12450_0_0j10 : SpanFeatureComponent (atomOwner ⟨12450,by decide⟩) 141 (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) (⟨62547031,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12450_valid endpointValue12451_valid endpointPass12450_10
theorem atomReplay12450 : Numerics.SpanFeatureBounds (atomOwner ⟨12450,by decide⟩) (atomSpan ⟨12450,by decide⟩) (atomLeft ⟨12450,by decide⟩) (atomRight ⟨12450,by decide⟩) := by
  have hs : atomSpan ⟨12450,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12450,by decide⟩ = (⟨4002901829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12450,by decide⟩ = (⟨62547031,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12450_0_0j0
  · exact n12450_0_0j1
  · exact n12450_0_0j2
  · exact n12450_0_0j3
  · exact n12450_0_0j4
  · exact n12450_0_0j5
  · exact n12450_0_0j6
  · exact n12450_0_0j7
  · exact n12450_0_0j8
  · exact n12450_0_0j9
  · exact n12450_0_0j10
private theorem n12451_0_0j0 : SpanFeatureComponent (atomOwner ⟨12451,by decide⟩) 141 (⟨62547031,88473600,by decide,by decide⟩ : ℚ) (⟨148263641,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12451_0_0v (by simp) n12451_0_0t0
private theorem n12451_0_0j1 : SpanFeatureComponent (atomOwner ⟨12451,by decide⟩) 141 (⟨62547031,88473600,by decide,by decide⟩ : ℚ) (⟨148263641,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12451_0_0v (by simp) n12451_0_0t1
private theorem n12451_0_0j2 : SpanFeatureComponent (atomOwner ⟨12451,by decide⟩) 141 (⟨62547031,88473600,by decide,by decide⟩ : ℚ) (⟨148263641,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12451_0_0v (by simp) n12451_0_0t2
private theorem n12451_0_0j3 : SpanFeatureComponent (atomOwner ⟨12451,by decide⟩) 141 (⟨62547031,88473600,by decide,by decide⟩ : ℚ) (⟨148263641,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12451_0_0v (by simp) n12451_0_0t3
private theorem n12451_0_0j5 : SpanFeatureComponent (atomOwner ⟨12451,by decide⟩) 141 (⟨62547031,88473600,by decide,by decide⟩ : ℚ) (⟨148263641,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12451_0_0v (by simp) n12451_0_0t5
private theorem n12451_0_0j6 : SpanFeatureComponent (atomOwner ⟨12451,by decide⟩) 141 (⟨62547031,88473600,by decide,by decide⟩ : ℚ) (⟨148263641,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12451_0_0v (fun _ => activeSpan141) n12451_0_0t6
private theorem n12451_0_0j7 : SpanFeatureComponent (atomOwner ⟨12451,by decide⟩) 141 (⟨62547031,88473600,by decide,by decide⟩ : ℚ) (⟨148263641,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12451_0_0v (by simp) n12451_0_0t7
private theorem n12451_0_0j8 : SpanFeatureComponent (atomOwner ⟨12451,by decide⟩) 141 (⟨62547031,88473600,by decide,by decide⟩ : ℚ) (⟨148263641,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12451_0_0v (by simp) n12451_0_0t8
private theorem n12451_0_0j9 : SpanFeatureComponent (atomOwner ⟨12451,by decide⟩) 141 (⟨62547031,88473600,by decide,by decide⟩ : ℚ) (⟨148263641,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12451_0_0v (by simp) n12451_0_0t9
private theorem n12451_0_0j4 : SpanFeatureComponent (atomOwner ⟨12451,by decide⟩) 141 (⟨62547031,88473600,by decide,by decide⟩ : ℚ) (⟨148263641,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12451_valid endpointValue12452_valid endpointPass12451_4
private theorem n12451_0_0j10 : SpanFeatureComponent (atomOwner ⟨12451,by decide⟩) 141 (⟨62547031,88473600,by decide,by decide⟩ : ℚ) (⟨148263641,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12451_valid endpointValue12452_valid endpointPass12451_10
theorem atomReplay12451 : Numerics.SpanFeatureBounds (atomOwner ⟨12451,by decide⟩) (atomSpan ⟨12451,by decide⟩) (atomLeft ⟨12451,by decide⟩) (atomRight ⟨12451,by decide⟩) := by
  have hs : atomSpan ⟨12451,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12451,by decide⟩ = (⟨62547031,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12451,by decide⟩ = (⟨148263641,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12451_0_0j0
  · exact n12451_0_0j1
  · exact n12451_0_0j2
  · exact n12451_0_0j3
  · exact n12451_0_0j4
  · exact n12451_0_0j5
  · exact n12451_0_0j6
  · exact n12451_0_0j7
  · exact n12451_0_0j8
  · exact n12451_0_0j9
  · exact n12451_0_0j10
private theorem n12452_0_0j0 : SpanFeatureComponent (atomOwner ⟨12452,by decide⟩) 141 (⟨148263641,209715200,by decide,by decide⟩ : ℚ) (⟨500403349,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12452_0_0v (by simp) n12452_0_0t0
private theorem n12452_0_0j1 : SpanFeatureComponent (atomOwner ⟨12452,by decide⟩) 141 (⟨148263641,209715200,by decide,by decide⟩ : ℚ) (⟨500403349,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12452_0_0v (by simp) n12452_0_0t1
private theorem n12452_0_0j2 : SpanFeatureComponent (atomOwner ⟨12452,by decide⟩) 141 (⟨148263641,209715200,by decide,by decide⟩ : ℚ) (⟨500403349,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12452_0_0v (by simp) n12452_0_0t2
private theorem n12452_0_0j3 : SpanFeatureComponent (atomOwner ⟨12452,by decide⟩) 141 (⟨148263641,209715200,by decide,by decide⟩ : ℚ) (⟨500403349,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12452_0_0v (by simp) n12452_0_0t3
private theorem n12452_0_0j5 : SpanFeatureComponent (atomOwner ⟨12452,by decide⟩) 141 (⟨148263641,209715200,by decide,by decide⟩ : ℚ) (⟨500403349,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12452_0_0v (by simp) n12452_0_0t5
private theorem n12452_0_0j6 : SpanFeatureComponent (atomOwner ⟨12452,by decide⟩) 141 (⟨148263641,209715200,by decide,by decide⟩ : ℚ) (⟨500403349,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12452_0_0v (fun _ => activeSpan141) n12452_0_0t6
private theorem n12452_0_0j7 : SpanFeatureComponent (atomOwner ⟨12452,by decide⟩) 141 (⟨148263641,209715200,by decide,by decide⟩ : ℚ) (⟨500403349,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12452_0_0v (by simp) n12452_0_0t7
private theorem n12452_0_0j8 : SpanFeatureComponent (atomOwner ⟨12452,by decide⟩) 141 (⟨148263641,209715200,by decide,by decide⟩ : ℚ) (⟨500403349,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12452_0_0v (by simp) n12452_0_0t8
private theorem n12452_0_0j9 : SpanFeatureComponent (atomOwner ⟨12452,by decide⟩) 141 (⟨148263641,209715200,by decide,by decide⟩ : ℚ) (⟨500403349,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12452_0_0v (by simp) n12452_0_0t9
private theorem n12452_0_0j4 : SpanFeatureComponent (atomOwner ⟨12452,by decide⟩) 141 (⟨148263641,209715200,by decide,by decide⟩ : ℚ) (⟨500403349,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12452_valid endpointValue12453_valid endpointPass12452_4
private theorem n12452_0_0j10 : SpanFeatureComponent (atomOwner ⟨12452,by decide⟩) 141 (⟨148263641,209715200,by decide,by decide⟩ : ℚ) (⟨500403349,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12452_valid endpointValue12453_valid endpointPass12452_10
theorem atomReplay12452 : Numerics.SpanFeatureBounds (atomOwner ⟨12452,by decide⟩) (atomSpan ⟨12452,by decide⟩) (atomLeft ⟨12452,by decide⟩) (atomRight ⟨12452,by decide⟩) := by
  have hs : atomSpan ⟨12452,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12452,by decide⟩ = (⟨148263641,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12452,by decide⟩ = (⟨500403349,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12452_0_0j0
  · exact n12452_0_0j1
  · exact n12452_0_0j2
  · exact n12452_0_0j3
  · exact n12452_0_0j4
  · exact n12452_0_0j5
  · exact n12452_0_0j6
  · exact n12452_0_0j7
  · exact n12452_0_0j8
  · exact n12452_0_0j9
  · exact n12452_0_0j10
private theorem n12453_0_0j0 : SpanFeatureComponent (atomOwner ⟨12453,by decide⟩) 141 (⟨500403349,707788800,by decide,by decide⟩ : ℚ) (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12453_0_0v (by simp) n12453_0_0t0
private theorem n12453_0_0j1 : SpanFeatureComponent (atomOwner ⟨12453,by decide⟩) 141 (⟨500403349,707788800,by decide,by decide⟩ : ℚ) (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12453_0_0v (by simp) n12453_0_0t1
private theorem n12453_0_0j2 : SpanFeatureComponent (atomOwner ⟨12453,by decide⟩) 141 (⟨500403349,707788800,by decide,by decide⟩ : ℚ) (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12453_0_0v (by simp) n12453_0_0t2
private theorem n12453_0_0j3 : SpanFeatureComponent (atomOwner ⟨12453,by decide⟩) 141 (⟨500403349,707788800,by decide,by decide⟩ : ℚ) (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12453_0_0v (by simp) n12453_0_0t3
private theorem n12453_0_0j5 : SpanFeatureComponent (atomOwner ⟨12453,by decide⟩) 141 (⟨500403349,707788800,by decide,by decide⟩ : ℚ) (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12453_0_0v (by simp) n12453_0_0t5
private theorem n12453_0_0j6 : SpanFeatureComponent (atomOwner ⟨12453,by decide⟩) 141 (⟨500403349,707788800,by decide,by decide⟩ : ℚ) (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12453_0_0v (fun _ => activeSpan141) n12453_0_0t6
private theorem n12453_0_0j7 : SpanFeatureComponent (atomOwner ⟨12453,by decide⟩) 141 (⟨500403349,707788800,by decide,by decide⟩ : ℚ) (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12453_0_0v (by simp) n12453_0_0t7
private theorem n12453_0_0j8 : SpanFeatureComponent (atomOwner ⟨12453,by decide⟩) 141 (⟨500403349,707788800,by decide,by decide⟩ : ℚ) (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12453_0_0v (by simp) n12453_0_0t8
private theorem n12453_0_0j9 : SpanFeatureComponent (atomOwner ⟨12453,by decide⟩) 141 (⟨500403349,707788800,by decide,by decide⟩ : ℚ) (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12453_0_0v (by simp) n12453_0_0t9
private theorem n12453_0_0j4 : SpanFeatureComponent (atomOwner ⟨12453,by decide⟩) 141 (⟨500403349,707788800,by decide,by decide⟩ : ℚ) (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12453_valid endpointValue12454_valid endpointPass12453_4
private theorem n12453_0_0j10 : SpanFeatureComponent (atomOwner ⟨12453,by decide⟩) 141 (⟨500403349,707788800,by decide,by decide⟩ : ℚ) (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12453_valid endpointValue12454_valid endpointPass12453_10
theorem atomReplay12453 : Numerics.SpanFeatureBounds (atomOwner ⟨12453,by decide⟩) (atomSpan ⟨12453,by decide⟩) (atomLeft ⟨12453,by decide⟩) (atomRight ⟨12453,by decide⟩) := by
  have hs : atomSpan ⟨12453,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12453,by decide⟩ = (⟨500403349,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12453,by decide⟩ = (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12453_0_0j0
  · exact n12453_0_0j1
  · exact n12453_0_0j2
  · exact n12453_0_0j3
  · exact n12453_0_0j4
  · exact n12453_0_0j5
  · exact n12453_0_0j6
  · exact n12453_0_0j7
  · exact n12453_0_0j8
  · exact n12453_0_0j9
  · exact n12453_0_0j10
private theorem n12454_0_0j0 : SpanFeatureComponent (atomOwner ⟨12454,by decide⟩) 141 (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) (⟨289601,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12454_0_0v (by simp) n12454_0_0t0
private theorem n12454_0_0j1 : SpanFeatureComponent (atomOwner ⟨12454,by decide⟩) 141 (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) (⟨289601,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12454_0_0v (by simp) n12454_0_0t1
private theorem n12454_0_0j2 : SpanFeatureComponent (atomOwner ⟨12454,by decide⟩) 141 (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) (⟨289601,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12454_0_0v (by simp) n12454_0_0t2
private theorem n12454_0_0j3 : SpanFeatureComponent (atomOwner ⟨12454,by decide⟩) 141 (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) (⟨289601,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12454_0_0v (by simp) n12454_0_0t3
private theorem n12454_0_0j5 : SpanFeatureComponent (atomOwner ⟨12454,by decide⟩) 141 (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) (⟨289601,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12454_0_0v (by simp) n12454_0_0t5
private theorem n12454_0_0j6 : SpanFeatureComponent (atomOwner ⟨12454,by decide⟩) 141 (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) (⟨289601,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12454_0_0v (fun _ => activeSpan141) n12454_0_0t6
private theorem n12454_0_0j7 : SpanFeatureComponent (atomOwner ⟨12454,by decide⟩) 141 (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) (⟨289601,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12454_0_0v (by simp) n12454_0_0t7
private theorem n12454_0_0j8 : SpanFeatureComponent (atomOwner ⟨12454,by decide⟩) 141 (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) (⟨289601,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12454_0_0v (by simp) n12454_0_0t8
private theorem n12454_0_0j9 : SpanFeatureComponent (atomOwner ⟨12454,by decide⟩) 141 (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) (⟨289601,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12454_0_0v (by simp) n12454_0_0t9
private theorem n12454_0_0j4 : SpanFeatureComponent (atomOwner ⟨12454,by decide⟩) 141 (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) (⟨289601,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12454_valid endpointValue12455_valid endpointPass12454_4
private theorem n12454_0_0j10 : SpanFeatureComponent (atomOwner ⟨12454,by decide⟩) 141 (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) (⟨289601,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12454_valid endpointValue12455_valid endpointPass12454_10
theorem atomReplay12454 : Numerics.SpanFeatureBounds (atomOwner ⟨12454,by decide⟩) (atomSpan ⟨12454,by decide⟩) (atomLeft ⟨12454,by decide⟩) (atomRight ⟨12454,by decide⟩) := by
  have hs : atomSpan ⟨12454,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12454,by decide⟩ = (⟨4003335433,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12454,by decide⟩ = (⟨289601,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12454_0_0j0
  · exact n12454_0_0j1
  · exact n12454_0_0j2
  · exact n12454_0_0j3
  · exact n12454_0_0j4
  · exact n12454_0_0j5
  · exact n12454_0_0j6
  · exact n12454_0_0j7
  · exact n12454_0_0j8
  · exact n12454_0_0j9
  · exact n12454_0_0j10
private theorem n12455_0_0j0 : SpanFeatureComponent (atomOwner ⟨12455,by decide⟩) 141 (⟨289601,409600,by decide,by decide⟩ : ℚ) (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12455_0_0v (by simp) n12455_0_0t0
private theorem n12455_0_0j1 : SpanFeatureComponent (atomOwner ⟨12455,by decide⟩) 141 (⟨289601,409600,by decide,by decide⟩ : ℚ) (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12455_0_0v (by simp) n12455_0_0t1
private theorem n12455_0_0j2 : SpanFeatureComponent (atomOwner ⟨12455,by decide⟩) 141 (⟨289601,409600,by decide,by decide⟩ : ℚ) (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12455_0_0v (by simp) n12455_0_0t2
private theorem n12455_0_0j3 : SpanFeatureComponent (atomOwner ⟨12455,by decide⟩) 141 (⟨289601,409600,by decide,by decide⟩ : ℚ) (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12455_0_0v (by simp) n12455_0_0t3
private theorem n12455_0_0j5 : SpanFeatureComponent (atomOwner ⟨12455,by decide⟩) 141 (⟨289601,409600,by decide,by decide⟩ : ℚ) (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12455_0_0v (by simp) n12455_0_0t5
private theorem n12455_0_0j6 : SpanFeatureComponent (atomOwner ⟨12455,by decide⟩) 141 (⟨289601,409600,by decide,by decide⟩ : ℚ) (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12455_0_0v (fun _ => activeSpan141) n12455_0_0t6
private theorem n12455_0_0j7 : SpanFeatureComponent (atomOwner ⟨12455,by decide⟩) 141 (⟨289601,409600,by decide,by decide⟩ : ℚ) (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12455_0_0v (by simp) n12455_0_0t7
private theorem n12455_0_0j8 : SpanFeatureComponent (atomOwner ⟨12455,by decide⟩) 141 (⟨289601,409600,by decide,by decide⟩ : ℚ) (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12455_0_0v (by simp) n12455_0_0t8
private theorem n12455_0_0j9 : SpanFeatureComponent (atomOwner ⟨12455,by decide⟩) 141 (⟨289601,409600,by decide,by decide⟩ : ℚ) (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12455_0_0v (by simp) n12455_0_0t9
private theorem n12455_0_0j4 : SpanFeatureComponent (atomOwner ⟨12455,by decide⟩) 141 (⟨289601,409600,by decide,by decide⟩ : ℚ) (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12455_valid endpointValue12456_valid endpointPass12455_4
private theorem n12455_0_0j10 : SpanFeatureComponent (atomOwner ⟨12455,by decide⟩) 141 (⟨289601,409600,by decide,by decide⟩ : ℚ) (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12455_valid endpointValue12456_valid endpointPass12455_10
theorem atomReplay12455 : Numerics.SpanFeatureBounds (atomOwner ⟨12455,by decide⟩) (atomSpan ⟨12455,by decide⟩) (atomLeft ⟨12455,by decide⟩) (atomRight ⟨12455,by decide⟩) := by
  have hs : atomSpan ⟨12455,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12455,by decide⟩ = (⟨289601,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12455,by decide⟩ = (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12455_0_0j0
  · exact n12455_0_0j1
  · exact n12455_0_0j2
  · exact n12455_0_0j3
  · exact n12455_0_0j4
  · exact n12455_0_0j5
  · exact n12455_0_0j6
  · exact n12455_0_0j7
  · exact n12455_0_0j8
  · exact n12455_0_0j9
  · exact n12455_0_0j10
private theorem n12456_0_0j0 : SpanFeatureComponent (atomOwner ⟨12456,by decide⟩) 141 (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) (⟨500457779,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12456_0_0v (by simp) n12456_0_0t0
private theorem n12456_0_0j1 : SpanFeatureComponent (atomOwner ⟨12456,by decide⟩) 141 (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) (⟨500457779,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12456_0_0v (by simp) n12456_0_0t1
private theorem n12456_0_0j2 : SpanFeatureComponent (atomOwner ⟨12456,by decide⟩) 141 (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) (⟨500457779,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12456_0_0v (by simp) n12456_0_0t2
private theorem n12456_0_0j3 : SpanFeatureComponent (atomOwner ⟨12456,by decide⟩) 141 (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) (⟨500457779,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12456_0_0v (by simp) n12456_0_0t3
private theorem n12456_0_0j5 : SpanFeatureComponent (atomOwner ⟨12456,by decide⟩) 141 (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) (⟨500457779,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12456_0_0v (by simp) n12456_0_0t5
private theorem n12456_0_0j6 : SpanFeatureComponent (atomOwner ⟨12456,by decide⟩) 141 (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) (⟨500457779,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12456_0_0v (fun _ => activeSpan141) n12456_0_0t6
private theorem n12456_0_0j7 : SpanFeatureComponent (atomOwner ⟨12456,by decide⟩) 141 (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) (⟨500457779,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12456_0_0v (by simp) n12456_0_0t7
private theorem n12456_0_0j8 : SpanFeatureComponent (atomOwner ⟨12456,by decide⟩) 141 (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) (⟨500457779,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12456_0_0v (by simp) n12456_0_0t8
private theorem n12456_0_0j9 : SpanFeatureComponent (atomOwner ⟨12456,by decide⟩) 141 (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) (⟨500457779,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12456_0_0v (by simp) n12456_0_0t9
private theorem n12456_0_0j4 : SpanFeatureComponent (atomOwner ⟨12456,by decide⟩) 141 (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) (⟨500457779,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12456_valid endpointValue12457_valid endpointPass12456_4
private theorem n12456_0_0j10 : SpanFeatureComponent (atomOwner ⟨12456,by decide⟩) 141 (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) (⟨500457779,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12456_valid endpointValue12457_valid endpointPass12456_10
theorem atomReplay12456 : Numerics.SpanFeatureBounds (atomOwner ⟨12456,by decide⟩) (atomSpan ⟨12456,by decide⟩) (atomLeft ⟨12456,by decide⟩) (atomRight ⟨12456,by decide⟩) := by
  have hs : atomSpan ⟨12456,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12456,by decide⟩ = (⟨4003553159,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12456,by decide⟩ = (⟨500457779,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12456_0_0j0
  · exact n12456_0_0j1
  · exact n12456_0_0j2
  · exact n12456_0_0j3
  · exact n12456_0_0j4
  · exact n12456_0_0j5
  · exact n12456_0_0j6
  · exact n12456_0_0j7
  · exact n12456_0_0j8
  · exact n12456_0_0j9
  · exact n12456_0_0j10
private theorem n12457_0_0j0 : SpanFeatureComponent (atomOwner ⟨12457,by decide⟩) 141 (⟨500457779,707788800,by decide,by decide⟩ : ℚ) (⟨148287831,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12457_0_0v (by simp) n12457_0_0t0
private theorem n12457_0_0j1 : SpanFeatureComponent (atomOwner ⟨12457,by decide⟩) 141 (⟨500457779,707788800,by decide,by decide⟩ : ℚ) (⟨148287831,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12457_0_0v (by simp) n12457_0_0t1
private theorem n12457_0_0j2 : SpanFeatureComponent (atomOwner ⟨12457,by decide⟩) 141 (⟨500457779,707788800,by decide,by decide⟩ : ℚ) (⟨148287831,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12457_0_0v (by simp) n12457_0_0t2
private theorem n12457_0_0j3 : SpanFeatureComponent (atomOwner ⟨12457,by decide⟩) 141 (⟨500457779,707788800,by decide,by decide⟩ : ℚ) (⟨148287831,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12457_0_0v (by simp) n12457_0_0t3
private theorem n12457_0_0j5 : SpanFeatureComponent (atomOwner ⟨12457,by decide⟩) 141 (⟨500457779,707788800,by decide,by decide⟩ : ℚ) (⟨148287831,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12457_0_0v (by simp) n12457_0_0t5
private theorem n12457_0_0j6 : SpanFeatureComponent (atomOwner ⟨12457,by decide⟩) 141 (⟨500457779,707788800,by decide,by decide⟩ : ℚ) (⟨148287831,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12457_0_0v (fun _ => activeSpan141) n12457_0_0t6
private theorem n12457_0_0j7 : SpanFeatureComponent (atomOwner ⟨12457,by decide⟩) 141 (⟨500457779,707788800,by decide,by decide⟩ : ℚ) (⟨148287831,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12457_0_0v (by simp) n12457_0_0t7
private theorem n12457_0_0j8 : SpanFeatureComponent (atomOwner ⟨12457,by decide⟩) 141 (⟨500457779,707788800,by decide,by decide⟩ : ℚ) (⟨148287831,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12457_0_0v (by simp) n12457_0_0t8
private theorem n12457_0_0j9 : SpanFeatureComponent (atomOwner ⟨12457,by decide⟩) 141 (⟨500457779,707788800,by decide,by decide⟩ : ℚ) (⟨148287831,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12457_0_0v (by simp) n12457_0_0t9
private theorem n12457_0_0j4 : SpanFeatureComponent (atomOwner ⟨12457,by decide⟩) 141 (⟨500457779,707788800,by decide,by decide⟩ : ℚ) (⟨148287831,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12457_valid endpointValue12458_valid endpointPass12457_4
private theorem n12457_0_0j10 : SpanFeatureComponent (atomOwner ⟨12457,by decide⟩) 141 (⟨500457779,707788800,by decide,by decide⟩ : ℚ) (⟨148287831,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12457_valid endpointValue12458_valid endpointPass12457_10
theorem atomReplay12457 : Numerics.SpanFeatureBounds (atomOwner ⟨12457,by decide⟩) (atomSpan ⟨12457,by decide⟩) (atomLeft ⟨12457,by decide⟩) (atomRight ⟨12457,by decide⟩) := by
  have hs : atomSpan ⟨12457,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12457,by decide⟩ = (⟨500457779,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12457,by decide⟩ = (⟨148287831,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12457_0_0j0
  · exact n12457_0_0j1
  · exact n12457_0_0j2
  · exact n12457_0_0j3
  · exact n12457_0_0j4
  · exact n12457_0_0j5
  · exact n12457_0_0j6
  · exact n12457_0_0j7
  · exact n12457_0_0j8
  · exact n12457_0_0j9
  · exact n12457_0_0j10
private theorem n12458_0_0j0 : SpanFeatureComponent (atomOwner ⟨12458,by decide⟩) 141 (⟨148287831,209715200,by decide,by decide⟩ : ℚ) (⟨62560637,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12458_0_0v (by simp) n12458_0_0t0
private theorem n12458_0_0j1 : SpanFeatureComponent (atomOwner ⟨12458,by decide⟩) 141 (⟨148287831,209715200,by decide,by decide⟩ : ℚ) (⟨62560637,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12458_0_0v (by simp) n12458_0_0t1
private theorem n12458_0_0j2 : SpanFeatureComponent (atomOwner ⟨12458,by decide⟩) 141 (⟨148287831,209715200,by decide,by decide⟩ : ℚ) (⟨62560637,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12458_0_0v (by simp) n12458_0_0t2
private theorem n12458_0_0j3 : SpanFeatureComponent (atomOwner ⟨12458,by decide⟩) 141 (⟨148287831,209715200,by decide,by decide⟩ : ℚ) (⟨62560637,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12458_0_0v (by simp) n12458_0_0t3
private theorem n12458_0_0j5 : SpanFeatureComponent (atomOwner ⟨12458,by decide⟩) 141 (⟨148287831,209715200,by decide,by decide⟩ : ℚ) (⟨62560637,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12458_0_0v (by simp) n12458_0_0t5
private theorem n12458_0_0j6 : SpanFeatureComponent (atomOwner ⟨12458,by decide⟩) 141 (⟨148287831,209715200,by decide,by decide⟩ : ℚ) (⟨62560637,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12458_0_0v (fun _ => activeSpan141) n12458_0_0t6
private theorem n12458_0_0j7 : SpanFeatureComponent (atomOwner ⟨12458,by decide⟩) 141 (⟨148287831,209715200,by decide,by decide⟩ : ℚ) (⟨62560637,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12458_0_0v (by simp) n12458_0_0t7
private theorem n12458_0_0j8 : SpanFeatureComponent (atomOwner ⟨12458,by decide⟩) 141 (⟨148287831,209715200,by decide,by decide⟩ : ℚ) (⟨62560637,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12458_0_0v (by simp) n12458_0_0t8
private theorem n12458_0_0j9 : SpanFeatureComponent (atomOwner ⟨12458,by decide⟩) 141 (⟨148287831,209715200,by decide,by decide⟩ : ℚ) (⟨62560637,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12458_0_0v (by simp) n12458_0_0t9
private theorem n12458_0_0j4 : SpanFeatureComponent (atomOwner ⟨12458,by decide⟩) 141 (⟨148287831,209715200,by decide,by decide⟩ : ℚ) (⟨62560637,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12458_valid endpointValue12459_valid endpointPass12458_4
private theorem n12458_0_0j10 : SpanFeatureComponent (atomOwner ⟨12458,by decide⟩) 141 (⟨148287831,209715200,by decide,by decide⟩ : ℚ) (⟨62560637,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12458_valid endpointValue12459_valid endpointPass12458_10
theorem atomReplay12458 : Numerics.SpanFeatureBounds (atomOwner ⟨12458,by decide⟩) (atomSpan ⟨12458,by decide⟩) (atomLeft ⟨12458,by decide⟩) (atomRight ⟨12458,by decide⟩) := by
  have hs : atomSpan ⟨12458,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12458,by decide⟩ = (⟨148287831,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12458,by decide⟩ = (⟨62560637,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12458_0_0j0
  · exact n12458_0_0j1
  · exact n12458_0_0j2
  · exact n12458_0_0j3
  · exact n12458_0_0j4
  · exact n12458_0_0j5
  · exact n12458_0_0j6
  · exact n12458_0_0j7
  · exact n12458_0_0j8
  · exact n12458_0_0j9
  · exact n12458_0_0j10
private theorem n12459_0_0j0 : SpanFeatureComponent (atomOwner ⟨12459,by decide⟩) 141 (⟨62560637,88473600,by decide,by decide⟩ : ℚ) (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12459_0_0v (by simp) n12459_0_0t0
private theorem n12459_0_0j1 : SpanFeatureComponent (atomOwner ⟨12459,by decide⟩) 141 (⟨62560637,88473600,by decide,by decide⟩ : ℚ) (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12459_0_0v (by simp) n12459_0_0t1
private theorem n12459_0_0j2 : SpanFeatureComponent (atomOwner ⟨12459,by decide⟩) 141 (⟨62560637,88473600,by decide,by decide⟩ : ℚ) (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12459_0_0v (by simp) n12459_0_0t2
private theorem n12459_0_0j3 : SpanFeatureComponent (atomOwner ⟨12459,by decide⟩) 141 (⟨62560637,88473600,by decide,by decide⟩ : ℚ) (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12459_0_0v (by simp) n12459_0_0t3
private theorem n12459_0_0j5 : SpanFeatureComponent (atomOwner ⟨12459,by decide⟩) 141 (⟨62560637,88473600,by decide,by decide⟩ : ℚ) (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12459_0_0v (by simp) n12459_0_0t5
private theorem n12459_0_0j6 : SpanFeatureComponent (atomOwner ⟨12459,by decide⟩) 141 (⟨62560637,88473600,by decide,by decide⟩ : ℚ) (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12459_0_0v (fun _ => activeSpan141) n12459_0_0t6
private theorem n12459_0_0j7 : SpanFeatureComponent (atomOwner ⟨12459,by decide⟩) 141 (⟨62560637,88473600,by decide,by decide⟩ : ℚ) (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12459_0_0v (by simp) n12459_0_0t7
private theorem n12459_0_0j8 : SpanFeatureComponent (atomOwner ⟨12459,by decide⟩) 141 (⟨62560637,88473600,by decide,by decide⟩ : ℚ) (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12459_0_0v (by simp) n12459_0_0t8
private theorem n12459_0_0j9 : SpanFeatureComponent (atomOwner ⟨12459,by decide⟩) 141 (⟨62560637,88473600,by decide,by decide⟩ : ℚ) (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12459_0_0v (by simp) n12459_0_0t9
private theorem n12459_0_0j4 : SpanFeatureComponent (atomOwner ⟨12459,by decide⟩) 141 (⟨62560637,88473600,by decide,by decide⟩ : ℚ) (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12459_valid endpointValue12460_valid endpointPass12459_4
private theorem n12459_0_0j10 : SpanFeatureComponent (atomOwner ⟨12459,by decide⟩) 141 (⟨62560637,88473600,by decide,by decide⟩ : ℚ) (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12459_valid endpointValue12460_valid endpointPass12459_10
theorem atomReplay12459 : Numerics.SpanFeatureBounds (atomOwner ⟨12459,by decide⟩) (atomSpan ⟨12459,by decide⟩) (atomLeft ⟨12459,by decide⟩) (atomRight ⟨12459,by decide⟩) := by
  have hs : atomSpan ⟨12459,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12459,by decide⟩ = (⟨62560637,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12459,by decide⟩ = (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12459_0_0j0
  · exact n12459_0_0j1
  · exact n12459_0_0j2
  · exact n12459_0_0j3
  · exact n12459_0_0j4
  · exact n12459_0_0j5
  · exact n12459_0_0j6
  · exact n12459_0_0j7
  · exact n12459_0_0j8
  · exact n12459_0_0j9
  · exact n12459_0_0j10
private theorem n12460_0_0j0 : SpanFeatureComponent (atomOwner ⟨12460,by decide⟩) 141 (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) (⟨18537499,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12460_0_0v (by simp) n12460_0_0t0
private theorem n12460_0_0j1 : SpanFeatureComponent (atomOwner ⟨12460,by decide⟩) 141 (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) (⟨18537499,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12460_0_0v (by simp) n12460_0_0t1
private theorem n12460_0_0j2 : SpanFeatureComponent (atomOwner ⟨12460,by decide⟩) 141 (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) (⟨18537499,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12460_0_0v (by simp) n12460_0_0t2
private theorem n12460_0_0j3 : SpanFeatureComponent (atomOwner ⟨12460,by decide⟩) 141 (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) (⟨18537499,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12460_0_0v (by simp) n12460_0_0t3
private theorem n12460_0_0j5 : SpanFeatureComponent (atomOwner ⟨12460,by decide⟩) 141 (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) (⟨18537499,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12460_0_0v (by simp) n12460_0_0t5
private theorem n12460_0_0j6 : SpanFeatureComponent (atomOwner ⟨12460,by decide⟩) 141 (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) (⟨18537499,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12460_0_0v (fun _ => activeSpan141) n12460_0_0t6
private theorem n12460_0_0j7 : SpanFeatureComponent (atomOwner ⟨12460,by decide⟩) 141 (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) (⟨18537499,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12460_0_0v (by simp) n12460_0_0t7
private theorem n12460_0_0j8 : SpanFeatureComponent (atomOwner ⟨12460,by decide⟩) 141 (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) (⟨18537499,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12460_0_0v (by simp) n12460_0_0t8
private theorem n12460_0_0j9 : SpanFeatureComponent (atomOwner ⟨12460,by decide⟩) 141 (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) (⟨18537499,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12460_0_0v (by simp) n12460_0_0t9
private theorem n12460_0_0j4 : SpanFeatureComponent (atomOwner ⟨12460,by decide⟩) 141 (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) (⟨18537499,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12460_valid endpointValue12461_valid endpointPass12460_4
private theorem n12460_0_0j10 : SpanFeatureComponent (atomOwner ⟨12460,by decide⟩) 141 (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) (⟨18537499,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12460_valid endpointValue12461_valid endpointPass12460_10
theorem atomReplay12460 : Numerics.SpanFeatureBounds (atomOwner ⟨12460,by decide⟩) (atomSpan ⟨12460,by decide⟩) (atomLeft ⟨12460,by decide⟩) (atomRight ⟨12460,by decide⟩) := by
  have hs : atomSpan ⟨12460,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12460,by decide⟩ = (⟨4003990219,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12460,by decide⟩ = (⟨18537499,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12460_0_0j0
  · exact n12460_0_0j1
  · exact n12460_0_0j2
  · exact n12460_0_0j3
  · exact n12460_0_0j4
  · exact n12460_0_0j5
  · exact n12460_0_0j6
  · exact n12460_0_0j7
  · exact n12460_0_0j8
  · exact n12460_0_0j9
  · exact n12460_0_0j10
private theorem n12461_0_0j0 : SpanFeatureComponent (atomOwner ⟨12461,by decide⟩) 141 (⟨18537499,26214400,by decide,by decide⟩ : ℚ) (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12461_0_0v (by simp) n12461_0_0t0
private theorem n12461_0_0j1 : SpanFeatureComponent (atomOwner ⟨12461,by decide⟩) 141 (⟨18537499,26214400,by decide,by decide⟩ : ℚ) (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12461_0_0v (by simp) n12461_0_0t1
private theorem n12461_0_0j2 : SpanFeatureComponent (atomOwner ⟨12461,by decide⟩) 141 (⟨18537499,26214400,by decide,by decide⟩ : ℚ) (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12461_0_0v (by simp) n12461_0_0t2
private theorem n12461_0_0j3 : SpanFeatureComponent (atomOwner ⟨12461,by decide⟩) 141 (⟨18537499,26214400,by decide,by decide⟩ : ℚ) (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12461_0_0v (by simp) n12461_0_0t3
private theorem n12461_0_0j5 : SpanFeatureComponent (atomOwner ⟨12461,by decide⟩) 141 (⟨18537499,26214400,by decide,by decide⟩ : ℚ) (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12461_0_0v (by simp) n12461_0_0t5
private theorem n12461_0_0j6 : SpanFeatureComponent (atomOwner ⟨12461,by decide⟩) 141 (⟨18537499,26214400,by decide,by decide⟩ : ℚ) (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12461_0_0v (fun _ => activeSpan141) n12461_0_0t6
private theorem n12461_0_0j7 : SpanFeatureComponent (atomOwner ⟨12461,by decide⟩) 141 (⟨18537499,26214400,by decide,by decide⟩ : ℚ) (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12461_0_0v (by simp) n12461_0_0t7
private theorem n12461_0_0j8 : SpanFeatureComponent (atomOwner ⟨12461,by decide⟩) 141 (⟨18537499,26214400,by decide,by decide⟩ : ℚ) (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12461_0_0v (by simp) n12461_0_0t8
private theorem n12461_0_0j9 : SpanFeatureComponent (atomOwner ⟨12461,by decide⟩) 141 (⟨18537499,26214400,by decide,by decide⟩ : ℚ) (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12461_0_0v (by simp) n12461_0_0t9
private theorem n12461_0_0j4 : SpanFeatureComponent (atomOwner ⟨12461,by decide⟩) 141 (⟨18537499,26214400,by decide,by decide⟩ : ℚ) (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12461_valid endpointValue12462_valid endpointPass12461_4
private theorem n12461_0_0j10 : SpanFeatureComponent (atomOwner ⟨12461,by decide⟩) 141 (⟨18537499,26214400,by decide,by decide⟩ : ℚ) (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12461_valid endpointValue12462_valid endpointPass12461_10
theorem atomReplay12461 : Numerics.SpanFeatureBounds (atomOwner ⟨12461,by decide⟩) (atomSpan ⟨12461,by decide⟩) (atomLeft ⟨12461,by decide⟩) (atomRight ⟨12461,by decide⟩) := by
  have hs : atomSpan ⟨12461,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12461,by decide⟩ = (⟨18537499,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12461,by decide⟩ = (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12461_0_0j0
  · exact n12461_0_0j1
  · exact n12461_0_0j2
  · exact n12461_0_0j3
  · exact n12461_0_0j4
  · exact n12461_0_0j5
  · exact n12461_0_0j6
  · exact n12461_0_0j7
  · exact n12461_0_0j8
  · exact n12461_0_0j9
  · exact n12461_0_0j10
private theorem n12462_0_0j0 : SpanFeatureComponent (atomOwner ⟨12462,by decide⟩) 141 (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) (⟨977617,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12462_0_0v (by simp) n12462_0_0t0
private theorem n12462_0_0j1 : SpanFeatureComponent (atomOwner ⟨12462,by decide⟩) 141 (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) (⟨977617,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12462_0_0v (by simp) n12462_0_0t1
private theorem n12462_0_0j2 : SpanFeatureComponent (atomOwner ⟨12462,by decide⟩) 141 (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) (⟨977617,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12462_0_0v (by simp) n12462_0_0t2
private theorem n12462_0_0j3 : SpanFeatureComponent (atomOwner ⟨12462,by decide⟩) 141 (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) (⟨977617,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12462_0_0v (by simp) n12462_0_0t3
private theorem n12462_0_0j5 : SpanFeatureComponent (atomOwner ⟨12462,by decide⟩) 141 (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) (⟨977617,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12462_0_0v (by simp) n12462_0_0t5
private theorem n12462_0_0j6 : SpanFeatureComponent (atomOwner ⟨12462,by decide⟩) 141 (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) (⟨977617,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12462_0_0v (fun _ => activeSpan141) n12462_0_0t6
private theorem n12462_0_0j7 : SpanFeatureComponent (atomOwner ⟨12462,by decide⟩) 141 (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) (⟨977617,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12462_0_0v (by simp) n12462_0_0t7
private theorem n12462_0_0j8 : SpanFeatureComponent (atomOwner ⟨12462,by decide⟩) 141 (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) (⟨977617,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12462_0_0v (by simp) n12462_0_0t8
private theorem n12462_0_0j9 : SpanFeatureComponent (atomOwner ⟨12462,by decide⟩) 141 (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) (⟨977617,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12462_0_0v (by simp) n12462_0_0t9
private theorem n12462_0_0j4 : SpanFeatureComponent (atomOwner ⟨12462,by decide⟩) 141 (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) (⟨977617,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12462_valid endpointValue12463_valid endpointPass12462_4
private theorem n12462_0_0j10 : SpanFeatureComponent (atomOwner ⟨12462,by decide⟩) 141 (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) (⟨977617,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12462_valid endpointValue12463_valid endpointPass12462_10
theorem atomReplay12462 : Numerics.SpanFeatureBounds (atomOwner ⟨12462,by decide⟩) (atomSpan ⟨12462,by decide⟩) (atomLeft ⟨12462,by decide⟩) (atomRight ⟨12462,by decide⟩) := by
  have hs : atomSpan ⟨12462,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12462,by decide⟩ = (⟨4004209457,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12462,by decide⟩ = (⟨977617,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12462_0_0j0
  · exact n12462_0_0j1
  · exact n12462_0_0j2
  · exact n12462_0_0j3
  · exact n12462_0_0j4
  · exact n12462_0_0j5
  · exact n12462_0_0j6
  · exact n12462_0_0j7
  · exact n12462_0_0j8
  · exact n12462_0_0j9
  · exact n12462_0_0j10
private theorem n12463_0_0j0 : SpanFeatureComponent (atomOwner ⟨12463,by decide⟩) 141 (⟨977617,1382400,by decide,by decide⟩ : ℚ) (⟨148312189,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12463_0_0v (by simp) n12463_0_0t0
private theorem n12463_0_0j1 : SpanFeatureComponent (atomOwner ⟨12463,by decide⟩) 141 (⟨977617,1382400,by decide,by decide⟩ : ℚ) (⟨148312189,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12463_0_0v (by simp) n12463_0_0t1
private theorem n12463_0_0j2 : SpanFeatureComponent (atomOwner ⟨12463,by decide⟩) 141 (⟨977617,1382400,by decide,by decide⟩ : ℚ) (⟨148312189,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12463_0_0v (by simp) n12463_0_0t2
private theorem n12463_0_0j3 : SpanFeatureComponent (atomOwner ⟨12463,by decide⟩) 141 (⟨977617,1382400,by decide,by decide⟩ : ℚ) (⟨148312189,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12463_0_0v (by simp) n12463_0_0t3
private theorem n12463_0_0j5 : SpanFeatureComponent (atomOwner ⟨12463,by decide⟩) 141 (⟨977617,1382400,by decide,by decide⟩ : ℚ) (⟨148312189,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12463_0_0v (by simp) n12463_0_0t5
private theorem n12463_0_0j6 : SpanFeatureComponent (atomOwner ⟨12463,by decide⟩) 141 (⟨977617,1382400,by decide,by decide⟩ : ℚ) (⟨148312189,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12463_0_0v (fun _ => activeSpan141) n12463_0_0t6
private theorem n12463_0_0j7 : SpanFeatureComponent (atomOwner ⟨12463,by decide⟩) 141 (⟨977617,1382400,by decide,by decide⟩ : ℚ) (⟨148312189,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12463_0_0v (by simp) n12463_0_0t7
private theorem n12463_0_0j8 : SpanFeatureComponent (atomOwner ⟨12463,by decide⟩) 141 (⟨977617,1382400,by decide,by decide⟩ : ℚ) (⟨148312189,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12463_0_0v (by simp) n12463_0_0t8
private theorem n12463_0_0j9 : SpanFeatureComponent (atomOwner ⟨12463,by decide⟩) 141 (⟨977617,1382400,by decide,by decide⟩ : ℚ) (⟨148312189,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12463_0_0v (by simp) n12463_0_0t9
private theorem n12463_0_0j4 : SpanFeatureComponent (atomOwner ⟨12463,by decide⟩) 141 (⟨977617,1382400,by decide,by decide⟩ : ℚ) (⟨148312189,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12463_valid endpointValue12464_valid endpointPass12463_4
private theorem n12463_0_0j10 : SpanFeatureComponent (atomOwner ⟨12463,by decide⟩) 141 (⟨977617,1382400,by decide,by decide⟩ : ℚ) (⟨148312189,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12463_valid endpointValue12464_valid endpointPass12463_10
theorem atomReplay12463 : Numerics.SpanFeatureBounds (atomOwner ⟨12463,by decide⟩) (atomSpan ⟨12463,by decide⟩) (atomLeft ⟨12463,by decide⟩) (atomRight ⟨12463,by decide⟩) := by
  have hs : atomSpan ⟨12463,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12463,by decide⟩ = (⟨977617,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12463,by decide⟩ = (⟨148312189,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12463_0_0j0
  · exact n12463_0_0j1
  · exact n12463_0_0j2
  · exact n12463_0_0j3
  · exact n12463_0_0j4
  · exact n12463_0_0j5
  · exact n12463_0_0j6
  · exact n12463_0_0j7
  · exact n12463_0_0j8
  · exact n12463_0_0j9
  · exact n12463_0_0j10
private theorem n12464_0_0j0 : SpanFeatureComponent (atomOwner ⟨12464,by decide⟩) 141 (⟨148312189,209715200,by decide,by decide⟩ : ℚ) (⟨500567383,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12464_0_0v (by simp) n12464_0_0t0
private theorem n12464_0_0j1 : SpanFeatureComponent (atomOwner ⟨12464,by decide⟩) 141 (⟨148312189,209715200,by decide,by decide⟩ : ℚ) (⟨500567383,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12464_0_0v (by simp) n12464_0_0t1
private theorem n12464_0_0j2 : SpanFeatureComponent (atomOwner ⟨12464,by decide⟩) 141 (⟨148312189,209715200,by decide,by decide⟩ : ℚ) (⟨500567383,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12464_0_0v (by simp) n12464_0_0t2
private theorem n12464_0_0j3 : SpanFeatureComponent (atomOwner ⟨12464,by decide⟩) 141 (⟨148312189,209715200,by decide,by decide⟩ : ℚ) (⟨500567383,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12464_0_0v (by simp) n12464_0_0t3
private theorem n12464_0_0j5 : SpanFeatureComponent (atomOwner ⟨12464,by decide⟩) 141 (⟨148312189,209715200,by decide,by decide⟩ : ℚ) (⟨500567383,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12464_0_0v (by simp) n12464_0_0t5
private theorem n12464_0_0j6 : SpanFeatureComponent (atomOwner ⟨12464,by decide⟩) 141 (⟨148312189,209715200,by decide,by decide⟩ : ℚ) (⟨500567383,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12464_0_0v (fun _ => activeSpan141) n12464_0_0t6
private theorem n12464_0_0j7 : SpanFeatureComponent (atomOwner ⟨12464,by decide⟩) 141 (⟨148312189,209715200,by decide,by decide⟩ : ℚ) (⟨500567383,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12464_0_0v (by simp) n12464_0_0t7
private theorem n12464_0_0j8 : SpanFeatureComponent (atomOwner ⟨12464,by decide⟩) 141 (⟨148312189,209715200,by decide,by decide⟩ : ℚ) (⟨500567383,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12464_0_0v (by simp) n12464_0_0t8
private theorem n12464_0_0j9 : SpanFeatureComponent (atomOwner ⟨12464,by decide⟩) 141 (⟨148312189,209715200,by decide,by decide⟩ : ℚ) (⟨500567383,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12464_0_0v (by simp) n12464_0_0t9
private theorem n12464_0_0j4 : SpanFeatureComponent (atomOwner ⟨12464,by decide⟩) 141 (⟨148312189,209715200,by decide,by decide⟩ : ℚ) (⟨500567383,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12464_valid endpointValue12465_valid endpointPass12464_4
private theorem n12464_0_0j10 : SpanFeatureComponent (atomOwner ⟨12464,by decide⟩) 141 (⟨148312189,209715200,by decide,by decide⟩ : ℚ) (⟨500567383,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12464_valid endpointValue12465_valid endpointPass12464_10
theorem atomReplay12464 : Numerics.SpanFeatureBounds (atomOwner ⟨12464,by decide⟩) (atomSpan ⟨12464,by decide⟩) (atomLeft ⟨12464,by decide⟩) (atomRight ⟨12464,by decide⟩) := by
  have hs : atomSpan ⟨12464,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12464,by decide⟩ = (⟨148312189,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12464,by decide⟩ = (⟨500567383,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12464_0_0j0
  · exact n12464_0_0j1
  · exact n12464_0_0j2
  · exact n12464_0_0j3
  · exact n12464_0_0j4
  · exact n12464_0_0j5
  · exact n12464_0_0j6
  · exact n12464_0_0j7
  · exact n12464_0_0j8
  · exact n12464_0_0j9
  · exact n12464_0_0j10
private theorem n12465_0_0j0 : SpanFeatureComponent (atomOwner ⟨12465,by decide⟩) 141 (⟨500567383,707788800,by decide,by decide⟩ : ℚ) (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12465_0_0v (by simp) n12465_0_0t0
private theorem n12465_0_0j1 : SpanFeatureComponent (atomOwner ⟨12465,by decide⟩) 141 (⟨500567383,707788800,by decide,by decide⟩ : ℚ) (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12465_0_0v (by simp) n12465_0_0t1
private theorem n12465_0_0j2 : SpanFeatureComponent (atomOwner ⟨12465,by decide⟩) 141 (⟨500567383,707788800,by decide,by decide⟩ : ℚ) (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12465_0_0v (by simp) n12465_0_0t2
private theorem n12465_0_0j3 : SpanFeatureComponent (atomOwner ⟨12465,by decide⟩) 141 (⟨500567383,707788800,by decide,by decide⟩ : ℚ) (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12465_0_0v (by simp) n12465_0_0t3
private theorem n12465_0_0j5 : SpanFeatureComponent (atomOwner ⟨12465,by decide⟩) 141 (⟨500567383,707788800,by decide,by decide⟩ : ℚ) (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12465_0_0v (by simp) n12465_0_0t5
private theorem n12465_0_0j6 : SpanFeatureComponent (atomOwner ⟨12465,by decide⟩) 141 (⟨500567383,707788800,by decide,by decide⟩ : ℚ) (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12465_0_0v (fun _ => activeSpan141) n12465_0_0t6
private theorem n12465_0_0j7 : SpanFeatureComponent (atomOwner ⟨12465,by decide⟩) 141 (⟨500567383,707788800,by decide,by decide⟩ : ℚ) (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12465_0_0v (by simp) n12465_0_0t7
private theorem n12465_0_0j8 : SpanFeatureComponent (atomOwner ⟨12465,by decide⟩) 141 (⟨500567383,707788800,by decide,by decide⟩ : ℚ) (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12465_0_0v (by simp) n12465_0_0t8
private theorem n12465_0_0j9 : SpanFeatureComponent (atomOwner ⟨12465,by decide⟩) 141 (⟨500567383,707788800,by decide,by decide⟩ : ℚ) (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12465_0_0v (by simp) n12465_0_0t9
private theorem n12465_0_0j4 : SpanFeatureComponent (atomOwner ⟨12465,by decide⟩) 141 (⟨500567383,707788800,by decide,by decide⟩ : ℚ) (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12465_valid endpointValue12466_valid endpointPass12465_4
private theorem n12465_0_0j10 : SpanFeatureComponent (atomOwner ⟨12465,by decide⟩) 141 (⟨500567383,707788800,by decide,by decide⟩ : ℚ) (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12465_valid endpointValue12466_valid endpointPass12465_10
theorem atomReplay12465 : Numerics.SpanFeatureBounds (atomOwner ⟨12465,by decide⟩) (atomSpan ⟨12465,by decide⟩) (atomLeft ⟨12465,by decide⟩) (atomRight ⟨12465,by decide⟩) := by
  have hs : atomSpan ⟨12465,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12465,by decide⟩ = (⟨500567383,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12465,by decide⟩ = (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12465_0_0j0
  · exact n12465_0_0j1
  · exact n12465_0_0j2
  · exact n12465_0_0j3
  · exact n12465_0_0j4
  · exact n12465_0_0j5
  · exact n12465_0_0j6
  · exact n12465_0_0j7
  · exact n12465_0_0j8
  · exact n12465_0_0j9
  · exact n12465_0_0j10
private theorem n12466_0_0j0 : SpanFeatureComponent (atomOwner ⟨12466,by decide⟩) 141 (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) (⟨2317569,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12466_0_0v (by simp) n12466_0_0t0
private theorem n12466_0_0j1 : SpanFeatureComponent (atomOwner ⟨12466,by decide⟩) 141 (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) (⟨2317569,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12466_0_0v (by simp) n12466_0_0t1
private theorem n12466_0_0j2 : SpanFeatureComponent (atomOwner ⟨12466,by decide⟩) 141 (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) (⟨2317569,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12466_0_0v (by simp) n12466_0_0t2
private theorem n12466_0_0j3 : SpanFeatureComponent (atomOwner ⟨12466,by decide⟩) 141 (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) (⟨2317569,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12466_0_0v (by simp) n12466_0_0t3
private theorem n12466_0_0j5 : SpanFeatureComponent (atomOwner ⟨12466,by decide⟩) 141 (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) (⟨2317569,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12466_0_0v (by simp) n12466_0_0t5
private theorem n12466_0_0j6 : SpanFeatureComponent (atomOwner ⟨12466,by decide⟩) 141 (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) (⟨2317569,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12466_0_0v (fun _ => activeSpan141) n12466_0_0t6
private theorem n12466_0_0j7 : SpanFeatureComponent (atomOwner ⟨12466,by decide⟩) 141 (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) (⟨2317569,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12466_0_0v (by simp) n12466_0_0t7
private theorem n12466_0_0j8 : SpanFeatureComponent (atomOwner ⟨12466,by decide⟩) 141 (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) (⟨2317569,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12466_0_0v (by simp) n12466_0_0t8
private theorem n12466_0_0j9 : SpanFeatureComponent (atomOwner ⟨12466,by decide⟩) 141 (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) (⟨2317569,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12466_0_0v (by simp) n12466_0_0t9
private theorem n12466_0_0j4 : SpanFeatureComponent (atomOwner ⟨12466,by decide⟩) 141 (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) (⟨2317569,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12466_valid endpointValue12467_valid endpointPass12466_4
private theorem n12466_0_0j10 : SpanFeatureComponent (atomOwner ⟨12466,by decide⟩) 141 (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) (⟨2317569,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12466_valid endpointValue12467_valid endpointPass12466_10
theorem atomReplay12466 : Numerics.SpanFeatureBounds (atomOwner ⟨12466,by decide⟩) (atomSpan ⟨12466,by decide⟩) (atomLeft ⟨12466,by decide⟩) (atomRight ⟨12466,by decide⟩) := by
  have hs : atomSpan ⟨12466,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12466,by decide⟩ = (⟨4004649109,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12466,by decide⟩ = (⟨2317569,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12466_0_0j0
  · exact n12466_0_0j1
  · exact n12466_0_0j2
  · exact n12466_0_0j3
  · exact n12466_0_0j4
  · exact n12466_0_0j5
  · exact n12466_0_0j6
  · exact n12466_0_0j7
  · exact n12466_0_0j8
  · exact n12466_0_0j9
  · exact n12466_0_0j10
private theorem n12467_0_0j0 : SpanFeatureComponent (atomOwner ⟨12467,by decide⟩) 141 (⟨2317569,3276800,by decide,by decide⟩ : ℚ) (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12467_0_0v (by simp) n12467_0_0t0
private theorem n12467_0_0j1 : SpanFeatureComponent (atomOwner ⟨12467,by decide⟩) 141 (⟨2317569,3276800,by decide,by decide⟩ : ℚ) (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12467_0_0v (by simp) n12467_0_0t1
private theorem n12467_0_0j2 : SpanFeatureComponent (atomOwner ⟨12467,by decide⟩) 141 (⟨2317569,3276800,by decide,by decide⟩ : ℚ) (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12467_0_0v (by simp) n12467_0_0t2
private theorem n12467_0_0j3 : SpanFeatureComponent (atomOwner ⟨12467,by decide⟩) 141 (⟨2317569,3276800,by decide,by decide⟩ : ℚ) (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12467_0_0v (by simp) n12467_0_0t3
private theorem n12467_0_0j5 : SpanFeatureComponent (atomOwner ⟨12467,by decide⟩) 141 (⟨2317569,3276800,by decide,by decide⟩ : ℚ) (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12467_0_0v (by simp) n12467_0_0t5
private theorem n12467_0_0j6 : SpanFeatureComponent (atomOwner ⟨12467,by decide⟩) 141 (⟨2317569,3276800,by decide,by decide⟩ : ℚ) (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12467_0_0v (fun _ => activeSpan141) n12467_0_0t6
private theorem n12467_0_0j7 : SpanFeatureComponent (atomOwner ⟨12467,by decide⟩) 141 (⟨2317569,3276800,by decide,by decide⟩ : ℚ) (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12467_0_0v (by simp) n12467_0_0t7
private theorem n12467_0_0j8 : SpanFeatureComponent (atomOwner ⟨12467,by decide⟩) 141 (⟨2317569,3276800,by decide,by decide⟩ : ℚ) (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12467_0_0v (by simp) n12467_0_0t8
private theorem n12467_0_0j9 : SpanFeatureComponent (atomOwner ⟨12467,by decide⟩) 141 (⟨2317569,3276800,by decide,by decide⟩ : ℚ) (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12467_0_0v (by simp) n12467_0_0t9
private theorem n12467_0_0j4 : SpanFeatureComponent (atomOwner ⟨12467,by decide⟩) 141 (⟨2317569,3276800,by decide,by decide⟩ : ℚ) (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12467_valid endpointValue12468_valid endpointPass12467_4
private theorem n12467_0_0j10 : SpanFeatureComponent (atomOwner ⟨12467,by decide⟩) 141 (⟨2317569,3276800,by decide,by decide⟩ : ℚ) (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12467_valid endpointValue12468_valid endpointPass12467_10
theorem atomReplay12467 : Numerics.SpanFeatureBounds (atomOwner ⟨12467,by decide⟩) (atomSpan ⟨12467,by decide⟩) (atomLeft ⟨12467,by decide⟩) (atomRight ⟨12467,by decide⟩) := by
  have hs : atomSpan ⟨12467,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12467,by decide⟩ = (⟨2317569,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12467,by decide⟩ = (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12467_0_0j0
  · exact n12467_0_0j1
  · exact n12467_0_0j2
  · exact n12467_0_0j3
  · exact n12467_0_0j4
  · exact n12467_0_0j5
  · exact n12467_0_0j6
  · exact n12467_0_0j7
  · exact n12467_0_0j8
  · exact n12467_0_0j9
  · exact n12467_0_0j10
private theorem n12468_0_0j0 : SpanFeatureComponent (atomOwner ⟨12468,by decide⟩) 141 (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) (⟨500622461,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12468_0_0v (by simp) n12468_0_0t0
private theorem n12468_0_0j1 : SpanFeatureComponent (atomOwner ⟨12468,by decide⟩) 141 (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) (⟨500622461,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12468_0_0v (by simp) n12468_0_0t1
private theorem n12468_0_0j2 : SpanFeatureComponent (atomOwner ⟨12468,by decide⟩) 141 (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) (⟨500622461,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12468_0_0v (by simp) n12468_0_0t2
private theorem n12468_0_0j3 : SpanFeatureComponent (atomOwner ⟨12468,by decide⟩) 141 (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) (⟨500622461,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12468_0_0v (by simp) n12468_0_0t3
private theorem n12468_0_0j5 : SpanFeatureComponent (atomOwner ⟨12468,by decide⟩) 141 (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) (⟨500622461,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12468_0_0v (by simp) n12468_0_0t5
private theorem n12468_0_0j6 : SpanFeatureComponent (atomOwner ⟨12468,by decide⟩) 141 (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) (⟨500622461,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12468_0_0v (fun _ => activeSpan141) n12468_0_0t6
private theorem n12468_0_0j7 : SpanFeatureComponent (atomOwner ⟨12468,by decide⟩) 141 (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) (⟨500622461,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12468_0_0v (by simp) n12468_0_0t7
private theorem n12468_0_0j8 : SpanFeatureComponent (atomOwner ⟨12468,by decide⟩) 141 (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) (⟨500622461,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12468_0_0v (by simp) n12468_0_0t8
private theorem n12468_0_0j9 : SpanFeatureComponent (atomOwner ⟨12468,by decide⟩) 141 (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) (⟨500622461,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12468_0_0v (by simp) n12468_0_0t9
private theorem n12468_0_0j4 : SpanFeatureComponent (atomOwner ⟨12468,by decide⟩) 141 (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) (⟨500622461,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12468_valid endpointValue12469_valid endpointPass12468_4
private theorem n12468_0_0j10 : SpanFeatureComponent (atomOwner ⟨12468,by decide⟩) 141 (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) (⟨500622461,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12468_valid endpointValue12469_valid endpointPass12468_10
theorem atomReplay12468 : Numerics.SpanFeatureBounds (atomOwner ⟨12468,by decide⟩) (atomSpan ⟨12468,by decide⟩) (atomLeft ⟨12468,by decide⟩) (atomRight ⟨12468,by decide⟩) := by
  have hs : atomSpan ⟨12468,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12468,by decide⟩ = (⟨4004869427,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12468,by decide⟩ = (⟨500622461,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12468_0_0j0
  · exact n12468_0_0j1
  · exact n12468_0_0j2
  · exact n12468_0_0j3
  · exact n12468_0_0j4
  · exact n12468_0_0j5
  · exact n12468_0_0j6
  · exact n12468_0_0j7
  · exact n12468_0_0j8
  · exact n12468_0_0j9
  · exact n12468_0_0j10
private theorem n12469_0_0j0 : SpanFeatureComponent (atomOwner ⟨12469,by decide⟩) 141 (⟨500622461,707788800,by decide,by decide⟩ : ℚ) (⟨148336667,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12469_0_0v (by simp) n12469_0_0t0
private theorem n12469_0_0j1 : SpanFeatureComponent (atomOwner ⟨12469,by decide⟩) 141 (⟨500622461,707788800,by decide,by decide⟩ : ℚ) (⟨148336667,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12469_0_0v (by simp) n12469_0_0t1
private theorem n12469_0_0j2 : SpanFeatureComponent (atomOwner ⟨12469,by decide⟩) 141 (⟨500622461,707788800,by decide,by decide⟩ : ℚ) (⟨148336667,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12469_0_0v (by simp) n12469_0_0t2
private theorem n12469_0_0j3 : SpanFeatureComponent (atomOwner ⟨12469,by decide⟩) 141 (⟨500622461,707788800,by decide,by decide⟩ : ℚ) (⟨148336667,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12469_0_0v (by simp) n12469_0_0t3
private theorem n12469_0_0j5 : SpanFeatureComponent (atomOwner ⟨12469,by decide⟩) 141 (⟨500622461,707788800,by decide,by decide⟩ : ℚ) (⟨148336667,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12469_0_0v (by simp) n12469_0_0t5
private theorem n12469_0_0j6 : SpanFeatureComponent (atomOwner ⟨12469,by decide⟩) 141 (⟨500622461,707788800,by decide,by decide⟩ : ℚ) (⟨148336667,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12469_0_0v (fun _ => activeSpan141) n12469_0_0t6
private theorem n12469_0_0j7 : SpanFeatureComponent (atomOwner ⟨12469,by decide⟩) 141 (⟨500622461,707788800,by decide,by decide⟩ : ℚ) (⟨148336667,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12469_0_0v (by simp) n12469_0_0t7
private theorem n12469_0_0j8 : SpanFeatureComponent (atomOwner ⟨12469,by decide⟩) 141 (⟨500622461,707788800,by decide,by decide⟩ : ℚ) (⟨148336667,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12469_0_0v (by simp) n12469_0_0t8
private theorem n12469_0_0j9 : SpanFeatureComponent (atomOwner ⟨12469,by decide⟩) 141 (⟨500622461,707788800,by decide,by decide⟩ : ℚ) (⟨148336667,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12469_0_0v (by simp) n12469_0_0t9
private theorem n12469_0_0j4 : SpanFeatureComponent (atomOwner ⟨12469,by decide⟩) 141 (⟨500622461,707788800,by decide,by decide⟩ : ℚ) (⟨148336667,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12469_valid endpointValue12470_valid endpointPass12469_4
private theorem n12469_0_0j10 : SpanFeatureComponent (atomOwner ⟨12469,by decide⟩) 141 (⟨500622461,707788800,by decide,by decide⟩ : ℚ) (⟨148336667,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12469_valid endpointValue12470_valid endpointPass12469_10
theorem atomReplay12469 : Numerics.SpanFeatureBounds (atomOwner ⟨12469,by decide⟩) (atomSpan ⟨12469,by decide⟩) (atomLeft ⟨12469,by decide⟩) (atomRight ⟨12469,by decide⟩) := by
  have hs : atomSpan ⟨12469,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12469,by decide⟩ = (⟨500622461,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12469,by decide⟩ = (⟨148336667,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12469_0_0j0
  · exact n12469_0_0j1
  · exact n12469_0_0j2
  · exact n12469_0_0j3
  · exact n12469_0_0j4
  · exact n12469_0_0j5
  · exact n12469_0_0j6
  · exact n12469_0_0j7
  · exact n12469_0_0j8
  · exact n12469_0_0j9
  · exact n12469_0_0j10
private theorem n12470_0_0j0 : SpanFeatureComponent (atomOwner ⟨12470,by decide⟩) 141 (⟨148336667,209715200,by decide,by decide⟩ : ℚ) (⟨7822657,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12470_0_0v (by simp) n12470_0_0t0
private theorem n12470_0_0j1 : SpanFeatureComponent (atomOwner ⟨12470,by decide⟩) 141 (⟨148336667,209715200,by decide,by decide⟩ : ℚ) (⟨7822657,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12470_0_0v (by simp) n12470_0_0t1
private theorem n12470_0_0j2 : SpanFeatureComponent (atomOwner ⟨12470,by decide⟩) 141 (⟨148336667,209715200,by decide,by decide⟩ : ℚ) (⟨7822657,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12470_0_0v (by simp) n12470_0_0t2
private theorem n12470_0_0j3 : SpanFeatureComponent (atomOwner ⟨12470,by decide⟩) 141 (⟨148336667,209715200,by decide,by decide⟩ : ℚ) (⟨7822657,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12470_0_0v (by simp) n12470_0_0t3
private theorem n12470_0_0j5 : SpanFeatureComponent (atomOwner ⟨12470,by decide⟩) 141 (⟨148336667,209715200,by decide,by decide⟩ : ℚ) (⟨7822657,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12470_0_0v (by simp) n12470_0_0t5
private theorem n12470_0_0j6 : SpanFeatureComponent (atomOwner ⟨12470,by decide⟩) 141 (⟨148336667,209715200,by decide,by decide⟩ : ℚ) (⟨7822657,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12470_0_0v (fun _ => activeSpan141) n12470_0_0t6
private theorem n12470_0_0j7 : SpanFeatureComponent (atomOwner ⟨12470,by decide⟩) 141 (⟨148336667,209715200,by decide,by decide⟩ : ℚ) (⟨7822657,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12470_0_0v (by simp) n12470_0_0t7
private theorem n12470_0_0j8 : SpanFeatureComponent (atomOwner ⟨12470,by decide⟩) 141 (⟨148336667,209715200,by decide,by decide⟩ : ℚ) (⟨7822657,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12470_0_0v (by simp) n12470_0_0t8
private theorem n12470_0_0j9 : SpanFeatureComponent (atomOwner ⟨12470,by decide⟩) 141 (⟨148336667,209715200,by decide,by decide⟩ : ℚ) (⟨7822657,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12470_0_0v (by simp) n12470_0_0t9
private theorem n12470_0_0j4 : SpanFeatureComponent (atomOwner ⟨12470,by decide⟩) 141 (⟨148336667,209715200,by decide,by decide⟩ : ℚ) (⟨7822657,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12470_valid endpointValue12471_valid endpointPass12470_4
private theorem n12470_0_0j10 : SpanFeatureComponent (atomOwner ⟨12470,by decide⟩) 141 (⟨148336667,209715200,by decide,by decide⟩ : ℚ) (⟨7822657,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12470_valid endpointValue12471_valid endpointPass12470_10
theorem atomReplay12470 : Numerics.SpanFeatureBounds (atomOwner ⟨12470,by decide⟩) (atomSpan ⟨12470,by decide⟩) (atomLeft ⟨12470,by decide⟩) (atomRight ⟨12470,by decide⟩) := by
  have hs : atomSpan ⟨12470,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12470,by decide⟩ = (⟨148336667,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12470,by decide⟩ = (⟨7822657,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12470_0_0j0
  · exact n12470_0_0j1
  · exact n12470_0_0j2
  · exact n12470_0_0j3
  · exact n12470_0_0j4
  · exact n12470_0_0j5
  · exact n12470_0_0j6
  · exact n12470_0_0j7
  · exact n12470_0_0j8
  · exact n12470_0_0j9
  · exact n12470_0_0j10
private theorem n12471_0_0j0 : SpanFeatureComponent (atomOwner ⟨12471,by decide⟩) 141 (⟨7822657,11059200,by decide,by decide⟩ : ℚ) (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12471_0_0v (by simp) n12471_0_0t0
private theorem n12471_0_0j1 : SpanFeatureComponent (atomOwner ⟨12471,by decide⟩) 141 (⟨7822657,11059200,by decide,by decide⟩ : ℚ) (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12471_0_0v (by simp) n12471_0_0t1
private theorem n12471_0_0j2 : SpanFeatureComponent (atomOwner ⟨12471,by decide⟩) 141 (⟨7822657,11059200,by decide,by decide⟩ : ℚ) (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12471_0_0v (by simp) n12471_0_0t2
private theorem n12471_0_0j3 : SpanFeatureComponent (atomOwner ⟨12471,by decide⟩) 141 (⟨7822657,11059200,by decide,by decide⟩ : ℚ) (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12471_0_0v (by simp) n12471_0_0t3
private theorem n12471_0_0j5 : SpanFeatureComponent (atomOwner ⟨12471,by decide⟩) 141 (⟨7822657,11059200,by decide,by decide⟩ : ℚ) (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12471_0_0v (by simp) n12471_0_0t5
private theorem n12471_0_0j6 : SpanFeatureComponent (atomOwner ⟨12471,by decide⟩) 141 (⟨7822657,11059200,by decide,by decide⟩ : ℚ) (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12471_0_0v (fun _ => activeSpan141) n12471_0_0t6
private theorem n12471_0_0j7 : SpanFeatureComponent (atomOwner ⟨12471,by decide⟩) 141 (⟨7822657,11059200,by decide,by decide⟩ : ℚ) (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12471_0_0v (by simp) n12471_0_0t7
private theorem n12471_0_0j8 : SpanFeatureComponent (atomOwner ⟨12471,by decide⟩) 141 (⟨7822657,11059200,by decide,by decide⟩ : ℚ) (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12471_0_0v (by simp) n12471_0_0t8
private theorem n12471_0_0j9 : SpanFeatureComponent (atomOwner ⟨12471,by decide⟩) 141 (⟨7822657,11059200,by decide,by decide⟩ : ℚ) (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12471_0_0v (by simp) n12471_0_0t9
private theorem n12471_0_0j4 : SpanFeatureComponent (atomOwner ⟨12471,by decide⟩) 141 (⟨7822657,11059200,by decide,by decide⟩ : ℚ) (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12471_valid endpointValue12472_valid endpointPass12471_4
private theorem n12471_0_0j10 : SpanFeatureComponent (atomOwner ⟨12471,by decide⟩) 141 (⟨7822657,11059200,by decide,by decide⟩ : ℚ) (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12471_valid endpointValue12472_valid endpointPass12471_10
theorem atomReplay12471 : Numerics.SpanFeatureBounds (atomOwner ⟨12471,by decide⟩) (atomSpan ⟨12471,by decide⟩) (atomLeft ⟨12471,by decide⟩) (atomRight ⟨12471,by decide⟩) := by
  have hs : atomSpan ⟨12471,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12471,by decide⟩ = (⟨7822657,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12471,by decide⟩ = (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12471_0_0j0
  · exact n12471_0_0j1
  · exact n12471_0_0j2
  · exact n12471_0_0j3
  · exact n12471_0_0j4
  · exact n12471_0_0j5
  · exact n12471_0_0j6
  · exact n12471_0_0j7
  · exact n12471_0_0j8
  · exact n12471_0_0j9
  · exact n12471_0_0j10
private theorem n12472_0_0j0 : SpanFeatureComponent (atomOwner ⟨12472,by decide⟩) 141 (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) (⟨18543617,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12472_0_0v (by simp) n12472_0_0t0
private theorem n12472_0_0j1 : SpanFeatureComponent (atomOwner ⟨12472,by decide⟩) 141 (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) (⟨18543617,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12472_0_0v (by simp) n12472_0_0t1
private theorem n12472_0_0j2 : SpanFeatureComponent (atomOwner ⟨12472,by decide⟩) 141 (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) (⟨18543617,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12472_0_0v (by simp) n12472_0_0t2
private theorem n12472_0_0j3 : SpanFeatureComponent (atomOwner ⟨12472,by decide⟩) 141 (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) (⟨18543617,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12472_0_0v (by simp) n12472_0_0t3
private theorem n12472_0_0j5 : SpanFeatureComponent (atomOwner ⟨12472,by decide⟩) 141 (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) (⟨18543617,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12472_0_0v (by simp) n12472_0_0t5
private theorem n12472_0_0j6 : SpanFeatureComponent (atomOwner ⟨12472,by decide⟩) 141 (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) (⟨18543617,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12472_0_0v (fun _ => activeSpan141) n12472_0_0t6
private theorem n12472_0_0j7 : SpanFeatureComponent (atomOwner ⟨12472,by decide⟩) 141 (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) (⟨18543617,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12472_0_0v (by simp) n12472_0_0t7
private theorem n12472_0_0j8 : SpanFeatureComponent (atomOwner ⟨12472,by decide⟩) 141 (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) (⟨18543617,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12472_0_0v (by simp) n12472_0_0t8
private theorem n12472_0_0j9 : SpanFeatureComponent (atomOwner ⟨12472,by decide⟩) 141 (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) (⟨18543617,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12472_0_0v (by simp) n12472_0_0t9
private theorem n12472_0_0j4 : SpanFeatureComponent (atomOwner ⟨12472,by decide⟩) 141 (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) (⟨18543617,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12472_valid endpointValue12473_valid endpointPass12472_4
private theorem n12472_0_0j10 : SpanFeatureComponent (atomOwner ⟨12472,by decide⟩) 141 (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) (⟨18543617,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12472_valid endpointValue12473_valid endpointPass12472_10
theorem atomReplay12472 : Numerics.SpanFeatureBounds (atomOwner ⟨12472,by decide⟩) (atomSpan ⟨12472,by decide⟩) (atomLeft ⟨12472,by decide⟩) (atomRight ⟨12472,by decide⟩) := by
  have hs : atomSpan ⟨12472,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12472,by decide⟩ = (⟨4005310807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12472,by decide⟩ = (⟨18543617,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12472_0_0j0
  · exact n12472_0_0j1
  · exact n12472_0_0j2
  · exact n12472_0_0j3
  · exact n12472_0_0j4
  · exact n12472_0_0j5
  · exact n12472_0_0j6
  · exact n12472_0_0j7
  · exact n12472_0_0j8
  · exact n12472_0_0j9
  · exact n12472_0_0j10
private theorem n12473_0_0j0 : SpanFeatureComponent (atomOwner ⟨12473,by decide⟩) 141 (⟨18543617,26214400,by decide,by decide⟩ : ℚ) (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12473_0_0v (by simp) n12473_0_0t0
private theorem n12473_0_0j1 : SpanFeatureComponent (atomOwner ⟨12473,by decide⟩) 141 (⟨18543617,26214400,by decide,by decide⟩ : ℚ) (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12473_0_0v (by simp) n12473_0_0t1
private theorem n12473_0_0j2 : SpanFeatureComponent (atomOwner ⟨12473,by decide⟩) 141 (⟨18543617,26214400,by decide,by decide⟩ : ℚ) (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12473_0_0v (by simp) n12473_0_0t2
private theorem n12473_0_0j3 : SpanFeatureComponent (atomOwner ⟨12473,by decide⟩) 141 (⟨18543617,26214400,by decide,by decide⟩ : ℚ) (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12473_0_0v (by simp) n12473_0_0t3
private theorem n12473_0_0j5 : SpanFeatureComponent (atomOwner ⟨12473,by decide⟩) 141 (⟨18543617,26214400,by decide,by decide⟩ : ℚ) (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12473_0_0v (by simp) n12473_0_0t5
private theorem n12473_0_0j6 : SpanFeatureComponent (atomOwner ⟨12473,by decide⟩) 141 (⟨18543617,26214400,by decide,by decide⟩ : ℚ) (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12473_0_0v (fun _ => activeSpan141) n12473_0_0t6
private theorem n12473_0_0j7 : SpanFeatureComponent (atomOwner ⟨12473,by decide⟩) 141 (⟨18543617,26214400,by decide,by decide⟩ : ℚ) (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12473_0_0v (by simp) n12473_0_0t7
private theorem n12473_0_0j8 : SpanFeatureComponent (atomOwner ⟨12473,by decide⟩) 141 (⟨18543617,26214400,by decide,by decide⟩ : ℚ) (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12473_0_0v (by simp) n12473_0_0t8
private theorem n12473_0_0j9 : SpanFeatureComponent (atomOwner ⟨12473,by decide⟩) 141 (⟨18543617,26214400,by decide,by decide⟩ : ℚ) (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12473_0_0v (by simp) n12473_0_0t9
private theorem n12473_0_0j4 : SpanFeatureComponent (atomOwner ⟨12473,by decide⟩) 141 (⟨18543617,26214400,by decide,by decide⟩ : ℚ) (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12473_valid endpointValue12474_valid endpointPass12473_4
private theorem n12473_0_0j10 : SpanFeatureComponent (atomOwner ⟨12473,by decide⟩) 141 (⟨18543617,26214400,by decide,by decide⟩ : ℚ) (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12473_valid endpointValue12474_valid endpointPass12473_10
theorem atomReplay12473 : Numerics.SpanFeatureBounds (atomOwner ⟨12473,by decide⟩) (atomSpan ⟨12473,by decide⟩) (atomLeft ⟨12473,by decide⟩) (atomRight ⟨12473,by decide⟩) := by
  have hs : atomSpan ⟨12473,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12473,by decide⟩ = (⟨18543617,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12473,by decide⟩ = (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12473_0_0j0
  · exact n12473_0_0j1
  · exact n12473_0_0j2
  · exact n12473_0_0j3
  · exact n12473_0_0j4
  · exact n12473_0_0j5
  · exact n12473_0_0j6
  · exact n12473_0_0j7
  · exact n12473_0_0j8
  · exact n12473_0_0j9
  · exact n12473_0_0j10
private theorem n12474_0_0j0 : SpanFeatureComponent (atomOwner ⟨12474,by decide⟩) 141 (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) (⟨62588161,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12474_0_0v (by simp) n12474_0_0t0
private theorem n12474_0_0j1 : SpanFeatureComponent (atomOwner ⟨12474,by decide⟩) 141 (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) (⟨62588161,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12474_0_0v (by simp) n12474_0_0t1
private theorem n12474_0_0j2 : SpanFeatureComponent (atomOwner ⟨12474,by decide⟩) 141 (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) (⟨62588161,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12474_0_0v (by simp) n12474_0_0t2
private theorem n12474_0_0j3 : SpanFeatureComponent (atomOwner ⟨12474,by decide⟩) 141 (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) (⟨62588161,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12474_0_0v (by simp) n12474_0_0t3
private theorem n12474_0_0j5 : SpanFeatureComponent (atomOwner ⟨12474,by decide⟩) 141 (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) (⟨62588161,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12474_0_0v (by simp) n12474_0_0t5
private theorem n12474_0_0j6 : SpanFeatureComponent (atomOwner ⟨12474,by decide⟩) 141 (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) (⟨62588161,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12474_0_0v (fun _ => activeSpan141) n12474_0_0t6
private theorem n12474_0_0j7 : SpanFeatureComponent (atomOwner ⟨12474,by decide⟩) 141 (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) (⟨62588161,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12474_0_0v (by simp) n12474_0_0t7
private theorem n12474_0_0j8 : SpanFeatureComponent (atomOwner ⟨12474,by decide⟩) 141 (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) (⟨62588161,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12474_0_0v (by simp) n12474_0_0t8
private theorem n12474_0_0j9 : SpanFeatureComponent (atomOwner ⟨12474,by decide⟩) 141 (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) (⟨62588161,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12474_0_0v (by simp) n12474_0_0t9
private theorem n12474_0_0j4 : SpanFeatureComponent (atomOwner ⟨12474,by decide⟩) 141 (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) (⟨62588161,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12474_valid endpointValue12475_valid endpointPass12474_4
private theorem n12474_0_0j10 : SpanFeatureComponent (atomOwner ⟨12474,by decide⟩) 141 (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) (⟨62588161,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12474_valid endpointValue12475_valid endpointPass12474_10
theorem atomReplay12474 : Numerics.SpanFeatureBounds (atomOwner ⟨12474,by decide⟩) (atomSpan ⟨12474,by decide⟩) (atomLeft ⟨12474,by decide⟩) (atomRight ⟨12474,by decide⟩) := by
  have hs : atomSpan ⟨12474,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12474,by decide⟩ = (⟨4005531773,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12474,by decide⟩ = (⟨62588161,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12474_0_0j0
  · exact n12474_0_0j1
  · exact n12474_0_0j2
  · exact n12474_0_0j3
  · exact n12474_0_0j4
  · exact n12474_0_0j5
  · exact n12474_0_0j6
  · exact n12474_0_0j7
  · exact n12474_0_0j8
  · exact n12474_0_0j9
  · exact n12474_0_0j10
private theorem n12475_0_0j0 : SpanFeatureComponent (atomOwner ⟨12475,by decide⟩) 141 (⟨62588161,88473600,by decide,by decide⟩ : ℚ) (⟨148361217,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12475_0_0v (by simp) n12475_0_0t0
private theorem n12475_0_0j1 : SpanFeatureComponent (atomOwner ⟨12475,by decide⟩) 141 (⟨62588161,88473600,by decide,by decide⟩ : ℚ) (⟨148361217,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12475_0_0v (by simp) n12475_0_0t1
private theorem n12475_0_0j2 : SpanFeatureComponent (atomOwner ⟨12475,by decide⟩) 141 (⟨62588161,88473600,by decide,by decide⟩ : ℚ) (⟨148361217,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12475_0_0v (by simp) n12475_0_0t2
private theorem n12475_0_0j3 : SpanFeatureComponent (atomOwner ⟨12475,by decide⟩) 141 (⟨62588161,88473600,by decide,by decide⟩ : ℚ) (⟨148361217,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12475_0_0v (by simp) n12475_0_0t3
private theorem n12475_0_0j5 : SpanFeatureComponent (atomOwner ⟨12475,by decide⟩) 141 (⟨62588161,88473600,by decide,by decide⟩ : ℚ) (⟨148361217,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12475_0_0v (by simp) n12475_0_0t5
private theorem n12475_0_0j6 : SpanFeatureComponent (atomOwner ⟨12475,by decide⟩) 141 (⟨62588161,88473600,by decide,by decide⟩ : ℚ) (⟨148361217,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12475_0_0v (fun _ => activeSpan141) n12475_0_0t6
private theorem n12475_0_0j7 : SpanFeatureComponent (atomOwner ⟨12475,by decide⟩) 141 (⟨62588161,88473600,by decide,by decide⟩ : ℚ) (⟨148361217,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12475_0_0v (by simp) n12475_0_0t7
private theorem n12475_0_0j8 : SpanFeatureComponent (atomOwner ⟨12475,by decide⟩) 141 (⟨62588161,88473600,by decide,by decide⟩ : ℚ) (⟨148361217,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12475_0_0v (by simp) n12475_0_0t8
private theorem n12475_0_0j9 : SpanFeatureComponent (atomOwner ⟨12475,by decide⟩) 141 (⟨62588161,88473600,by decide,by decide⟩ : ℚ) (⟨148361217,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12475_0_0v (by simp) n12475_0_0t9
private theorem n12475_0_0j4 : SpanFeatureComponent (atomOwner ⟨12475,by decide⟩) 141 (⟨62588161,88473600,by decide,by decide⟩ : ℚ) (⟨148361217,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12475_valid endpointValue12476_valid endpointPass12475_4
private theorem n12475_0_0j10 : SpanFeatureComponent (atomOwner ⟨12475,by decide⟩) 141 (⟨62588161,88473600,by decide,by decide⟩ : ℚ) (⟨148361217,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12475_valid endpointValue12476_valid endpointPass12475_10
theorem atomReplay12475 : Numerics.SpanFeatureBounds (atomOwner ⟨12475,by decide⟩) (atomSpan ⟨12475,by decide⟩) (atomLeft ⟨12475,by decide⟩) (atomRight ⟨12475,by decide⟩) := by
  have hs : atomSpan ⟨12475,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12475,by decide⟩ = (⟨62588161,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12475,by decide⟩ = (⟨148361217,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12475_0_0j0
  · exact n12475_0_0j1
  · exact n12475_0_0j2
  · exact n12475_0_0j3
  · exact n12475_0_0j4
  · exact n12475_0_0j5
  · exact n12475_0_0j6
  · exact n12475_0_0j7
  · exact n12475_0_0j8
  · exact n12475_0_0j9
  · exact n12475_0_0j10
private theorem n12476_0_0j0 : SpanFeatureComponent (atomOwner ⟨12476,by decide⟩) 141 (⟨148361217,209715200,by decide,by decide⟩ : ℚ) (⟨500732929,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12476_0_0v (by simp) n12476_0_0t0
private theorem n12476_0_0j1 : SpanFeatureComponent (atomOwner ⟨12476,by decide⟩) 141 (⟨148361217,209715200,by decide,by decide⟩ : ℚ) (⟨500732929,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12476_0_0v (by simp) n12476_0_0t1
private theorem n12476_0_0j2 : SpanFeatureComponent (atomOwner ⟨12476,by decide⟩) 141 (⟨148361217,209715200,by decide,by decide⟩ : ℚ) (⟨500732929,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12476_0_0v (by simp) n12476_0_0t2
private theorem n12476_0_0j3 : SpanFeatureComponent (atomOwner ⟨12476,by decide⟩) 141 (⟨148361217,209715200,by decide,by decide⟩ : ℚ) (⟨500732929,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12476_0_0v (by simp) n12476_0_0t3
private theorem n12476_0_0j5 : SpanFeatureComponent (atomOwner ⟨12476,by decide⟩) 141 (⟨148361217,209715200,by decide,by decide⟩ : ℚ) (⟨500732929,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12476_0_0v (by simp) n12476_0_0t5
private theorem n12476_0_0j6 : SpanFeatureComponent (atomOwner ⟨12476,by decide⟩) 141 (⟨148361217,209715200,by decide,by decide⟩ : ℚ) (⟨500732929,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12476_0_0v (fun _ => activeSpan141) n12476_0_0t6
private theorem n12476_0_0j7 : SpanFeatureComponent (atomOwner ⟨12476,by decide⟩) 141 (⟨148361217,209715200,by decide,by decide⟩ : ℚ) (⟨500732929,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12476_0_0v (by simp) n12476_0_0t7
private theorem n12476_0_0j8 : SpanFeatureComponent (atomOwner ⟨12476,by decide⟩) 141 (⟨148361217,209715200,by decide,by decide⟩ : ℚ) (⟨500732929,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12476_0_0v (by simp) n12476_0_0t8
private theorem n12476_0_0j9 : SpanFeatureComponent (atomOwner ⟨12476,by decide⟩) 141 (⟨148361217,209715200,by decide,by decide⟩ : ℚ) (⟨500732929,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12476_0_0v (by simp) n12476_0_0t9
private theorem n12476_0_0j4 : SpanFeatureComponent (atomOwner ⟨12476,by decide⟩) 141 (⟨148361217,209715200,by decide,by decide⟩ : ℚ) (⟨500732929,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12476_valid endpointValue12477_valid endpointPass12476_4
private theorem n12476_0_0j10 : SpanFeatureComponent (atomOwner ⟨12476,by decide⟩) 141 (⟨148361217,209715200,by decide,by decide⟩ : ℚ) (⟨500732929,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12476_valid endpointValue12477_valid endpointPass12476_10
theorem atomReplay12476 : Numerics.SpanFeatureBounds (atomOwner ⟨12476,by decide⟩) (atomSpan ⟨12476,by decide⟩) (atomLeft ⟨12476,by decide⟩) (atomRight ⟨12476,by decide⟩) := by
  have hs : atomSpan ⟨12476,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12476,by decide⟩ = (⟨148361217,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12476,by decide⟩ = (⟨500732929,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12476_0_0j0
  · exact n12476_0_0j1
  · exact n12476_0_0j2
  · exact n12476_0_0j3
  · exact n12476_0_0j4
  · exact n12476_0_0j5
  · exact n12476_0_0j6
  · exact n12476_0_0j7
  · exact n12476_0_0j8
  · exact n12476_0_0j9
  · exact n12476_0_0j10
private theorem n12477_0_0j0 : SpanFeatureComponent (atomOwner ⟨12477,by decide⟩) 141 (⟨500732929,707788800,by decide,by decide⟩ : ℚ) (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12477_0_0v (by simp) n12477_0_0t0
private theorem n12477_0_0j1 : SpanFeatureComponent (atomOwner ⟨12477,by decide⟩) 141 (⟨500732929,707788800,by decide,by decide⟩ : ℚ) (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12477_0_0v (by simp) n12477_0_0t1
private theorem n12477_0_0j2 : SpanFeatureComponent (atomOwner ⟨12477,by decide⟩) 141 (⟨500732929,707788800,by decide,by decide⟩ : ℚ) (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12477_0_0v (by simp) n12477_0_0t2
private theorem n12477_0_0j3 : SpanFeatureComponent (atomOwner ⟨12477,by decide⟩) 141 (⟨500732929,707788800,by decide,by decide⟩ : ℚ) (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12477_0_0v (by simp) n12477_0_0t3
private theorem n12477_0_0j5 : SpanFeatureComponent (atomOwner ⟨12477,by decide⟩) 141 (⟨500732929,707788800,by decide,by decide⟩ : ℚ) (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12477_0_0v (by simp) n12477_0_0t5
private theorem n12477_0_0j6 : SpanFeatureComponent (atomOwner ⟨12477,by decide⟩) 141 (⟨500732929,707788800,by decide,by decide⟩ : ℚ) (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12477_0_0v (fun _ => activeSpan141) n12477_0_0t6
private theorem n12477_0_0j7 : SpanFeatureComponent (atomOwner ⟨12477,by decide⟩) 141 (⟨500732929,707788800,by decide,by decide⟩ : ℚ) (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12477_0_0v (by simp) n12477_0_0t7
private theorem n12477_0_0j8 : SpanFeatureComponent (atomOwner ⟨12477,by decide⟩) 141 (⟨500732929,707788800,by decide,by decide⟩ : ℚ) (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12477_0_0v (by simp) n12477_0_0t8
private theorem n12477_0_0j9 : SpanFeatureComponent (atomOwner ⟨12477,by decide⟩) 141 (⟨500732929,707788800,by decide,by decide⟩ : ℚ) (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12477_0_0v (by simp) n12477_0_0t9
private theorem n12477_0_0j4 : SpanFeatureComponent (atomOwner ⟨12477,by decide⟩) 141 (⟨500732929,707788800,by decide,by decide⟩ : ℚ) (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12477_valid endpointValue12478_valid endpointPass12477_4
private theorem n12477_0_0j10 : SpanFeatureComponent (atomOwner ⟨12477,by decide⟩) 141 (⟨500732929,707788800,by decide,by decide⟩ : ℚ) (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12477_valid endpointValue12478_valid endpointPass12477_10
theorem atomReplay12477 : Numerics.SpanFeatureBounds (atomOwner ⟨12477,by decide⟩) (atomSpan ⟨12477,by decide⟩) (atomLeft ⟨12477,by decide⟩) (atomRight ⟨12477,by decide⟩) := by
  have hs : atomSpan ⟨12477,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12477,by decide⟩ = (⟨500732929,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12477,by decide⟩ = (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12477_0_0j0
  · exact n12477_0_0j1
  · exact n12477_0_0j2
  · exact n12477_0_0j3
  · exact n12477_0_0j4
  · exact n12477_0_0j5
  · exact n12477_0_0j6
  · exact n12477_0_0j7
  · exact n12477_0_0j8
  · exact n12477_0_0j9
  · exact n12477_0_0j10
private theorem n12478_0_0j0 : SpanFeatureComponent (atomOwner ⟨12478,by decide⟩) 141 (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) (⟨283,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12478_0_0v (by simp) n12478_0_0t0
private theorem n12478_0_0j1 : SpanFeatureComponent (atomOwner ⟨12478,by decide⟩) 141 (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) (⟨283,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12478_0_0v (by simp) n12478_0_0t1
private theorem n12478_0_0j2 : SpanFeatureComponent (atomOwner ⟨12478,by decide⟩) 141 (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) (⟨283,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12478_0_0v (by simp) n12478_0_0t2
private theorem n12478_0_0j3 : SpanFeatureComponent (atomOwner ⟨12478,by decide⟩) 141 (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) (⟨283,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12478_0_0v (by simp) n12478_0_0t3
private theorem n12478_0_0j5 : SpanFeatureComponent (atomOwner ⟨12478,by decide⟩) 141 (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) (⟨283,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12478_0_0v (by simp) n12478_0_0t5
private theorem n12478_0_0j6 : SpanFeatureComponent (atomOwner ⟨12478,by decide⟩) 141 (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) (⟨283,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12478_0_0v (fun _ => activeSpan141) n12478_0_0t6
private theorem n12478_0_0j7 : SpanFeatureComponent (atomOwner ⟨12478,by decide⟩) 141 (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) (⟨283,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12478_0_0v (by simp) n12478_0_0t7
private theorem n12478_0_0j8 : SpanFeatureComponent (atomOwner ⟨12478,by decide⟩) 141 (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) (⟨283,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12478_0_0v (by simp) n12478_0_0t8
private theorem n12478_0_0j9 : SpanFeatureComponent (atomOwner ⟨12478,by decide⟩) 141 (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) (⟨283,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12478_0_0v (by simp) n12478_0_0t9
private theorem n12478_0_0j4 : SpanFeatureComponent (atomOwner ⟨12478,by decide⟩) 141 (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) (⟨283,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12478_valid endpointValue12479_valid endpointPass12478_4
private theorem n12478_0_0j10 : SpanFeatureComponent (atomOwner ⟨12478,by decide⟩) 141 (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) (⟨283,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12478_valid endpointValue12479_valid endpointPass12478_10
theorem atomReplay12478 : Numerics.SpanFeatureBounds (atomOwner ⟨12478,by decide⟩) (atomSpan ⟨12478,by decide⟩) (atomLeft ⟨12478,by decide⟩) (atomRight ⟨12478,by decide⟩) := by
  have hs : atomSpan ⟨12478,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12478,by decide⟩ = (⟨4005974017,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12478,by decide⟩ = (⟨283,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12478_0_0j0
  · exact n12478_0_0j1
  · exact n12478_0_0j2
  · exact n12478_0_0j3
  · exact n12478_0_0j4
  · exact n12478_0_0j5
  · exact n12478_0_0j6
  · exact n12478_0_0j7
  · exact n12478_0_0j8
  · exact n12478_0_0j9
  · exact n12478_0_0j10
private theorem n12479_0_0j0 : SpanFeatureComponent (atomOwner ⟨12479,by decide⟩) 141 (⟨283,400,by decide,by decide⟩ : ℚ) (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12479_0_0v (by simp) n12479_0_0t0
private theorem n12479_0_0j1 : SpanFeatureComponent (atomOwner ⟨12479,by decide⟩) 141 (⟨283,400,by decide,by decide⟩ : ℚ) (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12479_0_0v (by simp) n12479_0_0t1
private theorem n12479_0_0j2 : SpanFeatureComponent (atomOwner ⟨12479,by decide⟩) 141 (⟨283,400,by decide,by decide⟩ : ℚ) (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12479_0_0v (by simp) n12479_0_0t2
private theorem n12479_0_0j3 : SpanFeatureComponent (atomOwner ⟨12479,by decide⟩) 141 (⟨283,400,by decide,by decide⟩ : ℚ) (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12479_0_0v (by simp) n12479_0_0t3
private theorem n12479_0_0j5 : SpanFeatureComponent (atomOwner ⟨12479,by decide⟩) 141 (⟨283,400,by decide,by decide⟩ : ℚ) (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12479_0_0v (by simp) n12479_0_0t5
private theorem n12479_0_0j6 : SpanFeatureComponent (atomOwner ⟨12479,by decide⟩) 141 (⟨283,400,by decide,by decide⟩ : ℚ) (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12479_0_0v (fun _ => activeSpan141) n12479_0_0t6
private theorem n12479_0_0j7 : SpanFeatureComponent (atomOwner ⟨12479,by decide⟩) 141 (⟨283,400,by decide,by decide⟩ : ℚ) (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12479_0_0v (by simp) n12479_0_0t7
private theorem n12479_0_0j8 : SpanFeatureComponent (atomOwner ⟨12479,by decide⟩) 141 (⟨283,400,by decide,by decide⟩ : ℚ) (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12479_0_0v (by simp) n12479_0_0t8
private theorem n12479_0_0j9 : SpanFeatureComponent (atomOwner ⟨12479,by decide⟩) 141 (⟨283,400,by decide,by decide⟩ : ℚ) (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12479_0_0v (by simp) n12479_0_0t9
private theorem n12479_0_0j4 : SpanFeatureComponent (atomOwner ⟨12479,by decide⟩) 141 (⟨283,400,by decide,by decide⟩ : ℚ) (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12479_valid endpointValue12480_valid endpointPass12479_4
private theorem n12479_0_0j10 : SpanFeatureComponent (atomOwner ⟨12479,by decide⟩) 141 (⟨283,400,by decide,by decide⟩ : ℚ) (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12479_valid endpointValue12480_valid endpointPass12479_10
theorem atomReplay12479 : Numerics.SpanFeatureBounds (atomOwner ⟨12479,by decide⟩) (atomSpan ⟨12479,by decide⟩) (atomLeft ⟨12479,by decide⟩) (atomRight ⟨12479,by decide⟩) := by
  have hs : atomSpan ⟨12479,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12479,by decide⟩ = (⟨283,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12479,by decide⟩ = (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12479_0_0j0
  · exact n12479_0_0j1
  · exact n12479_0_0j2
  · exact n12479_0_0j3
  · exact n12479_0_0j4
  · exact n12479_0_0j5
  · exact n12479_0_0j6
  · exact n12479_0_0j7
  · exact n12479_0_0j8
  · exact n12479_0_0j9
  · exact n12479_0_0j10

theorem replayPart389 : CoversIndices AtomReplayed 12448 12480 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12448 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12448
  · intro h
    exact atomReplay12449
  · intro h
    exact atomReplay12450
  · intro h
    exact atomReplay12451
  · intro h
    exact atomReplay12452
  · intro h
    exact atomReplay12453
  · intro h
    exact atomReplay12454
  · intro h
    exact atomReplay12455
  · intro h
    exact atomReplay12456
  · intro h
    exact atomReplay12457
  · intro h
    exact atomReplay12458
  · intro h
    exact atomReplay12459
  · intro h
    exact atomReplay12460
  · intro h
    exact atomReplay12461
  · intro h
    exact atomReplay12462
  · intro h
    exact atomReplay12463
  · intro h
    exact atomReplay12464
  · intro h
    exact atomReplay12465
  · intro h
    exact atomReplay12466
  · intro h
    exact atomReplay12467
  · intro h
    exact atomReplay12468
  · intro h
    exact atomReplay12469
  · intro h
    exact atomReplay12470
  · intro h
    exact atomReplay12471
  · intro h
    exact atomReplay12472
  · intro h
    exact atomReplay12473
  · intro h
    exact atomReplay12474
  · intro h
    exact atomReplay12475
  · intro h
    exact atomReplay12476
  · intro h
    exact atomReplay12477
  · intro h
    exact atomReplay12478
  · intro h
    exact atomReplay12479
end Frankl.CertificateFeature
