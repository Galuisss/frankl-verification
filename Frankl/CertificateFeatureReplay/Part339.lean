import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part339
import Frankl.CertificateFeatureReplay.Part337
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10848_0_0j0 : SpanFeatureComponent (atomOwner ⟨10848,by decide⟩) 138 (⟨18092297,26214400,by decide,by decide⟩ : ℚ) (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10848_0_0v (by simp) n10848_0_0t0
private theorem n10848_0_0j1 : SpanFeatureComponent (atomOwner ⟨10848,by decide⟩) 138 (⟨18092297,26214400,by decide,by decide⟩ : ℚ) (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10848_0_0v (by simp) n10848_0_0t1
private theorem n10848_0_0j2 : SpanFeatureComponent (atomOwner ⟨10848,by decide⟩) 138 (⟨18092297,26214400,by decide,by decide⟩ : ℚ) (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10848_0_0v (by simp) n10848_0_0t2
private theorem n10848_0_0j3 : SpanFeatureComponent (atomOwner ⟨10848,by decide⟩) 138 (⟨18092297,26214400,by decide,by decide⟩ : ℚ) (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10848_0_0v (by simp) n10848_0_0t3
private theorem n10848_0_0j5 : SpanFeatureComponent (atomOwner ⟨10848,by decide⟩) 138 (⟨18092297,26214400,by decide,by decide⟩ : ℚ) (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10848_0_0v (by simp) n10848_0_0t5
private theorem n10848_0_0j6 : SpanFeatureComponent (atomOwner ⟨10848,by decide⟩) 138 (⟨18092297,26214400,by decide,by decide⟩ : ℚ) (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10848_0_0v (fun _ => activeSpan138) n10848_0_0t6
private theorem n10848_0_0j7 : SpanFeatureComponent (atomOwner ⟨10848,by decide⟩) 138 (⟨18092297,26214400,by decide,by decide⟩ : ℚ) (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10848_0_0v (by simp) n10848_0_0t7
private theorem n10848_0_0j8 : SpanFeatureComponent (atomOwner ⟨10848,by decide⟩) 138 (⟨18092297,26214400,by decide,by decide⟩ : ℚ) (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10848_0_0v (by simp) n10848_0_0t8
private theorem n10848_0_0j9 : SpanFeatureComponent (atomOwner ⟨10848,by decide⟩) 138 (⟨18092297,26214400,by decide,by decide⟩ : ℚ) (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10848_0_0v (by simp) n10848_0_0t9
private theorem n10848_0_0j4 : SpanFeatureComponent (atomOwner ⟨10848,by decide⟩) 138 (⟨18092297,26214400,by decide,by decide⟩ : ℚ) (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10848_valid endpointValue10849_valid endpointPass10848_4
private theorem n10848_0_0j10 : SpanFeatureComponent (atomOwner ⟨10848,by decide⟩) 138 (⟨18092297,26214400,by decide,by decide⟩ : ℚ) (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10848_valid endpointValue10849_valid endpointPass10848_10
theorem atomReplay10848 : Numerics.SpanFeatureBounds (atomOwner ⟨10848,by decide⟩) (atomSpan ⟨10848,by decide⟩) (atomLeft ⟨10848,by decide⟩) (atomRight ⟨10848,by decide⟩) := by
  have hs : atomSpan ⟨10848,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10848,by decide⟩ = (⟨18092297,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10848,by decide⟩ = (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10848_0_0j0
  · exact n10848_0_0j1
  · exact n10848_0_0j2
  · exact n10848_0_0j3
  · exact n10848_0_0j4
  · exact n10848_0_0j5
  · exact n10848_0_0j6
  · exact n10848_0_0j7
  · exact n10848_0_0j8
  · exact n10848_0_0j9
  · exact n10848_0_0j10
private theorem n10849_0_0j0 : SpanFeatureComponent (atomOwner ⟨10849,by decide⟩) 138 (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) (⟨61062877,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10849_0_0v (by simp) n10849_0_0t0
private theorem n10849_0_0j1 : SpanFeatureComponent (atomOwner ⟨10849,by decide⟩) 138 (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) (⟨61062877,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10849_0_0v (by simp) n10849_0_0t1
private theorem n10849_0_0j2 : SpanFeatureComponent (atomOwner ⟨10849,by decide⟩) 138 (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) (⟨61062877,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10849_0_0v (by simp) n10849_0_0t2
private theorem n10849_0_0j3 : SpanFeatureComponent (atomOwner ⟨10849,by decide⟩) 138 (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) (⟨61062877,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10849_0_0v (by simp) n10849_0_0t3
private theorem n10849_0_0j5 : SpanFeatureComponent (atomOwner ⟨10849,by decide⟩) 138 (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) (⟨61062877,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10849_0_0v (by simp) n10849_0_0t5
private theorem n10849_0_0j6 : SpanFeatureComponent (atomOwner ⟨10849,by decide⟩) 138 (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) (⟨61062877,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10849_0_0v (fun _ => activeSpan138) n10849_0_0t6
private theorem n10849_0_0j7 : SpanFeatureComponent (atomOwner ⟨10849,by decide⟩) 138 (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) (⟨61062877,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10849_0_0v (by simp) n10849_0_0t7
private theorem n10849_0_0j8 : SpanFeatureComponent (atomOwner ⟨10849,by decide⟩) 138 (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) (⟨61062877,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10849_0_0v (by simp) n10849_0_0t8
private theorem n10849_0_0j9 : SpanFeatureComponent (atomOwner ⟨10849,by decide⟩) 138 (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) (⟨61062877,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10849_0_0v (by simp) n10849_0_0t9
private theorem n10849_0_0j4 : SpanFeatureComponent (atomOwner ⟨10849,by decide⟩) 138 (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) (⟨61062877,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10849_valid endpointValue10850_valid endpointPass10849_4
private theorem n10849_0_0j10 : SpanFeatureComponent (atomOwner ⟨10849,by decide⟩) 138 (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) (⟨61062877,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10849_valid endpointValue10850_valid endpointPass10849_10
theorem atomReplay10849 : Numerics.SpanFeatureBounds (atomOwner ⟨10849,by decide⟩) (atomSpan ⟨10849,by decide⟩) (atomLeft ⟨10849,by decide⟩) (atomRight ⟨10849,by decide⟩) := by
  have hs : atomSpan ⟨10849,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10849,by decide⟩ = (⟨3907979693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10849,by decide⟩ = (⟨61062877,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10849_0_0j0
  · exact n10849_0_0j1
  · exact n10849_0_0j2
  · exact n10849_0_0j3
  · exact n10849_0_0j4
  · exact n10849_0_0j5
  · exact n10849_0_0j6
  · exact n10849_0_0j7
  · exact n10849_0_0j8
  · exact n10849_0_0j9
  · exact n10849_0_0j10
private theorem n10850_0_0j0 : SpanFeatureComponent (atomOwner ⟨10850,by decide⟩) 138 (⟨61062877,88473600,by decide,by decide⟩ : ℚ) (⟨144743313,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10850_0_0v (by simp) n10850_0_0t0
private theorem n10850_0_0j1 : SpanFeatureComponent (atomOwner ⟨10850,by decide⟩) 138 (⟨61062877,88473600,by decide,by decide⟩ : ℚ) (⟨144743313,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10850_0_0v (by simp) n10850_0_0t1
private theorem n10850_0_0j2 : SpanFeatureComponent (atomOwner ⟨10850,by decide⟩) 138 (⟨61062877,88473600,by decide,by decide⟩ : ℚ) (⟨144743313,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10850_0_0v (by simp) n10850_0_0t2
private theorem n10850_0_0j3 : SpanFeatureComponent (atomOwner ⟨10850,by decide⟩) 138 (⟨61062877,88473600,by decide,by decide⟩ : ℚ) (⟨144743313,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10850_0_0v (by simp) n10850_0_0t3
private theorem n10850_0_0j5 : SpanFeatureComponent (atomOwner ⟨10850,by decide⟩) 138 (⟨61062877,88473600,by decide,by decide⟩ : ℚ) (⟨144743313,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10850_0_0v (by simp) n10850_0_0t5
private theorem n10850_0_0j6 : SpanFeatureComponent (atomOwner ⟨10850,by decide⟩) 138 (⟨61062877,88473600,by decide,by decide⟩ : ℚ) (⟨144743313,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10850_0_0v (fun _ => activeSpan138) n10850_0_0t6
private theorem n10850_0_0j7 : SpanFeatureComponent (atomOwner ⟨10850,by decide⟩) 138 (⟨61062877,88473600,by decide,by decide⟩ : ℚ) (⟨144743313,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10850_0_0v (by simp) n10850_0_0t7
private theorem n10850_0_0j8 : SpanFeatureComponent (atomOwner ⟨10850,by decide⟩) 138 (⟨61062877,88473600,by decide,by decide⟩ : ℚ) (⟨144743313,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10850_0_0v (by simp) n10850_0_0t8
private theorem n10850_0_0j9 : SpanFeatureComponent (atomOwner ⟨10850,by decide⟩) 138 (⟨61062877,88473600,by decide,by decide⟩ : ℚ) (⟨144743313,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10850_0_0v (by simp) n10850_0_0t9
private theorem n10850_0_0j4 : SpanFeatureComponent (atomOwner ⟨10850,by decide⟩) 138 (⟨61062877,88473600,by decide,by decide⟩ : ℚ) (⟨144743313,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10850_valid endpointValue10851_valid endpointPass10850_4
private theorem n10850_0_0j10 : SpanFeatureComponent (atomOwner ⟨10850,by decide⟩) 138 (⟨61062877,88473600,by decide,by decide⟩ : ℚ) (⟨144743313,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10850_valid endpointValue10851_valid endpointPass10850_10
theorem atomReplay10850 : Numerics.SpanFeatureBounds (atomOwner ⟨10850,by decide⟩) (atomSpan ⟨10850,by decide⟩) (atomLeft ⟨10850,by decide⟩) (atomRight ⟨10850,by decide⟩) := by
  have hs : atomSpan ⟨10850,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10850,by decide⟩ = (⟨61062877,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10850,by decide⟩ = (⟨144743313,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10850_0_0j0
  · exact n10850_0_0j1
  · exact n10850_0_0j2
  · exact n10850_0_0j3
  · exact n10850_0_0j4
  · exact n10850_0_0j5
  · exact n10850_0_0j6
  · exact n10850_0_0j7
  · exact n10850_0_0j8
  · exact n10850_0_0j9
  · exact n10850_0_0j10
private theorem n10851_0_0j0 : SpanFeatureComponent (atomOwner ⟨10851,by decide⟩) 138 (⟨144743313,209715200,by decide,by decide⟩ : ℚ) (⟨488514457,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10851_0_0v (by simp) n10851_0_0t0
private theorem n10851_0_0j1 : SpanFeatureComponent (atomOwner ⟨10851,by decide⟩) 138 (⟨144743313,209715200,by decide,by decide⟩ : ℚ) (⟨488514457,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10851_0_0v (by simp) n10851_0_0t1
private theorem n10851_0_0j2 : SpanFeatureComponent (atomOwner ⟨10851,by decide⟩) 138 (⟨144743313,209715200,by decide,by decide⟩ : ℚ) (⟨488514457,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10851_0_0v (by simp) n10851_0_0t2
private theorem n10851_0_0j3 : SpanFeatureComponent (atomOwner ⟨10851,by decide⟩) 138 (⟨144743313,209715200,by decide,by decide⟩ : ℚ) (⟨488514457,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10851_0_0v (by simp) n10851_0_0t3
private theorem n10851_0_0j5 : SpanFeatureComponent (atomOwner ⟨10851,by decide⟩) 138 (⟨144743313,209715200,by decide,by decide⟩ : ℚ) (⟨488514457,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10851_0_0v (by simp) n10851_0_0t5
private theorem n10851_0_0j6 : SpanFeatureComponent (atomOwner ⟨10851,by decide⟩) 138 (⟨144743313,209715200,by decide,by decide⟩ : ℚ) (⟨488514457,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10851_0_0v (fun _ => activeSpan138) n10851_0_0t6
private theorem n10851_0_0j7 : SpanFeatureComponent (atomOwner ⟨10851,by decide⟩) 138 (⟨144743313,209715200,by decide,by decide⟩ : ℚ) (⟨488514457,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10851_0_0v (by simp) n10851_0_0t7
private theorem n10851_0_0j8 : SpanFeatureComponent (atomOwner ⟨10851,by decide⟩) 138 (⟨144743313,209715200,by decide,by decide⟩ : ℚ) (⟨488514457,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10851_0_0v (by simp) n10851_0_0t8
private theorem n10851_0_0j9 : SpanFeatureComponent (atomOwner ⟨10851,by decide⟩) 138 (⟨144743313,209715200,by decide,by decide⟩ : ℚ) (⟨488514457,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10851_0_0v (by simp) n10851_0_0t9
private theorem n10851_0_0j4 : SpanFeatureComponent (atomOwner ⟨10851,by decide⟩) 138 (⟨144743313,209715200,by decide,by decide⟩ : ℚ) (⟨488514457,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10851_valid endpointValue10852_valid endpointPass10851_4
private theorem n10851_0_0j10 : SpanFeatureComponent (atomOwner ⟨10851,by decide⟩) 138 (⟨144743313,209715200,by decide,by decide⟩ : ℚ) (⟨488514457,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10851_valid endpointValue10852_valid endpointPass10851_10
theorem atomReplay10851 : Numerics.SpanFeatureBounds (atomOwner ⟨10851,by decide⟩) (atomSpan ⟨10851,by decide⟩) (atomLeft ⟨10851,by decide⟩) (atomRight ⟨10851,by decide⟩) := by
  have hs : atomSpan ⟨10851,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10851,by decide⟩ = (⟨144743313,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10851,by decide⟩ = (⟨488514457,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10851_0_0j0
  · exact n10851_0_0j1
  · exact n10851_0_0j2
  · exact n10851_0_0j3
  · exact n10851_0_0j4
  · exact n10851_0_0j5
  · exact n10851_0_0j6
  · exact n10851_0_0j7
  · exact n10851_0_0j8
  · exact n10851_0_0j9
  · exact n10851_0_0j10
private theorem n10852_0_0j0 : SpanFeatureComponent (atomOwner ⟨10852,by decide⟩) 138 (⟨488514457,707788800,by decide,by decide⟩ : ℚ) (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10852_0_0v (by simp) n10852_0_0t0
private theorem n10852_0_0j1 : SpanFeatureComponent (atomOwner ⟨10852,by decide⟩) 138 (⟨488514457,707788800,by decide,by decide⟩ : ℚ) (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10852_0_0v (by simp) n10852_0_0t1
private theorem n10852_0_0j2 : SpanFeatureComponent (atomOwner ⟨10852,by decide⟩) 138 (⟨488514457,707788800,by decide,by decide⟩ : ℚ) (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10852_0_0v (by simp) n10852_0_0t2
private theorem n10852_0_0j3 : SpanFeatureComponent (atomOwner ⟨10852,by decide⟩) 138 (⟨488514457,707788800,by decide,by decide⟩ : ℚ) (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10852_0_0v (by simp) n10852_0_0t3
private theorem n10852_0_0j5 : SpanFeatureComponent (atomOwner ⟨10852,by decide⟩) 138 (⟨488514457,707788800,by decide,by decide⟩ : ℚ) (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10852_0_0v (by simp) n10852_0_0t5
private theorem n10852_0_0j6 : SpanFeatureComponent (atomOwner ⟨10852,by decide⟩) 138 (⟨488514457,707788800,by decide,by decide⟩ : ℚ) (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10852_0_0v (fun _ => activeSpan138) n10852_0_0t6
private theorem n10852_0_0j7 : SpanFeatureComponent (atomOwner ⟨10852,by decide⟩) 138 (⟨488514457,707788800,by decide,by decide⟩ : ℚ) (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10852_0_0v (by simp) n10852_0_0t7
private theorem n10852_0_0j8 : SpanFeatureComponent (atomOwner ⟨10852,by decide⟩) 138 (⟨488514457,707788800,by decide,by decide⟩ : ℚ) (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10852_0_0v (by simp) n10852_0_0t8
private theorem n10852_0_0j9 : SpanFeatureComponent (atomOwner ⟨10852,by decide⟩) 138 (⟨488514457,707788800,by decide,by decide⟩ : ℚ) (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10852_0_0v (by simp) n10852_0_0t9
private theorem n10852_0_0j4 : SpanFeatureComponent (atomOwner ⟨10852,by decide⟩) 138 (⟨488514457,707788800,by decide,by decide⟩ : ℚ) (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10852_valid endpointValue10853_valid endpointPass10852_4
private theorem n10852_0_0j10 : SpanFeatureComponent (atomOwner ⟨10852,by decide⟩) 138 (⟨488514457,707788800,by decide,by decide⟩ : ℚ) (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10852_valid endpointValue10853_valid endpointPass10852_10
theorem atomReplay10852 : Numerics.SpanFeatureBounds (atomOwner ⟨10852,by decide⟩) (atomSpan ⟨10852,by decide⟩) (atomLeft ⟨10852,by decide⟩) (atomRight ⟨10852,by decide⟩) := by
  have hs : atomSpan ⟨10852,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10852,by decide⟩ = (⟨488514457,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10852,by decide⟩ = (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10852_0_0j0
  · exact n10852_0_0j1
  · exact n10852_0_0j2
  · exact n10852_0_0j3
  · exact n10852_0_0j4
  · exact n10852_0_0j5
  · exact n10852_0_0j6
  · exact n10852_0_0j7
  · exact n10852_0_0j8
  · exact n10852_0_0j9
  · exact n10852_0_0j10
private theorem n10853_0_0j0 : SpanFeatureComponent (atomOwner ⟨10853,by decide⟩) 138 (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) (⟨35339,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10853_0_0v (by simp) n10853_0_0t0
private theorem n10853_0_0j1 : SpanFeatureComponent (atomOwner ⟨10853,by decide⟩) 138 (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) (⟨35339,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10853_0_0v (by simp) n10853_0_0t1
private theorem n10853_0_0j2 : SpanFeatureComponent (atomOwner ⟨10853,by decide⟩) 138 (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) (⟨35339,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10853_0_0v (by simp) n10853_0_0t2
private theorem n10853_0_0j3 : SpanFeatureComponent (atomOwner ⟨10853,by decide⟩) 138 (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) (⟨35339,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10853_0_0v (by simp) n10853_0_0t3
private theorem n10853_0_0j5 : SpanFeatureComponent (atomOwner ⟨10853,by decide⟩) 138 (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) (⟨35339,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10853_0_0v (by simp) n10853_0_0t5
private theorem n10853_0_0j6 : SpanFeatureComponent (atomOwner ⟨10853,by decide⟩) 138 (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) (⟨35339,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10853_0_0v (fun _ => activeSpan138) n10853_0_0t6
private theorem n10853_0_0j7 : SpanFeatureComponent (atomOwner ⟨10853,by decide⟩) 138 (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) (⟨35339,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10853_0_0v (by simp) n10853_0_0t7
private theorem n10853_0_0j8 : SpanFeatureComponent (atomOwner ⟨10853,by decide⟩) 138 (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) (⟨35339,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10853_0_0v (by simp) n10853_0_0t8
private theorem n10853_0_0j9 : SpanFeatureComponent (atomOwner ⟨10853,by decide⟩) 138 (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) (⟨35339,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10853_0_0v (by simp) n10853_0_0t9
private theorem n10853_0_0j4 : SpanFeatureComponent (atomOwner ⟨10853,by decide⟩) 138 (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) (⟨35339,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10853_valid endpointValue10854_valid endpointPass10853_4
private theorem n10853_0_0j10 : SpanFeatureComponent (atomOwner ⟨10853,by decide⟩) 138 (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) (⟨35339,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10853_valid endpointValue10854_valid endpointPass10853_10
theorem atomReplay10853 : Numerics.SpanFeatureBounds (atomOwner ⟨10853,by decide⟩) (atomSpan ⟨10853,by decide⟩) (atomLeft ⟨10853,by decide⟩) (atomRight ⟨10853,by decide⟩) := by
  have hs : atomSpan ⟨10853,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10853,by decide⟩ = (⟨3908162737,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10853,by decide⟩ = (⟨35339,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10853_0_0j0
  · exact n10853_0_0j1
  · exact n10853_0_0j2
  · exact n10853_0_0j3
  · exact n10853_0_0j4
  · exact n10853_0_0j5
  · exact n10853_0_0j6
  · exact n10853_0_0j7
  · exact n10853_0_0j8
  · exact n10853_0_0j9
  · exact n10853_0_0j10
private theorem n10854_0_0j0 : SpanFeatureComponent (atomOwner ⟨10854,by decide⟩) 138 (⟨35339,51200,by decide,by decide⟩ : ℚ) (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10854_0_0v (by simp) n10854_0_0t0
private theorem n10854_0_0j1 : SpanFeatureComponent (atomOwner ⟨10854,by decide⟩) 138 (⟨35339,51200,by decide,by decide⟩ : ℚ) (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10854_0_0v (by simp) n10854_0_0t1
private theorem n10854_0_0j2 : SpanFeatureComponent (atomOwner ⟨10854,by decide⟩) 138 (⟨35339,51200,by decide,by decide⟩ : ℚ) (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10854_0_0v (by simp) n10854_0_0t2
private theorem n10854_0_0j3 : SpanFeatureComponent (atomOwner ⟨10854,by decide⟩) 138 (⟨35339,51200,by decide,by decide⟩ : ℚ) (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10854_0_0v (by simp) n10854_0_0t3
private theorem n10854_0_0j5 : SpanFeatureComponent (atomOwner ⟨10854,by decide⟩) 138 (⟨35339,51200,by decide,by decide⟩ : ℚ) (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10854_0_0v (by simp) n10854_0_0t5
private theorem n10854_0_0j6 : SpanFeatureComponent (atomOwner ⟨10854,by decide⟩) 138 (⟨35339,51200,by decide,by decide⟩ : ℚ) (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10854_0_0v (fun _ => activeSpan138) n10854_0_0t6
private theorem n10854_0_0j7 : SpanFeatureComponent (atomOwner ⟨10854,by decide⟩) 138 (⟨35339,51200,by decide,by decide⟩ : ℚ) (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10854_0_0v (by simp) n10854_0_0t7
private theorem n10854_0_0j8 : SpanFeatureComponent (atomOwner ⟨10854,by decide⟩) 138 (⟨35339,51200,by decide,by decide⟩ : ℚ) (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10854_0_0v (by simp) n10854_0_0t8
private theorem n10854_0_0j9 : SpanFeatureComponent (atomOwner ⟨10854,by decide⟩) 138 (⟨35339,51200,by decide,by decide⟩ : ℚ) (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10854_0_0v (by simp) n10854_0_0t9
private theorem n10854_0_0j4 : SpanFeatureComponent (atomOwner ⟨10854,by decide⟩) 138 (⟨35339,51200,by decide,by decide⟩ : ℚ) (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10854_valid endpointValue10855_valid endpointPass10854_4
private theorem n10854_0_0j10 : SpanFeatureComponent (atomOwner ⟨10854,by decide⟩) 138 (⟨35339,51200,by decide,by decide⟩ : ℚ) (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10854_valid endpointValue10855_valid endpointPass10854_10
theorem atomReplay10854 : Numerics.SpanFeatureBounds (atomOwner ⟨10854,by decide⟩) (atomSpan ⟨10854,by decide⟩) (atomLeft ⟨10854,by decide⟩) (atomRight ⟨10854,by decide⟩) := by
  have hs : atomSpan ⟨10854,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10854,by decide⟩ = (⟨35339,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10854,by decide⟩ = (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10854_0_0j0
  · exact n10854_0_0j1
  · exact n10854_0_0j2
  · exact n10854_0_0j3
  · exact n10854_0_0j4
  · exact n10854_0_0j5
  · exact n10854_0_0j6
  · exact n10854_0_0j7
  · exact n10854_0_0j8
  · exact n10854_0_0j9
  · exact n10854_0_0j10
private theorem n10855_0_0j0 : SpanFeatureComponent (atomOwner ⟨10855,by decide⟩) 138 (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) (⟨488538647,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10855_0_0v (by simp) n10855_0_0t0
private theorem n10855_0_0j1 : SpanFeatureComponent (atomOwner ⟨10855,by decide⟩) 138 (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) (⟨488538647,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10855_0_0v (by simp) n10855_0_0t1
private theorem n10855_0_0j2 : SpanFeatureComponent (atomOwner ⟨10855,by decide⟩) 138 (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) (⟨488538647,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10855_0_0v (by simp) n10855_0_0t2
private theorem n10855_0_0j3 : SpanFeatureComponent (atomOwner ⟨10855,by decide⟩) 138 (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) (⟨488538647,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10855_0_0v (by simp) n10855_0_0t3
private theorem n10855_0_0j5 : SpanFeatureComponent (atomOwner ⟨10855,by decide⟩) 138 (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) (⟨488538647,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10855_0_0v (by simp) n10855_0_0t5
private theorem n10855_0_0j6 : SpanFeatureComponent (atomOwner ⟨10855,by decide⟩) 138 (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) (⟨488538647,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10855_0_0v (fun _ => activeSpan138) n10855_0_0t6
private theorem n10855_0_0j7 : SpanFeatureComponent (atomOwner ⟨10855,by decide⟩) 138 (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) (⟨488538647,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10855_0_0v (by simp) n10855_0_0t7
private theorem n10855_0_0j8 : SpanFeatureComponent (atomOwner ⟨10855,by decide⟩) 138 (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) (⟨488538647,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10855_0_0v (by simp) n10855_0_0t8
private theorem n10855_0_0j9 : SpanFeatureComponent (atomOwner ⟨10855,by decide⟩) 138 (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) (⟨488538647,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10855_0_0v (by simp) n10855_0_0t9
private theorem n10855_0_0j4 : SpanFeatureComponent (atomOwner ⟨10855,by decide⟩) 138 (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) (⟨488538647,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10855_valid endpointValue10856_valid endpointPass10855_4
private theorem n10855_0_0j10 : SpanFeatureComponent (atomOwner ⟨10855,by decide⟩) 138 (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) (⟨488538647,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10855_valid endpointValue10856_valid endpointPass10855_10
theorem atomReplay10855 : Numerics.SpanFeatureBounds (atomOwner ⟨10855,by decide⟩) (atomSpan ⟨10855,by decide⟩) (atomLeft ⟨10855,by decide⟩) (atomRight ⟨10855,by decide⟩) := by
  have hs : atomSpan ⟨10855,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10855,by decide⟩ = (⟨3908259503,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10855,by decide⟩ = (⟨488538647,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10855_0_0j0
  · exact n10855_0_0j1
  · exact n10855_0_0j2
  · exact n10855_0_0j3
  · exact n10855_0_0j4
  · exact n10855_0_0j5
  · exact n10855_0_0j6
  · exact n10855_0_0j7
  · exact n10855_0_0j8
  · exact n10855_0_0j9
  · exact n10855_0_0j10
private theorem n10856_0_0j0 : SpanFeatureComponent (atomOwner ⟨10856,by decide⟩) 138 (⟨488538647,707788800,by decide,by decide⟩ : ℚ) (⟨144754063,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10856_0_0v (by simp) n10856_0_0t0
private theorem n10856_0_0j1 : SpanFeatureComponent (atomOwner ⟨10856,by decide⟩) 138 (⟨488538647,707788800,by decide,by decide⟩ : ℚ) (⟨144754063,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10856_0_0v (by simp) n10856_0_0t1
private theorem n10856_0_0j2 : SpanFeatureComponent (atomOwner ⟨10856,by decide⟩) 138 (⟨488538647,707788800,by decide,by decide⟩ : ℚ) (⟨144754063,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10856_0_0v (by simp) n10856_0_0t2
private theorem n10856_0_0j3 : SpanFeatureComponent (atomOwner ⟨10856,by decide⟩) 138 (⟨488538647,707788800,by decide,by decide⟩ : ℚ) (⟨144754063,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10856_0_0v (by simp) n10856_0_0t3
private theorem n10856_0_0j5 : SpanFeatureComponent (atomOwner ⟨10856,by decide⟩) 138 (⟨488538647,707788800,by decide,by decide⟩ : ℚ) (⟨144754063,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10856_0_0v (by simp) n10856_0_0t5
private theorem n10856_0_0j6 : SpanFeatureComponent (atomOwner ⟨10856,by decide⟩) 138 (⟨488538647,707788800,by decide,by decide⟩ : ℚ) (⟨144754063,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10856_0_0v (fun _ => activeSpan138) n10856_0_0t6
private theorem n10856_0_0j7 : SpanFeatureComponent (atomOwner ⟨10856,by decide⟩) 138 (⟨488538647,707788800,by decide,by decide⟩ : ℚ) (⟨144754063,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10856_0_0v (by simp) n10856_0_0t7
private theorem n10856_0_0j8 : SpanFeatureComponent (atomOwner ⟨10856,by decide⟩) 138 (⟨488538647,707788800,by decide,by decide⟩ : ℚ) (⟨144754063,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10856_0_0v (by simp) n10856_0_0t8
private theorem n10856_0_0j9 : SpanFeatureComponent (atomOwner ⟨10856,by decide⟩) 138 (⟨488538647,707788800,by decide,by decide⟩ : ℚ) (⟨144754063,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10856_0_0v (by simp) n10856_0_0t9
private theorem n10856_0_0j4 : SpanFeatureComponent (atomOwner ⟨10856,by decide⟩) 138 (⟨488538647,707788800,by decide,by decide⟩ : ℚ) (⟨144754063,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10856_valid endpointValue10857_valid endpointPass10856_4
private theorem n10856_0_0j10 : SpanFeatureComponent (atomOwner ⟨10856,by decide⟩) 138 (⟨488538647,707788800,by decide,by decide⟩ : ℚ) (⟨144754063,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10856_valid endpointValue10857_valid endpointPass10856_10
theorem atomReplay10856 : Numerics.SpanFeatureBounds (atomOwner ⟨10856,by decide⟩) (atomSpan ⟨10856,by decide⟩) (atomLeft ⟨10856,by decide⟩) (atomRight ⟨10856,by decide⟩) := by
  have hs : atomSpan ⟨10856,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10856,by decide⟩ = (⟨488538647,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10856,by decide⟩ = (⟨144754063,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10856_0_0j0
  · exact n10856_0_0j1
  · exact n10856_0_0j2
  · exact n10856_0_0j3
  · exact n10856_0_0j4
  · exact n10856_0_0j5
  · exact n10856_0_0j6
  · exact n10856_0_0j7
  · exact n10856_0_0j8
  · exact n10856_0_0j9
  · exact n10856_0_0j10
private theorem n10857_0_0j0 : SpanFeatureComponent (atomOwner ⟨10857,by decide⟩) 138 (⟨144754063,209715200,by decide,by decide⟩ : ℚ) (⟨61068923,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10857_0_0v (by simp) n10857_0_0t0
private theorem n10857_0_0j1 : SpanFeatureComponent (atomOwner ⟨10857,by decide⟩) 138 (⟨144754063,209715200,by decide,by decide⟩ : ℚ) (⟨61068923,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10857_0_0v (by simp) n10857_0_0t1
private theorem n10857_0_0j2 : SpanFeatureComponent (atomOwner ⟨10857,by decide⟩) 138 (⟨144754063,209715200,by decide,by decide⟩ : ℚ) (⟨61068923,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10857_0_0v (by simp) n10857_0_0t2
private theorem n10857_0_0j3 : SpanFeatureComponent (atomOwner ⟨10857,by decide⟩) 138 (⟨144754063,209715200,by decide,by decide⟩ : ℚ) (⟨61068923,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10857_0_0v (by simp) n10857_0_0t3
private theorem n10857_0_0j5 : SpanFeatureComponent (atomOwner ⟨10857,by decide⟩) 138 (⟨144754063,209715200,by decide,by decide⟩ : ℚ) (⟨61068923,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10857_0_0v (by simp) n10857_0_0t5
private theorem n10857_0_0j6 : SpanFeatureComponent (atomOwner ⟨10857,by decide⟩) 138 (⟨144754063,209715200,by decide,by decide⟩ : ℚ) (⟨61068923,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10857_0_0v (fun _ => activeSpan138) n10857_0_0t6
private theorem n10857_0_0j7 : SpanFeatureComponent (atomOwner ⟨10857,by decide⟩) 138 (⟨144754063,209715200,by decide,by decide⟩ : ℚ) (⟨61068923,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10857_0_0v (by simp) n10857_0_0t7
private theorem n10857_0_0j8 : SpanFeatureComponent (atomOwner ⟨10857,by decide⟩) 138 (⟨144754063,209715200,by decide,by decide⟩ : ℚ) (⟨61068923,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10857_0_0v (by simp) n10857_0_0t8
private theorem n10857_0_0j9 : SpanFeatureComponent (atomOwner ⟨10857,by decide⟩) 138 (⟨144754063,209715200,by decide,by decide⟩ : ℚ) (⟨61068923,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10857_0_0v (by simp) n10857_0_0t9
private theorem n10857_0_0j4 : SpanFeatureComponent (atomOwner ⟨10857,by decide⟩) 138 (⟨144754063,209715200,by decide,by decide⟩ : ℚ) (⟨61068923,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10857_valid endpointValue10858_valid endpointPass10857_4
private theorem n10857_0_0j10 : SpanFeatureComponent (atomOwner ⟨10857,by decide⟩) 138 (⟨144754063,209715200,by decide,by decide⟩ : ℚ) (⟨61068923,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10857_valid endpointValue10858_valid endpointPass10857_10
theorem atomReplay10857 : Numerics.SpanFeatureBounds (atomOwner ⟨10857,by decide⟩) (atomSpan ⟨10857,by decide⟩) (atomLeft ⟨10857,by decide⟩) (atomRight ⟨10857,by decide⟩) := by
  have hs : atomSpan ⟨10857,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10857,by decide⟩ = (⟨144754063,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10857,by decide⟩ = (⟨61068923,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10857_0_0j0
  · exact n10857_0_0j1
  · exact n10857_0_0j2
  · exact n10857_0_0j3
  · exact n10857_0_0j4
  · exact n10857_0_0j5
  · exact n10857_0_0j6
  · exact n10857_0_0j7
  · exact n10857_0_0j8
  · exact n10857_0_0j9
  · exact n10857_0_0j10
private theorem n10858_0_0j0 : SpanFeatureComponent (atomOwner ⟨10858,by decide⟩) 138 (⟨61068923,88473600,by decide,by decide⟩ : ℚ) (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10858_0_0v (by simp) n10858_0_0t0
private theorem n10858_0_0j1 : SpanFeatureComponent (atomOwner ⟨10858,by decide⟩) 138 (⟨61068923,88473600,by decide,by decide⟩ : ℚ) (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10858_0_0v (by simp) n10858_0_0t1
private theorem n10858_0_0j2 : SpanFeatureComponent (atomOwner ⟨10858,by decide⟩) 138 (⟨61068923,88473600,by decide,by decide⟩ : ℚ) (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10858_0_0v (by simp) n10858_0_0t2
private theorem n10858_0_0j3 : SpanFeatureComponent (atomOwner ⟨10858,by decide⟩) 138 (⟨61068923,88473600,by decide,by decide⟩ : ℚ) (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10858_0_0v (by simp) n10858_0_0t3
private theorem n10858_0_0j5 : SpanFeatureComponent (atomOwner ⟨10858,by decide⟩) 138 (⟨61068923,88473600,by decide,by decide⟩ : ℚ) (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10858_0_0v (by simp) n10858_0_0t5
private theorem n10858_0_0j6 : SpanFeatureComponent (atomOwner ⟨10858,by decide⟩) 138 (⟨61068923,88473600,by decide,by decide⟩ : ℚ) (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10858_0_0v (fun _ => activeSpan138) n10858_0_0t6
private theorem n10858_0_0j7 : SpanFeatureComponent (atomOwner ⟨10858,by decide⟩) 138 (⟨61068923,88473600,by decide,by decide⟩ : ℚ) (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10858_0_0v (by simp) n10858_0_0t7
private theorem n10858_0_0j8 : SpanFeatureComponent (atomOwner ⟨10858,by decide⟩) 138 (⟨61068923,88473600,by decide,by decide⟩ : ℚ) (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10858_0_0v (by simp) n10858_0_0t8
private theorem n10858_0_0j9 : SpanFeatureComponent (atomOwner ⟨10858,by decide⟩) 138 (⟨61068923,88473600,by decide,by decide⟩ : ℚ) (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10858_0_0v (by simp) n10858_0_0t9
private theorem n10858_0_0j4 : SpanFeatureComponent (atomOwner ⟨10858,by decide⟩) 138 (⟨61068923,88473600,by decide,by decide⟩ : ℚ) (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10858_valid endpointValue10859_valid endpointPass10858_4
private theorem n10858_0_0j10 : SpanFeatureComponent (atomOwner ⟨10858,by decide⟩) 138 (⟨61068923,88473600,by decide,by decide⟩ : ℚ) (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10858_valid endpointValue10859_valid endpointPass10858_10
theorem atomReplay10858 : Numerics.SpanFeatureBounds (atomOwner ⟨10858,by decide⟩) (atomSpan ⟨10858,by decide⟩) (atomLeft ⟨10858,by decide⟩) (atomRight ⟨10858,by decide⟩) := by
  have hs : atomSpan ⟨10858,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10858,by decide⟩ = (⟨61068923,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10858,by decide⟩ = (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10858_0_0j0
  · exact n10858_0_0j1
  · exact n10858_0_0j2
  · exact n10858_0_0j3
  · exact n10858_0_0j4
  · exact n10858_0_0j5
  · exact n10858_0_0j6
  · exact n10858_0_0j7
  · exact n10858_0_0j8
  · exact n10858_0_0j9
  · exact n10858_0_0j10
private theorem n10859_0_0j0 : SpanFeatureComponent (atomOwner ⟨10859,by decide⟩) 138 (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) (⟨18094983,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10859_0_0v (by simp) n10859_0_0t0
private theorem n10859_0_0j1 : SpanFeatureComponent (atomOwner ⟨10859,by decide⟩) 138 (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) (⟨18094983,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10859_0_0v (by simp) n10859_0_0t1
private theorem n10859_0_0j2 : SpanFeatureComponent (atomOwner ⟨10859,by decide⟩) 138 (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) (⟨18094983,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10859_0_0v (by simp) n10859_0_0t2
private theorem n10859_0_0j3 : SpanFeatureComponent (atomOwner ⟨10859,by decide⟩) 138 (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) (⟨18094983,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10859_0_0v (by simp) n10859_0_0t3
private theorem n10859_0_0j5 : SpanFeatureComponent (atomOwner ⟨10859,by decide⟩) 138 (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) (⟨18094983,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10859_0_0v (by simp) n10859_0_0t5
private theorem n10859_0_0j6 : SpanFeatureComponent (atomOwner ⟨10859,by decide⟩) 138 (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) (⟨18094983,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10859_0_0v (fun _ => activeSpan138) n10859_0_0t6
private theorem n10859_0_0j7 : SpanFeatureComponent (atomOwner ⟨10859,by decide⟩) 138 (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) (⟨18094983,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10859_0_0v (by simp) n10859_0_0t7
private theorem n10859_0_0j8 : SpanFeatureComponent (atomOwner ⟨10859,by decide⟩) 138 (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) (⟨18094983,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10859_0_0v (by simp) n10859_0_0t8
private theorem n10859_0_0j9 : SpanFeatureComponent (atomOwner ⟨10859,by decide⟩) 138 (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) (⟨18094983,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10859_0_0v (by simp) n10859_0_0t9
private theorem n10859_0_0j4 : SpanFeatureComponent (atomOwner ⟨10859,by decide⟩) 138 (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) (⟨18094983,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10859_valid endpointValue10860_valid endpointPass10859_4
private theorem n10859_0_0j10 : SpanFeatureComponent (atomOwner ⟨10859,by decide⟩) 138 (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) (⟨18094983,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10859_valid endpointValue10860_valid endpointPass10859_10
theorem atomReplay10859 : Numerics.SpanFeatureBounds (atomOwner ⟨10859,by decide⟩) (atomSpan ⟨10859,by decide⟩) (atomLeft ⟨10859,by decide⟩) (atomRight ⟨10859,by decide⟩) := by
  have hs : atomSpan ⟨10859,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10859,by decide⟩ = (⟨3908463283,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10859,by decide⟩ = (⟨18094983,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10859_0_0j0
  · exact n10859_0_0j1
  · exact n10859_0_0j2
  · exact n10859_0_0j3
  · exact n10859_0_0j4
  · exact n10859_0_0j5
  · exact n10859_0_0j6
  · exact n10859_0_0j7
  · exact n10859_0_0j8
  · exact n10859_0_0j9
  · exact n10859_0_0j10
private theorem n10860_0_0j0 : SpanFeatureComponent (atomOwner ⟨10860,by decide⟩) 138 (⟨18094983,26214400,by decide,by decide⟩ : ℚ) (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10860_0_0v (by simp) n10860_0_0t0
private theorem n10860_0_0j1 : SpanFeatureComponent (atomOwner ⟨10860,by decide⟩) 138 (⟨18094983,26214400,by decide,by decide⟩ : ℚ) (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10860_0_0v (by simp) n10860_0_0t1
private theorem n10860_0_0j2 : SpanFeatureComponent (atomOwner ⟨10860,by decide⟩) 138 (⟨18094983,26214400,by decide,by decide⟩ : ℚ) (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10860_0_0v (by simp) n10860_0_0t2
private theorem n10860_0_0j3 : SpanFeatureComponent (atomOwner ⟨10860,by decide⟩) 138 (⟨18094983,26214400,by decide,by decide⟩ : ℚ) (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10860_0_0v (by simp) n10860_0_0t3
private theorem n10860_0_0j5 : SpanFeatureComponent (atomOwner ⟨10860,by decide⟩) 138 (⟨18094983,26214400,by decide,by decide⟩ : ℚ) (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10860_0_0v (by simp) n10860_0_0t5
private theorem n10860_0_0j6 : SpanFeatureComponent (atomOwner ⟨10860,by decide⟩) 138 (⟨18094983,26214400,by decide,by decide⟩ : ℚ) (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10860_0_0v (fun _ => activeSpan138) n10860_0_0t6
private theorem n10860_0_0j7 : SpanFeatureComponent (atomOwner ⟨10860,by decide⟩) 138 (⟨18094983,26214400,by decide,by decide⟩ : ℚ) (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10860_0_0v (by simp) n10860_0_0t7
private theorem n10860_0_0j8 : SpanFeatureComponent (atomOwner ⟨10860,by decide⟩) 138 (⟨18094983,26214400,by decide,by decide⟩ : ℚ) (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10860_0_0v (by simp) n10860_0_0t8
private theorem n10860_0_0j9 : SpanFeatureComponent (atomOwner ⟨10860,by decide⟩) 138 (⟨18094983,26214400,by decide,by decide⟩ : ℚ) (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10860_0_0v (by simp) n10860_0_0t9
private theorem n10860_0_0j4 : SpanFeatureComponent (atomOwner ⟨10860,by decide⟩) 138 (⟨18094983,26214400,by decide,by decide⟩ : ℚ) (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10860_valid endpointValue10861_valid endpointPass10860_4
private theorem n10860_0_0j10 : SpanFeatureComponent (atomOwner ⟨10860,by decide⟩) 138 (⟨18094983,26214400,by decide,by decide⟩ : ℚ) (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10860_valid endpointValue10861_valid endpointPass10860_10
theorem atomReplay10860 : Numerics.SpanFeatureBounds (atomOwner ⟨10860,by decide⟩) (atomSpan ⟨10860,by decide⟩) (atomLeft ⟨10860,by decide⟩) (atomRight ⟨10860,by decide⟩) := by
  have hs : atomSpan ⟨10860,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10860,by decide⟩ = (⟨18094983,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10860,by decide⟩ = (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10860_0_0j0
  · exact n10860_0_0j1
  · exact n10860_0_0j2
  · exact n10860_0_0j3
  · exact n10860_0_0j4
  · exact n10860_0_0j5
  · exact n10860_0_0j6
  · exact n10860_0_0j7
  · exact n10860_0_0j8
  · exact n10860_0_0j9
  · exact n10860_0_0j10
private theorem n10861_0_0j0 : SpanFeatureComponent (atomOwner ⟨10861,by decide⟩) 138 (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) (⟨7634033,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10861_0_0v (by simp) n10861_0_0t0
private theorem n10861_0_0j1 : SpanFeatureComponent (atomOwner ⟨10861,by decide⟩) 138 (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) (⟨7634033,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10861_0_0v (by simp) n10861_0_0t1
private theorem n10861_0_0j2 : SpanFeatureComponent (atomOwner ⟨10861,by decide⟩) 138 (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) (⟨7634033,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10861_0_0v (by simp) n10861_0_0t2
private theorem n10861_0_0j3 : SpanFeatureComponent (atomOwner ⟨10861,by decide⟩) 138 (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) (⟨7634033,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10861_0_0v (by simp) n10861_0_0t3
private theorem n10861_0_0j5 : SpanFeatureComponent (atomOwner ⟨10861,by decide⟩) 138 (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) (⟨7634033,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10861_0_0v (by simp) n10861_0_0t5
private theorem n10861_0_0j6 : SpanFeatureComponent (atomOwner ⟨10861,by decide⟩) 138 (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) (⟨7634033,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10861_0_0v (fun _ => activeSpan138) n10861_0_0t6
private theorem n10861_0_0j7 : SpanFeatureComponent (atomOwner ⟨10861,by decide⟩) 138 (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) (⟨7634033,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10861_0_0v (by simp) n10861_0_0t7
private theorem n10861_0_0j8 : SpanFeatureComponent (atomOwner ⟨10861,by decide⟩) 138 (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) (⟨7634033,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10861_0_0v (by simp) n10861_0_0t8
private theorem n10861_0_0j9 : SpanFeatureComponent (atomOwner ⟨10861,by decide⟩) 138 (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) (⟨7634033,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10861_0_0v (by simp) n10861_0_0t9
private theorem n10861_0_0j4 : SpanFeatureComponent (atomOwner ⟨10861,by decide⟩) 138 (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) (⟨7634033,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10861_valid endpointValue10862_valid endpointPass10861_4
private theorem n10861_0_0j10 : SpanFeatureComponent (atomOwner ⟨10861,by decide⟩) 138 (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) (⟨7634033,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10861_valid endpointValue10862_valid endpointPass10861_10
theorem atomReplay10861 : Numerics.SpanFeatureBounds (atomOwner ⟨10861,by decide⟩) (atomSpan ⟨10861,by decide⟩) (atomLeft ⟨10861,by decide⟩) (atomRight ⟨10861,by decide⟩) := by
  have hs : atomSpan ⟨10861,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10861,by decide⟩ = (⟨3908570201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10861,by decide⟩ = (⟨7634033,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10861_0_0j0
  · exact n10861_0_0j1
  · exact n10861_0_0j2
  · exact n10861_0_0j3
  · exact n10861_0_0j4
  · exact n10861_0_0j5
  · exact n10861_0_0j6
  · exact n10861_0_0j7
  · exact n10861_0_0j8
  · exact n10861_0_0j9
  · exact n10861_0_0j10
private theorem n10862_0_0j0 : SpanFeatureComponent (atomOwner ⟨10862,by decide⟩) 138 (⟨7634033,11059200,by decide,by decide⟩ : ℚ) (⟨144765941,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10862_0_0v (by simp) n10862_0_0t0
private theorem n10862_0_0j1 : SpanFeatureComponent (atomOwner ⟨10862,by decide⟩) 138 (⟨7634033,11059200,by decide,by decide⟩ : ℚ) (⟨144765941,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10862_0_0v (by simp) n10862_0_0t1
private theorem n10862_0_0j2 : SpanFeatureComponent (atomOwner ⟨10862,by decide⟩) 138 (⟨7634033,11059200,by decide,by decide⟩ : ℚ) (⟨144765941,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10862_0_0v (by simp) n10862_0_0t2
private theorem n10862_0_0j3 : SpanFeatureComponent (atomOwner ⟨10862,by decide⟩) 138 (⟨7634033,11059200,by decide,by decide⟩ : ℚ) (⟨144765941,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10862_0_0v (by simp) n10862_0_0t3
private theorem n10862_0_0j5 : SpanFeatureComponent (atomOwner ⟨10862,by decide⟩) 138 (⟨7634033,11059200,by decide,by decide⟩ : ℚ) (⟨144765941,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10862_0_0v (by simp) n10862_0_0t5
private theorem n10862_0_0j6 : SpanFeatureComponent (atomOwner ⟨10862,by decide⟩) 138 (⟨7634033,11059200,by decide,by decide⟩ : ℚ) (⟨144765941,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10862_0_0v (fun _ => activeSpan138) n10862_0_0t6
private theorem n10862_0_0j7 : SpanFeatureComponent (atomOwner ⟨10862,by decide⟩) 138 (⟨7634033,11059200,by decide,by decide⟩ : ℚ) (⟨144765941,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10862_0_0v (by simp) n10862_0_0t7
private theorem n10862_0_0j8 : SpanFeatureComponent (atomOwner ⟨10862,by decide⟩) 138 (⟨7634033,11059200,by decide,by decide⟩ : ℚ) (⟨144765941,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10862_0_0v (by simp) n10862_0_0t8
private theorem n10862_0_0j9 : SpanFeatureComponent (atomOwner ⟨10862,by decide⟩) 138 (⟨7634033,11059200,by decide,by decide⟩ : ℚ) (⟨144765941,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10862_0_0v (by simp) n10862_0_0t9
private theorem n10862_0_0j4 : SpanFeatureComponent (atomOwner ⟨10862,by decide⟩) 138 (⟨7634033,11059200,by decide,by decide⟩ : ℚ) (⟨144765941,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10862_valid endpointValue10863_valid endpointPass10862_4
private theorem n10862_0_0j10 : SpanFeatureComponent (atomOwner ⟨10862,by decide⟩) 138 (⟨7634033,11059200,by decide,by decide⟩ : ℚ) (⟨144765941,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10862_valid endpointValue10863_valid endpointPass10862_10
theorem atomReplay10862 : Numerics.SpanFeatureBounds (atomOwner ⟨10862,by decide⟩) (atomSpan ⟨10862,by decide⟩) (atomLeft ⟨10862,by decide⟩) (atomRight ⟨10862,by decide⟩) := by
  have hs : atomSpan ⟨10862,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10862,by decide⟩ = (⟨7634033,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10862,by decide⟩ = (⟨144765941,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10862_0_0j0
  · exact n10862_0_0j1
  · exact n10862_0_0j2
  · exact n10862_0_0j3
  · exact n10862_0_0j4
  · exact n10862_0_0j5
  · exact n10862_0_0j6
  · exact n10862_0_0j7
  · exact n10862_0_0j8
  · exact n10862_0_0j9
  · exact n10862_0_0j10
private theorem n10863_0_0j0 : SpanFeatureComponent (atomOwner ⟨10863,by decide⟩) 138 (⟨144765941,209715200,by decide,by decide⟩ : ℚ) (⟨488592091,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10863_0_0v (by simp) n10863_0_0t0
private theorem n10863_0_0j1 : SpanFeatureComponent (atomOwner ⟨10863,by decide⟩) 138 (⟨144765941,209715200,by decide,by decide⟩ : ℚ) (⟨488592091,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10863_0_0v (by simp) n10863_0_0t1
private theorem n10863_0_0j2 : SpanFeatureComponent (atomOwner ⟨10863,by decide⟩) 138 (⟨144765941,209715200,by decide,by decide⟩ : ℚ) (⟨488592091,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10863_0_0v (by simp) n10863_0_0t2
private theorem n10863_0_0j3 : SpanFeatureComponent (atomOwner ⟨10863,by decide⟩) 138 (⟨144765941,209715200,by decide,by decide⟩ : ℚ) (⟨488592091,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10863_0_0v (by simp) n10863_0_0t3
private theorem n10863_0_0j5 : SpanFeatureComponent (atomOwner ⟨10863,by decide⟩) 138 (⟨144765941,209715200,by decide,by decide⟩ : ℚ) (⟨488592091,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10863_0_0v (by simp) n10863_0_0t5
private theorem n10863_0_0j6 : SpanFeatureComponent (atomOwner ⟨10863,by decide⟩) 138 (⟨144765941,209715200,by decide,by decide⟩ : ℚ) (⟨488592091,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10863_0_0v (fun _ => activeSpan138) n10863_0_0t6
private theorem n10863_0_0j7 : SpanFeatureComponent (atomOwner ⟨10863,by decide⟩) 138 (⟨144765941,209715200,by decide,by decide⟩ : ℚ) (⟨488592091,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10863_0_0v (by simp) n10863_0_0t7
private theorem n10863_0_0j8 : SpanFeatureComponent (atomOwner ⟨10863,by decide⟩) 138 (⟨144765941,209715200,by decide,by decide⟩ : ℚ) (⟨488592091,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10863_0_0v (by simp) n10863_0_0t8
private theorem n10863_0_0j9 : SpanFeatureComponent (atomOwner ⟨10863,by decide⟩) 138 (⟨144765941,209715200,by decide,by decide⟩ : ℚ) (⟨488592091,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10863_0_0v (by simp) n10863_0_0t9
private theorem n10863_0_0j4 : SpanFeatureComponent (atomOwner ⟨10863,by decide⟩) 138 (⟨144765941,209715200,by decide,by decide⟩ : ℚ) (⟨488592091,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10863_valid endpointValue10864_valid endpointPass10863_4
private theorem n10863_0_0j10 : SpanFeatureComponent (atomOwner ⟨10863,by decide⟩) 138 (⟨144765941,209715200,by decide,by decide⟩ : ℚ) (⟨488592091,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10863_valid endpointValue10864_valid endpointPass10863_10
theorem atomReplay10863 : Numerics.SpanFeatureBounds (atomOwner ⟨10863,by decide⟩) (atomSpan ⟨10863,by decide⟩) (atomLeft ⟨10863,by decide⟩) (atomRight ⟨10863,by decide⟩) := by
  have hs : atomSpan ⟨10863,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10863,by decide⟩ = (⟨144765941,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10863,by decide⟩ = (⟨488592091,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10863_0_0j0
  · exact n10863_0_0j1
  · exact n10863_0_0j2
  · exact n10863_0_0j3
  · exact n10863_0_0j4
  · exact n10863_0_0j5
  · exact n10863_0_0j6
  · exact n10863_0_0j7
  · exact n10863_0_0j8
  · exact n10863_0_0j9
  · exact n10863_0_0j10
private theorem n10864_0_0j0 : SpanFeatureComponent (atomOwner ⟨10864,by decide⟩) 138 (⟨488592091,707788800,by decide,by decide⟩ : ℚ) (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10864_0_0v (by simp) n10864_0_0t0
private theorem n10864_0_0j1 : SpanFeatureComponent (atomOwner ⟨10864,by decide⟩) 138 (⟨488592091,707788800,by decide,by decide⟩ : ℚ) (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10864_0_0v (by simp) n10864_0_0t1
private theorem n10864_0_0j2 : SpanFeatureComponent (atomOwner ⟨10864,by decide⟩) 138 (⟨488592091,707788800,by decide,by decide⟩ : ℚ) (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10864_0_0v (by simp) n10864_0_0t2
private theorem n10864_0_0j3 : SpanFeatureComponent (atomOwner ⟨10864,by decide⟩) 138 (⟨488592091,707788800,by decide,by decide⟩ : ℚ) (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10864_0_0v (by simp) n10864_0_0t3
private theorem n10864_0_0j5 : SpanFeatureComponent (atomOwner ⟨10864,by decide⟩) 138 (⟨488592091,707788800,by decide,by decide⟩ : ℚ) (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10864_0_0v (by simp) n10864_0_0t5
private theorem n10864_0_0j6 : SpanFeatureComponent (atomOwner ⟨10864,by decide⟩) 138 (⟨488592091,707788800,by decide,by decide⟩ : ℚ) (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10864_0_0v (fun _ => activeSpan138) n10864_0_0t6
private theorem n10864_0_0j7 : SpanFeatureComponent (atomOwner ⟨10864,by decide⟩) 138 (⟨488592091,707788800,by decide,by decide⟩ : ℚ) (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10864_0_0v (by simp) n10864_0_0t7
private theorem n10864_0_0j8 : SpanFeatureComponent (atomOwner ⟨10864,by decide⟩) 138 (⟨488592091,707788800,by decide,by decide⟩ : ℚ) (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10864_0_0v (by simp) n10864_0_0t8
private theorem n10864_0_0j9 : SpanFeatureComponent (atomOwner ⟨10864,by decide⟩) 138 (⟨488592091,707788800,by decide,by decide⟩ : ℚ) (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10864_0_0v (by simp) n10864_0_0t9
private theorem n10864_0_0j4 : SpanFeatureComponent (atomOwner ⟨10864,by decide⟩) 138 (⟨488592091,707788800,by decide,by decide⟩ : ℚ) (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10864_valid endpointValue10865_valid endpointPass10864_4
private theorem n10864_0_0j10 : SpanFeatureComponent (atomOwner ⟨10864,by decide⟩) 138 (⟨488592091,707788800,by decide,by decide⟩ : ℚ) (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10864_valid endpointValue10865_valid endpointPass10864_10
theorem atomReplay10864 : Numerics.SpanFeatureBounds (atomOwner ⟨10864,by decide⟩) (atomSpan ⟨10864,by decide⟩) (atomLeft ⟨10864,by decide⟩) (atomRight ⟨10864,by decide⟩) := by
  have hs : atomSpan ⟨10864,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10864,by decide⟩ = (⟨488592091,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10864,by decide⟩ = (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10864_0_0j0
  · exact n10864_0_0j1
  · exact n10864_0_0j2
  · exact n10864_0_0j3
  · exact n10864_0_0j4
  · exact n10864_0_0j5
  · exact n10864_0_0j6
  · exact n10864_0_0j7
  · exact n10864_0_0j8
  · exact n10864_0_0j9
  · exact n10864_0_0j10
private theorem n10865_0_0j0 : SpanFeatureComponent (atomOwner ⟨10865,by decide⟩) 138 (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) (⟨2262067,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10865_0_0v (by simp) n10865_0_0t0
private theorem n10865_0_0j1 : SpanFeatureComponent (atomOwner ⟨10865,by decide⟩) 138 (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) (⟨2262067,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10865_0_0v (by simp) n10865_0_0t1
private theorem n10865_0_0j2 : SpanFeatureComponent (atomOwner ⟨10865,by decide⟩) 138 (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) (⟨2262067,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10865_0_0v (by simp) n10865_0_0t2
private theorem n10865_0_0j3 : SpanFeatureComponent (atomOwner ⟨10865,by decide⟩) 138 (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) (⟨2262067,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10865_0_0v (by simp) n10865_0_0t3
private theorem n10865_0_0j5 : SpanFeatureComponent (atomOwner ⟨10865,by decide⟩) 138 (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) (⟨2262067,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10865_0_0v (by simp) n10865_0_0t5
private theorem n10865_0_0j6 : SpanFeatureComponent (atomOwner ⟨10865,by decide⟩) 138 (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) (⟨2262067,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10865_0_0v (fun _ => activeSpan138) n10865_0_0t6
private theorem n10865_0_0j7 : SpanFeatureComponent (atomOwner ⟨10865,by decide⟩) 138 (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) (⟨2262067,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10865_0_0v (by simp) n10865_0_0t7
private theorem n10865_0_0j8 : SpanFeatureComponent (atomOwner ⟨10865,by decide⟩) 138 (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) (⟨2262067,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10865_0_0v (by simp) n10865_0_0t8
private theorem n10865_0_0j9 : SpanFeatureComponent (atomOwner ⟨10865,by decide⟩) 138 (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) (⟨2262067,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10865_0_0v (by simp) n10865_0_0t9
private theorem n10865_0_0j4 : SpanFeatureComponent (atomOwner ⟨10865,by decide⟩) 138 (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) (⟨2262067,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10865_valid endpointValue10866_valid endpointPass10865_4
private theorem n10865_0_0j10 : SpanFeatureComponent (atomOwner ⟨10865,by decide⟩) 138 (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) (⟨2262067,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10865_valid endpointValue10866_valid endpointPass10865_10
theorem atomReplay10865 : Numerics.SpanFeatureBounds (atomOwner ⟨10865,by decide⟩) (atomSpan ⟨10865,by decide⟩) (atomLeft ⟨10865,by decide⟩) (atomRight ⟨10865,by decide⟩) := by
  have hs : atomSpan ⟨10865,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10865,by decide⟩ = (⟨3908793853,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10865,by decide⟩ = (⟨2262067,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10865_0_0j0
  · exact n10865_0_0j1
  · exact n10865_0_0j2
  · exact n10865_0_0j3
  · exact n10865_0_0j4
  · exact n10865_0_0j5
  · exact n10865_0_0j6
  · exact n10865_0_0j7
  · exact n10865_0_0j8
  · exact n10865_0_0j9
  · exact n10865_0_0j10
private theorem n10866_0_0j0 : SpanFeatureComponent (atomOwner ⟨10866,by decide⟩) 138 (⟨2262067,3276800,by decide,by decide⟩ : ℚ) (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10866_0_0v (by simp) n10866_0_0t0
private theorem n10866_0_0j1 : SpanFeatureComponent (atomOwner ⟨10866,by decide⟩) 138 (⟨2262067,3276800,by decide,by decide⟩ : ℚ) (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10866_0_0v (by simp) n10866_0_0t1
private theorem n10866_0_0j2 : SpanFeatureComponent (atomOwner ⟨10866,by decide⟩) 138 (⟨2262067,3276800,by decide,by decide⟩ : ℚ) (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10866_0_0v (by simp) n10866_0_0t2
private theorem n10866_0_0j3 : SpanFeatureComponent (atomOwner ⟨10866,by decide⟩) 138 (⟨2262067,3276800,by decide,by decide⟩ : ℚ) (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10866_0_0v (by simp) n10866_0_0t3
private theorem n10866_0_0j5 : SpanFeatureComponent (atomOwner ⟨10866,by decide⟩) 138 (⟨2262067,3276800,by decide,by decide⟩ : ℚ) (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10866_0_0v (by simp) n10866_0_0t5
private theorem n10866_0_0j6 : SpanFeatureComponent (atomOwner ⟨10866,by decide⟩) 138 (⟨2262067,3276800,by decide,by decide⟩ : ℚ) (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10866_0_0v (fun _ => activeSpan138) n10866_0_0t6
private theorem n10866_0_0j7 : SpanFeatureComponent (atomOwner ⟨10866,by decide⟩) 138 (⟨2262067,3276800,by decide,by decide⟩ : ℚ) (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10866_0_0v (by simp) n10866_0_0t7
private theorem n10866_0_0j8 : SpanFeatureComponent (atomOwner ⟨10866,by decide⟩) 138 (⟨2262067,3276800,by decide,by decide⟩ : ℚ) (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10866_0_0v (by simp) n10866_0_0t8
private theorem n10866_0_0j9 : SpanFeatureComponent (atomOwner ⟨10866,by decide⟩) 138 (⟨2262067,3276800,by decide,by decide⟩ : ℚ) (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10866_0_0v (by simp) n10866_0_0t9
private theorem n10866_0_0j4 : SpanFeatureComponent (atomOwner ⟨10866,by decide⟩) 138 (⟨2262067,3276800,by decide,by decide⟩ : ℚ) (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10866_valid endpointValue10867_valid endpointPass10866_4
private theorem n10866_0_0j10 : SpanFeatureComponent (atomOwner ⟨10866,by decide⟩) 138 (⟨2262067,3276800,by decide,by decide⟩ : ℚ) (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10866_valid endpointValue10867_valid endpointPass10866_10
theorem atomReplay10866 : Numerics.SpanFeatureBounds (atomOwner ⟨10866,by decide⟩) (atomSpan ⟨10866,by decide⟩) (atomLeft ⟨10866,by decide⟩) (atomRight ⟨10866,by decide⟩) := by
  have hs : atomSpan ⟨10866,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10866,by decide⟩ = (⟨2262067,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10866,by decide⟩ = (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10866_0_0j0
  · exact n10866_0_0j1
  · exact n10866_0_0j2
  · exact n10866_0_0j3
  · exact n10866_0_0j4
  · exact n10866_0_0j5
  · exact n10866_0_0j6
  · exact n10866_0_0j7
  · exact n10866_0_0j8
  · exact n10866_0_0j9
  · exact n10866_0_0j10
private theorem n10867_0_0j0 : SpanFeatureComponent (atomOwner ⟨10867,by decide⟩) 138 (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) (⟨488621249,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10867_0_0v (by simp) n10867_0_0t0
private theorem n10867_0_0j1 : SpanFeatureComponent (atomOwner ⟨10867,by decide⟩) 138 (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) (⟨488621249,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10867_0_0v (by simp) n10867_0_0t1
private theorem n10867_0_0j2 : SpanFeatureComponent (atomOwner ⟨10867,by decide⟩) 138 (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) (⟨488621249,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10867_0_0v (by simp) n10867_0_0t2
private theorem n10867_0_0j3 : SpanFeatureComponent (atomOwner ⟨10867,by decide⟩) 138 (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) (⟨488621249,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10867_0_0v (by simp) n10867_0_0t3
private theorem n10867_0_0j5 : SpanFeatureComponent (atomOwner ⟨10867,by decide⟩) 138 (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) (⟨488621249,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10867_0_0v (by simp) n10867_0_0t5
private theorem n10867_0_0j6 : SpanFeatureComponent (atomOwner ⟨10867,by decide⟩) 138 (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) (⟨488621249,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10867_0_0v (fun _ => activeSpan138) n10867_0_0t6
private theorem n10867_0_0j7 : SpanFeatureComponent (atomOwner ⟨10867,by decide⟩) 138 (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) (⟨488621249,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10867_0_0v (by simp) n10867_0_0t7
private theorem n10867_0_0j8 : SpanFeatureComponent (atomOwner ⟨10867,by decide⟩) 138 (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) (⟨488621249,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10867_0_0v (by simp) n10867_0_0t8
private theorem n10867_0_0j9 : SpanFeatureComponent (atomOwner ⟨10867,by decide⟩) 138 (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) (⟨488621249,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10867_0_0v (by simp) n10867_0_0t9
private theorem n10867_0_0j4 : SpanFeatureComponent (atomOwner ⟨10867,by decide⟩) 138 (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) (⟨488621249,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10867_valid endpointValue10868_valid endpointPass10867_4
private theorem n10867_0_0j10 : SpanFeatureComponent (atomOwner ⟨10867,by decide⟩) 138 (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) (⟨488621249,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10867_valid endpointValue10868_valid endpointPass10867_10
theorem atomReplay10867 : Numerics.SpanFeatureBounds (atomOwner ⟨10867,by decide⟩) (atomSpan ⟨10867,by decide⟩) (atomLeft ⟨10867,by decide⟩) (atomRight ⟨10867,by decide⟩) := by
  have hs : atomSpan ⟨10867,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10867,by decide⟩ = (⟨3908910491,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10867,by decide⟩ = (⟨488621249,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10867_0_0j0
  · exact n10867_0_0j1
  · exact n10867_0_0j2
  · exact n10867_0_0j3
  · exact n10867_0_0j4
  · exact n10867_0_0j5
  · exact n10867_0_0j6
  · exact n10867_0_0j7
  · exact n10867_0_0j8
  · exact n10867_0_0j9
  · exact n10867_0_0j10
private theorem n10868_0_0j0 : SpanFeatureComponent (atomOwner ⟨10868,by decide⟩) 138 (⟨488621249,707788800,by decide,by decide⟩ : ℚ) (⟨144778899,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10868_0_0v (by simp) n10868_0_0t0
private theorem n10868_0_0j1 : SpanFeatureComponent (atomOwner ⟨10868,by decide⟩) 138 (⟨488621249,707788800,by decide,by decide⟩ : ℚ) (⟨144778899,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10868_0_0v (by simp) n10868_0_0t1
private theorem n10868_0_0j2 : SpanFeatureComponent (atomOwner ⟨10868,by decide⟩) 138 (⟨488621249,707788800,by decide,by decide⟩ : ℚ) (⟨144778899,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10868_0_0v (by simp) n10868_0_0t2
private theorem n10868_0_0j3 : SpanFeatureComponent (atomOwner ⟨10868,by decide⟩) 138 (⟨488621249,707788800,by decide,by decide⟩ : ℚ) (⟨144778899,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10868_0_0v (by simp) n10868_0_0t3
private theorem n10868_0_0j5 : SpanFeatureComponent (atomOwner ⟨10868,by decide⟩) 138 (⟨488621249,707788800,by decide,by decide⟩ : ℚ) (⟨144778899,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10868_0_0v (by simp) n10868_0_0t5
private theorem n10868_0_0j6 : SpanFeatureComponent (atomOwner ⟨10868,by decide⟩) 138 (⟨488621249,707788800,by decide,by decide⟩ : ℚ) (⟨144778899,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10868_0_0v (fun _ => activeSpan138) n10868_0_0t6
private theorem n10868_0_0j7 : SpanFeatureComponent (atomOwner ⟨10868,by decide⟩) 138 (⟨488621249,707788800,by decide,by decide⟩ : ℚ) (⟨144778899,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10868_0_0v (by simp) n10868_0_0t7
private theorem n10868_0_0j8 : SpanFeatureComponent (atomOwner ⟨10868,by decide⟩) 138 (⟨488621249,707788800,by decide,by decide⟩ : ℚ) (⟨144778899,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10868_0_0v (by simp) n10868_0_0t8
private theorem n10868_0_0j9 : SpanFeatureComponent (atomOwner ⟨10868,by decide⟩) 138 (⟨488621249,707788800,by decide,by decide⟩ : ℚ) (⟨144778899,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10868_0_0v (by simp) n10868_0_0t9
private theorem n10868_0_0j4 : SpanFeatureComponent (atomOwner ⟨10868,by decide⟩) 138 (⟨488621249,707788800,by decide,by decide⟩ : ℚ) (⟨144778899,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10868_valid endpointValue10869_valid endpointPass10868_4
private theorem n10868_0_0j10 : SpanFeatureComponent (atomOwner ⟨10868,by decide⟩) 138 (⟨488621249,707788800,by decide,by decide⟩ : ℚ) (⟨144778899,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10868_valid endpointValue10869_valid endpointPass10868_10
theorem atomReplay10868 : Numerics.SpanFeatureBounds (atomOwner ⟨10868,by decide⟩) (atomSpan ⟨10868,by decide⟩) (atomLeft ⟨10868,by decide⟩) (atomRight ⟨10868,by decide⟩) := by
  have hs : atomSpan ⟨10868,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10868,by decide⟩ = (⟨488621249,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10868,by decide⟩ = (⟨144778899,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10868_0_0j0
  · exact n10868_0_0j1
  · exact n10868_0_0j2
  · exact n10868_0_0j3
  · exact n10868_0_0j4
  · exact n10868_0_0j5
  · exact n10868_0_0j6
  · exact n10868_0_0j7
  · exact n10868_0_0j8
  · exact n10868_0_0j9
  · exact n10868_0_0j10
private theorem n10869_0_0j0 : SpanFeatureComponent (atomOwner ⟨10869,by decide⟩) 138 (⟨144778899,209715200,by decide,by decide⟩ : ℚ) (⟨466,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10869_0_0v (by simp) n10869_0_0t0
private theorem n10869_0_0j1 : SpanFeatureComponent (atomOwner ⟨10869,by decide⟩) 138 (⟨144778899,209715200,by decide,by decide⟩ : ℚ) (⟨466,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10869_0_0v (by simp) n10869_0_0t1
private theorem n10869_0_0j2 : SpanFeatureComponent (atomOwner ⟨10869,by decide⟩) 138 (⟨144778899,209715200,by decide,by decide⟩ : ℚ) (⟨466,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10869_0_0v (by simp) n10869_0_0t2
private theorem n10869_0_0j3 : SpanFeatureComponent (atomOwner ⟨10869,by decide⟩) 138 (⟨144778899,209715200,by decide,by decide⟩ : ℚ) (⟨466,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10869_0_0v (by simp) n10869_0_0t3
private theorem n10869_0_0j5 : SpanFeatureComponent (atomOwner ⟨10869,by decide⟩) 138 (⟨144778899,209715200,by decide,by decide⟩ : ℚ) (⟨466,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10869_0_0v (by simp) n10869_0_0t5
private theorem n10869_0_0j6 : SpanFeatureComponent (atomOwner ⟨10869,by decide⟩) 138 (⟨144778899,209715200,by decide,by decide⟩ : ℚ) (⟨466,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10869_0_0v (fun _ => activeSpan138) n10869_0_0t6
private theorem n10869_0_0j7 : SpanFeatureComponent (atomOwner ⟨10869,by decide⟩) 138 (⟨144778899,209715200,by decide,by decide⟩ : ℚ) (⟨466,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10869_0_0v (by simp) n10869_0_0t7
private theorem n10869_0_0j8 : SpanFeatureComponent (atomOwner ⟨10869,by decide⟩) 138 (⟨144778899,209715200,by decide,by decide⟩ : ℚ) (⟨466,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10869_0_0v (by simp) n10869_0_0t8
private theorem n10869_0_0j9 : SpanFeatureComponent (atomOwner ⟨10869,by decide⟩) 138 (⟨144778899,209715200,by decide,by decide⟩ : ℚ) (⟨466,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10869_0_0v (by simp) n10869_0_0t9
private theorem n10869_0_0j4 : SpanFeatureComponent (atomOwner ⟨10869,by decide⟩) 138 (⟨144778899,209715200,by decide,by decide⟩ : ℚ) (⟨466,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10869_valid endpointValue10870_valid endpointPass10869_4
private theorem n10869_0_0j10 : SpanFeatureComponent (atomOwner ⟨10869,by decide⟩) 138 (⟨144778899,209715200,by decide,by decide⟩ : ℚ) (⟨466,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10869_valid endpointValue10870_valid endpointPass10869_10
theorem atomReplay10869 : Numerics.SpanFeatureBounds (atomOwner ⟨10869,by decide⟩) (atomSpan ⟨10869,by decide⟩) (atomLeft ⟨10869,by decide⟩) (atomRight ⟨10869,by decide⟩) := by
  have hs : atomSpan ⟨10869,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10869,by decide⟩ = (⟨144778899,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10869,by decide⟩ = (⟨466,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10869_0_0j0
  · exact n10869_0_0j1
  · exact n10869_0_0j2
  · exact n10869_0_0j3
  · exact n10869_0_0j4
  · exact n10869_0_0j5
  · exact n10869_0_0j6
  · exact n10869_0_0j7
  · exact n10869_0_0j8
  · exact n10869_0_0j9
  · exact n10869_0_0j10
private theorem n10870_0_0j0 : SpanFeatureComponent (atomOwner ⟨10870,by decide⟩) 138 (⟨466,675,by decide,by decide⟩ : ℚ) (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10870_0_0v (by simp) n10870_0_0t0
private theorem n10870_0_0j1 : SpanFeatureComponent (atomOwner ⟨10870,by decide⟩) 138 (⟨466,675,by decide,by decide⟩ : ℚ) (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10870_0_0v (by simp) n10870_0_0t1
private theorem n10870_0_0j2 : SpanFeatureComponent (atomOwner ⟨10870,by decide⟩) 138 (⟨466,675,by decide,by decide⟩ : ℚ) (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10870_0_0v (by simp) n10870_0_0t2
private theorem n10870_0_0j3 : SpanFeatureComponent (atomOwner ⟨10870,by decide⟩) 138 (⟨466,675,by decide,by decide⟩ : ℚ) (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10870_0_0v (by simp) n10870_0_0t3
private theorem n10870_0_0j5 : SpanFeatureComponent (atomOwner ⟨10870,by decide⟩) 138 (⟨466,675,by decide,by decide⟩ : ℚ) (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10870_0_0v (by simp) n10870_0_0t5
private theorem n10870_0_0j6 : SpanFeatureComponent (atomOwner ⟨10870,by decide⟩) 138 (⟨466,675,by decide,by decide⟩ : ℚ) (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10870_0_0v (fun _ => activeSpan138) n10870_0_0t6
private theorem n10870_0_0j7 : SpanFeatureComponent (atomOwner ⟨10870,by decide⟩) 138 (⟨466,675,by decide,by decide⟩ : ℚ) (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10870_0_0v (by simp) n10870_0_0t7
private theorem n10870_0_0j8 : SpanFeatureComponent (atomOwner ⟨10870,by decide⟩) 138 (⟨466,675,by decide,by decide⟩ : ℚ) (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10870_0_0v (by simp) n10870_0_0t8
private theorem n10870_0_0j9 : SpanFeatureComponent (atomOwner ⟨10870,by decide⟩) 138 (⟨466,675,by decide,by decide⟩ : ℚ) (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10870_0_0v (by simp) n10870_0_0t9
private theorem n10870_0_0j4 : SpanFeatureComponent (atomOwner ⟨10870,by decide⟩) 138 (⟨466,675,by decide,by decide⟩ : ℚ) (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10870_valid endpointValue10871_valid endpointPass10870_4
private theorem n10870_0_0j10 : SpanFeatureComponent (atomOwner ⟨10870,by decide⟩) 138 (⟨466,675,by decide,by decide⟩ : ℚ) (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10870_valid endpointValue10871_valid endpointPass10870_10
theorem atomReplay10870 : Numerics.SpanFeatureBounds (atomOwner ⟨10870,by decide⟩) (atomSpan ⟨10870,by decide⟩) (atomLeft ⟨10870,by decide⟩) (atomRight ⟨10870,by decide⟩) := by
  have hs : atomSpan ⟨10870,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10870,by decide⟩ = (⟨466,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10870,by decide⟩ = (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10870_0_0j0
  · exact n10870_0_0j1
  · exact n10870_0_0j2
  · exact n10870_0_0j3
  · exact n10870_0_0j4
  · exact n10870_0_0j5
  · exact n10870_0_0j6
  · exact n10870_0_0j7
  · exact n10870_0_0j8
  · exact n10870_0_0j9
  · exact n10870_0_0j10
private theorem n10871_0_0j0 : SpanFeatureComponent (atomOwner ⟨10871,by decide⟩) 138 (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) (⟨18098221,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10871_0_0v (by simp) n10871_0_0t0
private theorem n10871_0_0j1 : SpanFeatureComponent (atomOwner ⟨10871,by decide⟩) 138 (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) (⟨18098221,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10871_0_0v (by simp) n10871_0_0t1
private theorem n10871_0_0j2 : SpanFeatureComponent (atomOwner ⟨10871,by decide⟩) 138 (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) (⟨18098221,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10871_0_0v (by simp) n10871_0_0t2
private theorem n10871_0_0j3 : SpanFeatureComponent (atomOwner ⟨10871,by decide⟩) 138 (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) (⟨18098221,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10871_0_0v (by simp) n10871_0_0t3
private theorem n10871_0_0j5 : SpanFeatureComponent (atomOwner ⟨10871,by decide⟩) 138 (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) (⟨18098221,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10871_0_0v (by simp) n10871_0_0t5
private theorem n10871_0_0j6 : SpanFeatureComponent (atomOwner ⟨10871,by decide⟩) 138 (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) (⟨18098221,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10871_0_0v (fun _ => activeSpan138) n10871_0_0t6
private theorem n10871_0_0j7 : SpanFeatureComponent (atomOwner ⟨10871,by decide⟩) 138 (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) (⟨18098221,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10871_0_0v (by simp) n10871_0_0t7
private theorem n10871_0_0j8 : SpanFeatureComponent (atomOwner ⟨10871,by decide⟩) 138 (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) (⟨18098221,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10871_0_0v (by simp) n10871_0_0t8
private theorem n10871_0_0j9 : SpanFeatureComponent (atomOwner ⟨10871,by decide⟩) 138 (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) (⟨18098221,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10871_0_0v (by simp) n10871_0_0t9
private theorem n10871_0_0j4 : SpanFeatureComponent (atomOwner ⟨10871,by decide⟩) 138 (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) (⟨18098221,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10871_valid endpointValue10872_valid endpointPass10871_4
private theorem n10871_0_0j10 : SpanFeatureComponent (atomOwner ⟨10871,by decide⟩) 138 (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) (⟨18098221,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10871_valid endpointValue10872_valid endpointPass10871_10
theorem atomReplay10871 : Numerics.SpanFeatureBounds (atomOwner ⟨10871,by decide⟩) (atomSpan ⟨10871,by decide⟩) (atomLeft ⟨10871,by decide⟩) (atomRight ⟨10871,by decide⟩) := by
  have hs : atomSpan ⟨10871,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10871,by decide⟩ = (⟨3909153151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10871,by decide⟩ = (⟨18098221,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10871_0_0j0
  · exact n10871_0_0j1
  · exact n10871_0_0j2
  · exact n10871_0_0j3
  · exact n10871_0_0j4
  · exact n10871_0_0j5
  · exact n10871_0_0j6
  · exact n10871_0_0j7
  · exact n10871_0_0j8
  · exact n10871_0_0j9
  · exact n10871_0_0j10
private theorem n10872_0_0j0 : SpanFeatureComponent (atomOwner ⟨10872,by decide⟩) 138 (⟨18098221,26214400,by decide,by decide⟩ : ℚ) (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10872_0_0v (by simp) n10872_0_0t0
private theorem n10872_0_0j1 : SpanFeatureComponent (atomOwner ⟨10872,by decide⟩) 138 (⟨18098221,26214400,by decide,by decide⟩ : ℚ) (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10872_0_0v (by simp) n10872_0_0t1
private theorem n10872_0_0j2 : SpanFeatureComponent (atomOwner ⟨10872,by decide⟩) 138 (⟨18098221,26214400,by decide,by decide⟩ : ℚ) (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10872_0_0v (by simp) n10872_0_0t2
private theorem n10872_0_0j3 : SpanFeatureComponent (atomOwner ⟨10872,by decide⟩) 138 (⟨18098221,26214400,by decide,by decide⟩ : ℚ) (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10872_0_0v (by simp) n10872_0_0t3
private theorem n10872_0_0j5 : SpanFeatureComponent (atomOwner ⟨10872,by decide⟩) 138 (⟨18098221,26214400,by decide,by decide⟩ : ℚ) (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10872_0_0v (by simp) n10872_0_0t5
private theorem n10872_0_0j6 : SpanFeatureComponent (atomOwner ⟨10872,by decide⟩) 138 (⟨18098221,26214400,by decide,by decide⟩ : ℚ) (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10872_0_0v (fun _ => activeSpan138) n10872_0_0t6
private theorem n10872_0_0j7 : SpanFeatureComponent (atomOwner ⟨10872,by decide⟩) 138 (⟨18098221,26214400,by decide,by decide⟩ : ℚ) (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10872_0_0v (by simp) n10872_0_0t7
private theorem n10872_0_0j8 : SpanFeatureComponent (atomOwner ⟨10872,by decide⟩) 138 (⟨18098221,26214400,by decide,by decide⟩ : ℚ) (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10872_0_0v (by simp) n10872_0_0t8
private theorem n10872_0_0j9 : SpanFeatureComponent (atomOwner ⟨10872,by decide⟩) 138 (⟨18098221,26214400,by decide,by decide⟩ : ℚ) (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10872_0_0v (by simp) n10872_0_0t9
private theorem n10872_0_0j4 : SpanFeatureComponent (atomOwner ⟨10872,by decide⟩) 138 (⟨18098221,26214400,by decide,by decide⟩ : ℚ) (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10872_valid endpointValue10873_valid endpointPass10872_4
private theorem n10872_0_0j10 : SpanFeatureComponent (atomOwner ⟨10872,by decide⟩) 138 (⟨18098221,26214400,by decide,by decide⟩ : ℚ) (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10872_valid endpointValue10873_valid endpointPass10872_10
theorem atomReplay10872 : Numerics.SpanFeatureBounds (atomOwner ⟨10872,by decide⟩) (atomSpan ⟨10872,by decide⟩) (atomLeft ⟨10872,by decide⟩) (atomRight ⟨10872,by decide⟩) := by
  have hs : atomSpan ⟨10872,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10872,by decide⟩ = (⟨18098221,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10872,by decide⟩ = (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10872_0_0j0
  · exact n10872_0_0j1
  · exact n10872_0_0j2
  · exact n10872_0_0j3
  · exact n10872_0_0j4
  · exact n10872_0_0j5
  · exact n10872_0_0j6
  · exact n10872_0_0j7
  · exact n10872_0_0j8
  · exact n10872_0_0j9
  · exact n10872_0_0j10
private theorem n10873_0_0j0 : SpanFeatureComponent (atomOwner ⟨10873,by decide⟩) 138 (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10873_0_0v (by simp) n10873_0_0t0
private theorem n10873_0_0j1 : SpanFeatureComponent (atomOwner ⟨10873,by decide⟩) 138 (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10873_0_0v (by simp) n10873_0_0t1
private theorem n10873_0_0j2 : SpanFeatureComponent (atomOwner ⟨10873,by decide⟩) 138 (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10873_0_0v (by simp) n10873_0_0t2
private theorem n10873_0_0j3 : SpanFeatureComponent (atomOwner ⟨10873,by decide⟩) 138 (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10873_0_0v (by simp) n10873_0_0t3
private theorem n10873_0_0j5 : SpanFeatureComponent (atomOwner ⟨10873,by decide⟩) 138 (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10873_0_0v (by simp) n10873_0_0t5
private theorem n10873_0_0j6 : SpanFeatureComponent (atomOwner ⟨10873,by decide⟩) 138 (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10873_0_0v (fun _ => activeSpan138) n10873_0_0t6
private theorem n10873_0_0j7 : SpanFeatureComponent (atomOwner ⟨10873,by decide⟩) 138 (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10873_0_0v (by simp) n10873_0_0t7
private theorem n10873_0_0j8 : SpanFeatureComponent (atomOwner ⟨10873,by decide⟩) 138 (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10873_0_0v (by simp) n10873_0_0t8
private theorem n10873_0_0j9 : SpanFeatureComponent (atomOwner ⟨10873,by decide⟩) 138 (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10873_0_0v (by simp) n10873_0_0t9
private theorem n10873_0_0j4 : SpanFeatureComponent (atomOwner ⟨10873,by decide⟩) 138 (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10873_valid endpointValue10874_valid endpointPass10873_4
private theorem n10873_0_0j10 : SpanFeatureComponent (atomOwner ⟨10873,by decide⟩) 138 (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10873_valid endpointValue10874_valid endpointPass10873_10
theorem atomReplay10873 : Numerics.SpanFeatureBounds (atomOwner ⟨10873,by decide⟩) (atomSpan ⟨10873,by decide⟩) (atomLeft ⟨10873,by decide⟩) (atomRight ⟨10873,by decide⟩) := by
  have hs : atomSpan ⟨10873,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10873,by decide⟩ = (⟨31273978499,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10873,by decide⟩ = (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10873_0_0j0
  · exact n10873_0_0j1
  · exact n10873_0_0j2
  · exact n10873_0_0j3
  · exact n10873_0_0j4
  · exact n10873_0_0j5
  · exact n10873_0_0j6
  · exact n10873_0_0j7
  · exact n10873_0_0j8
  · exact n10873_0_0j9
  · exact n10873_0_0j10
private theorem n10874_0_0j0 : SpanFeatureComponent (atomOwner ⟨10874,by decide⟩) 138 (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10874_0_0v (by simp) n10874_0_0t0
private theorem n10874_0_0j1 : SpanFeatureComponent (atomOwner ⟨10874,by decide⟩) 138 (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10874_0_0v (by simp) n10874_0_0t1
private theorem n10874_0_0j2 : SpanFeatureComponent (atomOwner ⟨10874,by decide⟩) 138 (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10874_0_0v (by simp) n10874_0_0t2
private theorem n10874_0_0j3 : SpanFeatureComponent (atomOwner ⟨10874,by decide⟩) 138 (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10874_0_0v (by simp) n10874_0_0t3
private theorem n10874_0_0j5 : SpanFeatureComponent (atomOwner ⟨10874,by decide⟩) 138 (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10874_0_0v (by simp) n10874_0_0t5
private theorem n10874_0_0j6 : SpanFeatureComponent (atomOwner ⟨10874,by decide⟩) 138 (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10874_0_0v (fun _ => activeSpan138) n10874_0_0t6
private theorem n10874_0_0j7 : SpanFeatureComponent (atomOwner ⟨10874,by decide⟩) 138 (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10874_0_0v (by simp) n10874_0_0t7
private theorem n10874_0_0j8 : SpanFeatureComponent (atomOwner ⟨10874,by decide⟩) 138 (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10874_0_0v (by simp) n10874_0_0t8
private theorem n10874_0_0j9 : SpanFeatureComponent (atomOwner ⟨10874,by decide⟩) 138 (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10874_0_0v (by simp) n10874_0_0t9
private theorem n10874_0_0j4 : SpanFeatureComponent (atomOwner ⟨10874,by decide⟩) 138 (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10874_valid endpointValue10875_valid endpointPass10874_4
private theorem n10874_0_0j10 : SpanFeatureComponent (atomOwner ⟨10874,by decide⟩) 138 (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10874_valid endpointValue10875_valid endpointPass10874_10
theorem atomReplay10874 : Numerics.SpanFeatureBounds (atomOwner ⟨10874,by decide⟩) (atomSpan ⟨10874,by decide⟩) (atomLeft ⟨10874,by decide⟩) (atomRight ⟨10874,by decide⟩) := by
  have hs : atomSpan ⟨10874,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10874,by decide⟩ = (⟨3909279077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10874,by decide⟩ = (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10874_0_0j0
  · exact n10874_0_0j1
  · exact n10874_0_0j2
  · exact n10874_0_0j3
  · exact n10874_0_0j4
  · exact n10874_0_0j5
  · exact n10874_0_0j6
  · exact n10874_0_0j7
  · exact n10874_0_0j8
  · exact n10874_0_0j9
  · exact n10874_0_0j10
private theorem n10875_0_0j0 : SpanFeatureComponent (atomOwner ⟨10875,by decide⟩) 138 (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) (⟨61083487,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10875_0_0v (by simp) n10875_0_0t0
private theorem n10875_0_0j1 : SpanFeatureComponent (atomOwner ⟨10875,by decide⟩) 138 (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) (⟨61083487,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10875_0_0v (by simp) n10875_0_0t1
private theorem n10875_0_0j2 : SpanFeatureComponent (atomOwner ⟨10875,by decide⟩) 138 (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) (⟨61083487,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10875_0_0v (by simp) n10875_0_0t2
private theorem n10875_0_0j3 : SpanFeatureComponent (atomOwner ⟨10875,by decide⟩) 138 (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) (⟨61083487,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10875_0_0v (by simp) n10875_0_0t3
private theorem n10875_0_0j5 : SpanFeatureComponent (atomOwner ⟨10875,by decide⟩) 138 (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) (⟨61083487,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10875_0_0v (by simp) n10875_0_0t5
private theorem n10875_0_0j6 : SpanFeatureComponent (atomOwner ⟨10875,by decide⟩) 138 (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) (⟨61083487,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10875_0_0v (fun _ => activeSpan138) n10875_0_0t6
private theorem n10875_0_0j7 : SpanFeatureComponent (atomOwner ⟨10875,by decide⟩) 138 (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) (⟨61083487,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10875_0_0v (by simp) n10875_0_0t7
private theorem n10875_0_0j8 : SpanFeatureComponent (atomOwner ⟨10875,by decide⟩) 138 (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) (⟨61083487,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10875_0_0v (by simp) n10875_0_0t8
private theorem n10875_0_0j9 : SpanFeatureComponent (atomOwner ⟨10875,by decide⟩) 138 (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) (⟨61083487,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10875_0_0v (by simp) n10875_0_0t9
private theorem n10875_0_0j4 : SpanFeatureComponent (atomOwner ⟨10875,by decide⟩) 138 (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) (⟨61083487,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10875_valid endpointValue10876_valid endpointPass10875_4
private theorem n10875_0_0j10 : SpanFeatureComponent (atomOwner ⟨10875,by decide⟩) 138 (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) (⟨61083487,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10875_valid endpointValue10876_valid endpointPass10875_10
theorem atomReplay10875 : Numerics.SpanFeatureBounds (atomOwner ⟨10875,by decide⟩) (atomSpan ⟨10875,by decide⟩) (atomLeft ⟨10875,by decide⟩) (atomRight ⟨10875,by decide⟩) := by
  have hs : atomSpan ⟨10875,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10875,by decide⟩ = (⟨1158314379,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10875,by decide⟩ = (⟨61083487,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10875_0_0j0
  · exact n10875_0_0j1
  · exact n10875_0_0j2
  · exact n10875_0_0j3
  · exact n10875_0_0j4
  · exact n10875_0_0j5
  · exact n10875_0_0j6
  · exact n10875_0_0j7
  · exact n10875_0_0j8
  · exact n10875_0_0j9
  · exact n10875_0_0j10
private theorem n10876_0_0j0 : SpanFeatureComponent (atomOwner ⟨10876,by decide⟩) 138 (⟨61083487,88473600,by decide,by decide⟩ : ℚ) (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10876_0_0v (by simp) n10876_0_0t0
private theorem n10876_0_0j1 : SpanFeatureComponent (atomOwner ⟨10876,by decide⟩) 138 (⟨61083487,88473600,by decide,by decide⟩ : ℚ) (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10876_0_0v (by simp) n10876_0_0t1
private theorem n10876_0_0j2 : SpanFeatureComponent (atomOwner ⟨10876,by decide⟩) 138 (⟨61083487,88473600,by decide,by decide⟩ : ℚ) (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10876_0_0v (by simp) n10876_0_0t2
private theorem n10876_0_0j3 : SpanFeatureComponent (atomOwner ⟨10876,by decide⟩) 138 (⟨61083487,88473600,by decide,by decide⟩ : ℚ) (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10876_0_0v (by simp) n10876_0_0t3
private theorem n10876_0_0j5 : SpanFeatureComponent (atomOwner ⟨10876,by decide⟩) 138 (⟨61083487,88473600,by decide,by decide⟩ : ℚ) (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10876_0_0v (by simp) n10876_0_0t5
private theorem n10876_0_0j6 : SpanFeatureComponent (atomOwner ⟨10876,by decide⟩) 138 (⟨61083487,88473600,by decide,by decide⟩ : ℚ) (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10876_0_0v (fun _ => activeSpan138) n10876_0_0t6
private theorem n10876_0_0j7 : SpanFeatureComponent (atomOwner ⟨10876,by decide⟩) 138 (⟨61083487,88473600,by decide,by decide⟩ : ℚ) (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10876_0_0v (by simp) n10876_0_0t7
private theorem n10876_0_0j8 : SpanFeatureComponent (atomOwner ⟨10876,by decide⟩) 138 (⟨61083487,88473600,by decide,by decide⟩ : ℚ) (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10876_0_0v (by simp) n10876_0_0t8
private theorem n10876_0_0j9 : SpanFeatureComponent (atomOwner ⟨10876,by decide⟩) 138 (⟨61083487,88473600,by decide,by decide⟩ : ℚ) (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10876_0_0v (by simp) n10876_0_0t9
private theorem n10876_0_0j4 : SpanFeatureComponent (atomOwner ⟨10876,by decide⟩) 138 (⟨61083487,88473600,by decide,by decide⟩ : ℚ) (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10876_valid endpointValue10877_valid endpointPass10876_4
private theorem n10876_0_0j10 : SpanFeatureComponent (atomOwner ⟨10876,by decide⟩) 138 (⟨61083487,88473600,by decide,by decide⟩ : ℚ) (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10876_valid endpointValue10877_valid endpointPass10876_10
theorem atomReplay10876 : Numerics.SpanFeatureBounds (atomOwner ⟨10876,by decide⟩) (atomSpan ⟨10876,by decide⟩) (atomLeft ⟨10876,by decide⟩) (atomRight ⟨10876,by decide⟩) := by
  have hs : atomSpan ⟨10876,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10876,by decide⟩ = (⟨61083487,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10876,by decide⟩ = (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10876_0_0j0
  · exact n10876_0_0j1
  · exact n10876_0_0j2
  · exact n10876_0_0j3
  · exact n10876_0_0j4
  · exact n10876_0_0j5
  · exact n10876_0_0j6
  · exact n10876_0_0j7
  · exact n10876_0_0j8
  · exact n10876_0_0j9
  · exact n10876_0_0j10
private theorem n10877_0_0j0 : SpanFeatureComponent (atomOwner ⟨10877,by decide⟩) 138 (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) (⟨144792889,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10877_0_0v (by simp) n10877_0_0t0
private theorem n10877_0_0j1 : SpanFeatureComponent (atomOwner ⟨10877,by decide⟩) 138 (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) (⟨144792889,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10877_0_0v (by simp) n10877_0_0t1
private theorem n10877_0_0j2 : SpanFeatureComponent (atomOwner ⟨10877,by decide⟩) 138 (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) (⟨144792889,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10877_0_0v (by simp) n10877_0_0t2
private theorem n10877_0_0j3 : SpanFeatureComponent (atomOwner ⟨10877,by decide⟩) 138 (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) (⟨144792889,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10877_0_0v (by simp) n10877_0_0t3
private theorem n10877_0_0j5 : SpanFeatureComponent (atomOwner ⟨10877,by decide⟩) 138 (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) (⟨144792889,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10877_0_0v (by simp) n10877_0_0t5
private theorem n10877_0_0j6 : SpanFeatureComponent (atomOwner ⟨10877,by decide⟩) 138 (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) (⟨144792889,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10877_0_0v (fun _ => activeSpan138) n10877_0_0t6
private theorem n10877_0_0j7 : SpanFeatureComponent (atomOwner ⟨10877,by decide⟩) 138 (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) (⟨144792889,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10877_0_0v (by simp) n10877_0_0t7
private theorem n10877_0_0j8 : SpanFeatureComponent (atomOwner ⟨10877,by decide⟩) 138 (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) (⟨144792889,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10877_0_0v (by simp) n10877_0_0t8
private theorem n10877_0_0j9 : SpanFeatureComponent (atomOwner ⟨10877,by decide⟩) 138 (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) (⟨144792889,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10877_0_0v (by simp) n10877_0_0t9
private theorem n10877_0_0j4 : SpanFeatureComponent (atomOwner ⟨10877,by decide⟩) 138 (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) (⟨144792889,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10877_valid endpointValue10878_valid endpointPass10877_4
private theorem n10877_0_0j10 : SpanFeatureComponent (atomOwner ⟨10877,by decide⟩) 138 (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) (⟨144792889,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10877_valid endpointValue10878_valid endpointPass10877_10
theorem atomReplay10877 : Numerics.SpanFeatureBounds (atomOwner ⟨10877,by decide⟩) (atomSpan ⟨10877,by decide⟩) (atomLeft ⟨10877,by decide⟩) (atomRight ⟨10877,by decide⟩) := by
  have hs : atomSpan ⟨10877,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10877,by decide⟩ = (⟨31275003943,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10877,by decide⟩ = (⟨144792889,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10877_0_0j0
  · exact n10877_0_0j1
  · exact n10877_0_0j2
  · exact n10877_0_0j3
  · exact n10877_0_0j4
  · exact n10877_0_0j5
  · exact n10877_0_0j6
  · exact n10877_0_0j7
  · exact n10877_0_0j8
  · exact n10877_0_0j9
  · exact n10877_0_0j10
private theorem n10878_0_0j0 : SpanFeatureComponent (atomOwner ⟨10878,by decide⟩) 138 (⟨144792889,209715200,by decide,by decide⟩ : ℚ) (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10878_0_0v (by simp) n10878_0_0t0
private theorem n10878_0_0j1 : SpanFeatureComponent (atomOwner ⟨10878,by decide⟩) 138 (⟨144792889,209715200,by decide,by decide⟩ : ℚ) (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10878_0_0v (by simp) n10878_0_0t1
private theorem n10878_0_0j2 : SpanFeatureComponent (atomOwner ⟨10878,by decide⟩) 138 (⟨144792889,209715200,by decide,by decide⟩ : ℚ) (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10878_0_0v (by simp) n10878_0_0t2
private theorem n10878_0_0j3 : SpanFeatureComponent (atomOwner ⟨10878,by decide⟩) 138 (⟨144792889,209715200,by decide,by decide⟩ : ℚ) (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10878_0_0v (by simp) n10878_0_0t3
private theorem n10878_0_0j5 : SpanFeatureComponent (atomOwner ⟨10878,by decide⟩) 138 (⟨144792889,209715200,by decide,by decide⟩ : ℚ) (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10878_0_0v (by simp) n10878_0_0t5
private theorem n10878_0_0j6 : SpanFeatureComponent (atomOwner ⟨10878,by decide⟩) 138 (⟨144792889,209715200,by decide,by decide⟩ : ℚ) (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10878_0_0v (fun _ => activeSpan138) n10878_0_0t6
private theorem n10878_0_0j7 : SpanFeatureComponent (atomOwner ⟨10878,by decide⟩) 138 (⟨144792889,209715200,by decide,by decide⟩ : ℚ) (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10878_0_0v (by simp) n10878_0_0t7
private theorem n10878_0_0j8 : SpanFeatureComponent (atomOwner ⟨10878,by decide⟩) 138 (⟨144792889,209715200,by decide,by decide⟩ : ℚ) (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10878_0_0v (by simp) n10878_0_0t8
private theorem n10878_0_0j9 : SpanFeatureComponent (atomOwner ⟨10878,by decide⟩) 138 (⟨144792889,209715200,by decide,by decide⟩ : ℚ) (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10878_0_0v (by simp) n10878_0_0t9
private theorem n10878_0_0j4 : SpanFeatureComponent (atomOwner ⟨10878,by decide⟩) 138 (⟨144792889,209715200,by decide,by decide⟩ : ℚ) (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10878_valid endpointValue10879_valid endpointPass10878_4
private theorem n10878_0_0j10 : SpanFeatureComponent (atomOwner ⟨10878,by decide⟩) 138 (⟨144792889,209715200,by decide,by decide⟩ : ℚ) (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10878_valid endpointValue10879_valid endpointPass10878_10
theorem atomReplay10878 : Numerics.SpanFeatureBounds (atomOwner ⟨10878,by decide⟩) (atomSpan ⟨10878,by decide⟩) (atomLeft ⟨10878,by decide⟩) (atomRight ⟨10878,by decide⟩) := by
  have hs : atomSpan ⟨10878,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10878,by decide⟩ = (⟨144792889,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10878,by decide⟩ = (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10878_0_0j0
  · exact n10878_0_0j1
  · exact n10878_0_0j2
  · exact n10878_0_0j3
  · exact n10878_0_0j4
  · exact n10878_0_0j5
  · exact n10878_0_0j6
  · exact n10878_0_0j7
  · exact n10878_0_0j8
  · exact n10878_0_0j9
  · exact n10878_0_0j10
private theorem n10879_0_0j0 : SpanFeatureComponent (atomOwner ⟨10879,by decide⟩) 138 (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) (⟨488684197,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10879_0_0v (by simp) n10879_0_0t0
private theorem n10879_0_0j1 : SpanFeatureComponent (atomOwner ⟨10879,by decide⟩) 138 (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) (⟨488684197,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10879_0_0v (by simp) n10879_0_0t1
private theorem n10879_0_0j2 : SpanFeatureComponent (atomOwner ⟨10879,by decide⟩) 138 (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) (⟨488684197,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10879_0_0v (by simp) n10879_0_0t2
private theorem n10879_0_0j3 : SpanFeatureComponent (atomOwner ⟨10879,by decide⟩) 138 (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) (⟨488684197,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10879_0_0v (by simp) n10879_0_0t3
private theorem n10879_0_0j5 : SpanFeatureComponent (atomOwner ⟨10879,by decide⟩) 138 (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) (⟨488684197,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10879_0_0v (by simp) n10879_0_0t5
private theorem n10879_0_0j6 : SpanFeatureComponent (atomOwner ⟨10879,by decide⟩) 138 (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) (⟨488684197,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10879_0_0v (fun _ => activeSpan138) n10879_0_0t6
private theorem n10879_0_0j7 : SpanFeatureComponent (atomOwner ⟨10879,by decide⟩) 138 (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) (⟨488684197,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10879_0_0v (by simp) n10879_0_0t7
private theorem n10879_0_0j8 : SpanFeatureComponent (atomOwner ⟨10879,by decide⟩) 138 (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) (⟨488684197,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10879_0_0v (by simp) n10879_0_0t8
private theorem n10879_0_0j9 : SpanFeatureComponent (atomOwner ⟨10879,by decide⟩) 138 (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) (⟨488684197,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10879_0_0v (by simp) n10879_0_0t9
private theorem n10879_0_0j4 : SpanFeatureComponent (atomOwner ⟨10879,by decide⟩) 138 (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) (⟨488684197,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10879_valid endpointValue10880_valid endpointPass10879_4
private theorem n10879_0_0j10 : SpanFeatureComponent (atomOwner ⟨10879,by decide⟩) 138 (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) (⟨488684197,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10879_valid endpointValue10880_valid endpointPass10879_10
theorem atomReplay10879 : Numerics.SpanFeatureBounds (atomOwner ⟨10879,by decide⟩) (atomSpan ⟨10879,by decide⟩) (atomLeft ⟨10879,by decide⟩) (atomRight ⟨10879,by decide⟩) := by
  have hs : atomSpan ⟨10879,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10879,by decide⟩ = (⟨31275525581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10879,by decide⟩ = (⟨488684197,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10879_0_0j0
  · exact n10879_0_0j1
  · exact n10879_0_0j2
  · exact n10879_0_0j3
  · exact n10879_0_0j4
  · exact n10879_0_0j5
  · exact n10879_0_0j6
  · exact n10879_0_0j7
  · exact n10879_0_0j8
  · exact n10879_0_0j9
  · exact n10879_0_0j10

theorem replayPart339 : CoversIndices AtomReplayed 10848 10880 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10848 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10848
  · intro h
    exact atomReplay10849
  · intro h
    exact atomReplay10850
  · intro h
    exact atomReplay10851
  · intro h
    exact atomReplay10852
  · intro h
    exact atomReplay10853
  · intro h
    exact atomReplay10854
  · intro h
    exact atomReplay10855
  · intro h
    exact atomReplay10856
  · intro h
    exact atomReplay10857
  · intro h
    exact atomReplay10858
  · intro h
    exact atomReplay10859
  · intro h
    exact atomReplay10860
  · intro h
    exact atomReplay10861
  · intro h
    exact atomReplay10862
  · intro h
    exact atomReplay10863
  · intro h
    exact atomReplay10864
  · intro h
    exact atomReplay10865
  · intro h
    exact atomReplay10866
  · intro h
    exact atomReplay10867
  · intro h
    exact atomReplay10868
  · intro h
    exact atomReplay10869
  · intro h
    exact atomReplay10870
  · intro h
    exact atomReplay10871
  · intro h
    exact atomReplay10872
  · intro h
    exact atomReplay10873
  · intro h
    exact atomReplay10874
  · intro h
    exact atomReplay10875
  · intro h
    exact atomReplay10876
  · intro h
    exact atomReplay10877
  · intro h
    exact atomReplay10878
  · intro h
    exact atomReplay10879
end Frankl.CertificateFeature
