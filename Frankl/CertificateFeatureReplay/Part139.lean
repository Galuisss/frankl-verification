import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part139
import Frankl.CertificateFeatureReplay.Part137
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4448_0_0j0 : SpanFeatureComponent (atomOwner ⟨4448,by decide⟩) 127 (⟨144112361,226492416,by decide,by decide⟩ : ℚ) (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4448_0_0v (by simp) n4448_0_0t0
private theorem n4448_0_0j1 : SpanFeatureComponent (atomOwner ⟨4448,by decide⟩) 127 (⟨144112361,226492416,by decide,by decide⟩ : ℚ) (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4448_0_0v (by simp) n4448_0_0t1
private theorem n4448_0_0j2 : SpanFeatureComponent (atomOwner ⟨4448,by decide⟩) 127 (⟨144112361,226492416,by decide,by decide⟩ : ℚ) (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4448_0_0v (by simp) n4448_0_0t2
private theorem n4448_0_0j3 : SpanFeatureComponent (atomOwner ⟨4448,by decide⟩) 127 (⟨144112361,226492416,by decide,by decide⟩ : ℚ) (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4448_0_0v (by simp) n4448_0_0t3
private theorem n4448_0_0j5 : SpanFeatureComponent (atomOwner ⟨4448,by decide⟩) 127 (⟨144112361,226492416,by decide,by decide⟩ : ℚ) (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4448_0_0v (by simp) n4448_0_0t5
private theorem n4448_0_0j6 : SpanFeatureComponent (atomOwner ⟨4448,by decide⟩) 127 (⟨144112361,226492416,by decide,by decide⟩ : ℚ) (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4448_0_0v (fun _ => activeSpan127) n4448_0_0t6
private theorem n4448_0_0j7 : SpanFeatureComponent (atomOwner ⟨4448,by decide⟩) 127 (⟨144112361,226492416,by decide,by decide⟩ : ℚ) (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4448_0_0v (by simp) n4448_0_0t7
private theorem n4448_0_0j8 : SpanFeatureComponent (atomOwner ⟨4448,by decide⟩) 127 (⟨144112361,226492416,by decide,by decide⟩ : ℚ) (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4448_0_0v (by simp) n4448_0_0t8
private theorem n4448_0_0j9 : SpanFeatureComponent (atomOwner ⟨4448,by decide⟩) 127 (⟨144112361,226492416,by decide,by decide⟩ : ℚ) (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4448_0_0v (by simp) n4448_0_0t9
private theorem n4448_0_0j4 : SpanFeatureComponent (atomOwner ⟨4448,by decide⟩) 127 (⟨144112361,226492416,by decide,by decide⟩ : ℚ) (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4448_valid endpointValue4449_valid endpointPass4448_4
private theorem n4448_0_0j10 : SpanFeatureComponent (atomOwner ⟨4448,by decide⟩) 127 (⟨144112361,226492416,by decide,by decide⟩ : ℚ) (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4448_valid endpointValue4449_valid endpointPass4448_10
theorem atomReplay4448 : Numerics.SpanFeatureBounds (atomOwner ⟨4448,by decide⟩) (atomSpan ⟨4448,by decide⟩) (atomLeft ⟨4448,by decide⟩) (atomRight ⟨4448,by decide⟩) := by
  have hs : atomSpan ⟨4448,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4448,by decide⟩ = (⟨144112361,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4448,by decide⟩ = (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4448_0_0j0
  · exact n4448_0_0j1
  · exact n4448_0_0j2
  · exact n4448_0_0j3
  · exact n4448_0_0j4
  · exact n4448_0_0j5
  · exact n4448_0_0j6
  · exact n4448_0_0j7
  · exact n4448_0_0j8
  · exact n4448_0_0j9
  · exact n4448_0_0j10
private theorem n4449_0_0j0 : SpanFeatureComponent (atomOwner ⟨4449,by decide⟩) 127 (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) (⟨859,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4449_0_0v (by simp) n4449_0_0t0
private theorem n4449_0_0j1 : SpanFeatureComponent (atomOwner ⟨4449,by decide⟩) 127 (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) (⟨859,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4449_0_0v (by simp) n4449_0_0t1
private theorem n4449_0_0j2 : SpanFeatureComponent (atomOwner ⟨4449,by decide⟩) 127 (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) (⟨859,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4449_0_0v (by simp) n4449_0_0t2
private theorem n4449_0_0j3 : SpanFeatureComponent (atomOwner ⟨4449,by decide⟩) 127 (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) (⟨859,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4449_0_0v (by simp) n4449_0_0t3
private theorem n4449_0_0j5 : SpanFeatureComponent (atomOwner ⟨4449,by decide⟩) 127 (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) (⟨859,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4449_0_0v (by simp) n4449_0_0t5
private theorem n4449_0_0j6 : SpanFeatureComponent (atomOwner ⟨4449,by decide⟩) 127 (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) (⟨859,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4449_0_0v (fun _ => activeSpan127) n4449_0_0t6
private theorem n4449_0_0j7 : SpanFeatureComponent (atomOwner ⟨4449,by decide⟩) 127 (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) (⟨859,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4449_0_0v (by simp) n4449_0_0t7
private theorem n4449_0_0j8 : SpanFeatureComponent (atomOwner ⟨4449,by decide⟩) 127 (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) (⟨859,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4449_0_0v (by simp) n4449_0_0t8
private theorem n4449_0_0j9 : SpanFeatureComponent (atomOwner ⟨4449,by decide⟩) 127 (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) (⟨859,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4449_0_0v (by simp) n4449_0_0t9
private theorem n4449_0_0j4 : SpanFeatureComponent (atomOwner ⟨4449,by decide⟩) 127 (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) (⟨859,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4449_valid endpointValue4450_valid endpointPass4449_4
private theorem n4449_0_0j10 : SpanFeatureComponent (atomOwner ⟨4449,by decide⟩) 127 (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) (⟨859,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4449_valid endpointValue4450_valid endpointPass4449_10
theorem atomReplay4449 : Numerics.SpanFeatureBounds (atomOwner ⟨4449,by decide⟩) (atomSpan ⟨4449,by decide⟩) (atomLeft ⟨4449,by decide⟩) (atomRight ⟨4449,by decide⟩) := by
  have hs : atomSpan ⟨4449,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4449,by decide⟩ = (⟨1067513491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4449,by decide⟩ = (⟨859,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4449_0_0j0
  · exact n4449_0_0j1
  · exact n4449_0_0j2
  · exact n4449_0_0j3
  · exact n4449_0_0j4
  · exact n4449_0_0j5
  · exact n4449_0_0j6
  · exact n4449_0_0j7
  · exact n4449_0_0j8
  · exact n4449_0_0j9
  · exact n4449_0_0j10
private theorem n4450_0_0j0 : SpanFeatureComponent (atomOwner ⟨4450,by decide⟩) 127 (⟨859,1350,by decide,by decide⟩ : ℚ) (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4450_0_0v (by simp) n4450_0_0t0
private theorem n4450_0_0j1 : SpanFeatureComponent (atomOwner ⟨4450,by decide⟩) 127 (⟨859,1350,by decide,by decide⟩ : ℚ) (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4450_0_0v (by simp) n4450_0_0t1
private theorem n4450_0_0j2 : SpanFeatureComponent (atomOwner ⟨4450,by decide⟩) 127 (⟨859,1350,by decide,by decide⟩ : ℚ) (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4450_0_0v (by simp) n4450_0_0t2
private theorem n4450_0_0j3 : SpanFeatureComponent (atomOwner ⟨4450,by decide⟩) 127 (⟨859,1350,by decide,by decide⟩ : ℚ) (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4450_0_0v (by simp) n4450_0_0t3
private theorem n4450_0_0j5 : SpanFeatureComponent (atomOwner ⟨4450,by decide⟩) 127 (⟨859,1350,by decide,by decide⟩ : ℚ) (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4450_0_0v (by simp) n4450_0_0t5
private theorem n4450_0_0j6 : SpanFeatureComponent (atomOwner ⟨4450,by decide⟩) 127 (⟨859,1350,by decide,by decide⟩ : ℚ) (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4450_0_0v (fun _ => activeSpan127) n4450_0_0t6
private theorem n4450_0_0j7 : SpanFeatureComponent (atomOwner ⟨4450,by decide⟩) 127 (⟨859,1350,by decide,by decide⟩ : ℚ) (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4450_0_0v (by simp) n4450_0_0t7
private theorem n4450_0_0j8 : SpanFeatureComponent (atomOwner ⟨4450,by decide⟩) 127 (⟨859,1350,by decide,by decide⟩ : ℚ) (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4450_0_0v (by simp) n4450_0_0t8
private theorem n4450_0_0j9 : SpanFeatureComponent (atomOwner ⟨4450,by decide⟩) 127 (⟨859,1350,by decide,by decide⟩ : ℚ) (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4450_0_0v (by simp) n4450_0_0t9
private theorem n4450_0_0j4 : SpanFeatureComponent (atomOwner ⟨4450,by decide⟩) 127 (⟨859,1350,by decide,by decide⟩ : ℚ) (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4450_valid endpointValue4451_valid endpointPass4450_4
private theorem n4450_0_0j10 : SpanFeatureComponent (atomOwner ⟨4450,by decide⟩) 127 (⟨859,1350,by decide,by decide⟩ : ℚ) (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4450_valid endpointValue4451_valid endpointPass4450_10
theorem atomReplay4450 : Numerics.SpanFeatureBounds (atomOwner ⟨4450,by decide⟩) (atomSpan ⟨4450,by decide⟩) (atomLeft ⟨4450,by decide⟩) (atomRight ⟨4450,by decide⟩) := by
  have hs : atomSpan ⟨4450,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4450,by decide⟩ = (⟨859,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4450,by decide⟩ = (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4450_0_0j0
  · exact n4450_0_0j1
  · exact n4450_0_0j2
  · exact n4450_0_0j3
  · exact n4450_0_0j4
  · exact n4450_0_0j5
  · exact n4450_0_0j6
  · exact n4450_0_0j7
  · exact n4450_0_0j8
  · exact n4450_0_0j9
  · exact n4450_0_0j10
private theorem n4451_0_0j0 : SpanFeatureComponent (atomOwner ⟨4451,by decide⟩) 127 (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) (⟨133444653,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4451_0_0v (by simp) n4451_0_0t0
private theorem n4451_0_0j1 : SpanFeatureComponent (atomOwner ⟨4451,by decide⟩) 127 (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) (⟨133444653,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4451_0_0v (by simp) n4451_0_0t1
private theorem n4451_0_0j2 : SpanFeatureComponent (atomOwner ⟨4451,by decide⟩) 127 (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) (⟨133444653,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4451_0_0v (by simp) n4451_0_0t2
private theorem n4451_0_0j3 : SpanFeatureComponent (atomOwner ⟨4451,by decide⟩) 127 (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) (⟨133444653,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4451_0_0v (by simp) n4451_0_0t3
private theorem n4451_0_0j5 : SpanFeatureComponent (atomOwner ⟨4451,by decide⟩) 127 (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) (⟨133444653,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4451_0_0v (by simp) n4451_0_0t5
private theorem n4451_0_0j6 : SpanFeatureComponent (atomOwner ⟨4451,by decide⟩) 127 (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) (⟨133444653,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4451_0_0v (fun _ => activeSpan127) n4451_0_0t6
private theorem n4451_0_0j7 : SpanFeatureComponent (atomOwner ⟨4451,by decide⟩) 127 (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) (⟨133444653,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4451_0_0v (by simp) n4451_0_0t7
private theorem n4451_0_0j8 : SpanFeatureComponent (atomOwner ⟨4451,by decide⟩) 127 (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) (⟨133444653,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4451_0_0v (by simp) n4451_0_0t8
private theorem n4451_0_0j9 : SpanFeatureComponent (atomOwner ⟨4451,by decide⟩) 127 (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) (⟨133444653,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4451_0_0v (by simp) n4451_0_0t9
private theorem n4451_0_0j4 : SpanFeatureComponent (atomOwner ⟨4451,by decide⟩) 127 (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) (⟨133444653,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4451_valid endpointValue4452_valid endpointPass4451_4
private theorem n4451_0_0j10 : SpanFeatureComponent (atomOwner ⟨4451,by decide⟩) 127 (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) (⟨133444653,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4451_valid endpointValue4452_valid endpointPass4451_10
theorem atomReplay4451 : Numerics.SpanFeatureBounds (atomOwner ⟨4451,by decide⟩) (atomSpan ⟨4451,by decide⟩) (atomLeft ⟨4451,by decide⟩) (atomRight ⟨4451,by decide⟩) := by
  have hs : atomSpan ⟨4451,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4451,by decide⟩ = (⟨28823650687,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4451,by decide⟩ = (⟨133444653,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4451_0_0j0
  · exact n4451_0_0j1
  · exact n4451_0_0j2
  · exact n4451_0_0j3
  · exact n4451_0_0j4
  · exact n4451_0_0j5
  · exact n4451_0_0j6
  · exact n4451_0_0j7
  · exact n4451_0_0j8
  · exact n4451_0_0j9
  · exact n4451_0_0j10
private theorem n4452_0_0j0 : SpanFeatureComponent (atomOwner ⟨4452,by decide⟩) 127 (⟨133444653,209715200,by decide,by decide⟩ : ℚ) (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4452_0_0v (by simp) n4452_0_0t0
private theorem n4452_0_0j1 : SpanFeatureComponent (atomOwner ⟨4452,by decide⟩) 127 (⟨133444653,209715200,by decide,by decide⟩ : ℚ) (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4452_0_0v (by simp) n4452_0_0t1
private theorem n4452_0_0j2 : SpanFeatureComponent (atomOwner ⟨4452,by decide⟩) 127 (⟨133444653,209715200,by decide,by decide⟩ : ℚ) (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4452_0_0v (by simp) n4452_0_0t2
private theorem n4452_0_0j3 : SpanFeatureComponent (atomOwner ⟨4452,by decide⟩) 127 (⟨133444653,209715200,by decide,by decide⟩ : ℚ) (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4452_0_0v (by simp) n4452_0_0t3
private theorem n4452_0_0j5 : SpanFeatureComponent (atomOwner ⟨4452,by decide⟩) 127 (⟨133444653,209715200,by decide,by decide⟩ : ℚ) (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4452_0_0v (by simp) n4452_0_0t5
private theorem n4452_0_0j6 : SpanFeatureComponent (atomOwner ⟨4452,by decide⟩) 127 (⟨133444653,209715200,by decide,by decide⟩ : ℚ) (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4452_0_0v (fun _ => activeSpan127) n4452_0_0t6
private theorem n4452_0_0j7 : SpanFeatureComponent (atomOwner ⟨4452,by decide⟩) 127 (⟨133444653,209715200,by decide,by decide⟩ : ℚ) (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4452_0_0v (by simp) n4452_0_0t7
private theorem n4452_0_0j8 : SpanFeatureComponent (atomOwner ⟨4452,by decide⟩) 127 (⟨133444653,209715200,by decide,by decide⟩ : ℚ) (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4452_0_0v (by simp) n4452_0_0t8
private theorem n4452_0_0j9 : SpanFeatureComponent (atomOwner ⟨4452,by decide⟩) 127 (⟨133444653,209715200,by decide,by decide⟩ : ℚ) (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4452_0_0v (by simp) n4452_0_0t9
private theorem n4452_0_0j4 : SpanFeatureComponent (atomOwner ⟨4452,by decide⟩) 127 (⟨133444653,209715200,by decide,by decide⟩ : ℚ) (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4452_valid endpointValue4453_valid endpointPass4452_4
private theorem n4452_0_0j10 : SpanFeatureComponent (atomOwner ⟨4452,by decide⟩) 127 (⟨133444653,209715200,by decide,by decide⟩ : ℚ) (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4452_valid endpointValue4453_valid endpointPass4452_10
theorem atomReplay4452 : Numerics.SpanFeatureBounds (atomOwner ⟨4452,by decide⟩) (atomSpan ⟨4452,by decide⟩) (atomLeft ⟨4452,by decide⟩) (atomRight ⟨4452,by decide⟩) := by
  have hs : atomSpan ⟨4452,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4452,by decide⟩ = (⟨133444653,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4452,by decide⟩ = (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4452_0_0j0
  · exact n4452_0_0j1
  · exact n4452_0_0j2
  · exact n4452_0_0j3
  · exact n4452_0_0j4
  · exact n4452_0_0j5
  · exact n4452_0_0j6
  · exact n4452_0_0j7
  · exact n4452_0_0j8
  · exact n4452_0_0j9
  · exact n4452_0_0j10
private theorem n4453_0_0j0 : SpanFeatureComponent (atomOwner ⟨4453,by decide⟩) 127 (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) (⟨450388063,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4453_0_0v (by simp) n4453_0_0t0
private theorem n4453_0_0j1 : SpanFeatureComponent (atomOwner ⟨4453,by decide⟩) 127 (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) (⟨450388063,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4453_0_0v (by simp) n4453_0_0t1
private theorem n4453_0_0j2 : SpanFeatureComponent (atomOwner ⟨4453,by decide⟩) 127 (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) (⟨450388063,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4453_0_0v (by simp) n4453_0_0t2
private theorem n4453_0_0j3 : SpanFeatureComponent (atomOwner ⟨4453,by decide⟩) 127 (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) (⟨450388063,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4453_0_0v (by simp) n4453_0_0t3
private theorem n4453_0_0j5 : SpanFeatureComponent (atomOwner ⟨4453,by decide⟩) 127 (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) (⟨450388063,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4453_0_0v (by simp) n4453_0_0t5
private theorem n4453_0_0j6 : SpanFeatureComponent (atomOwner ⟨4453,by decide⟩) 127 (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) (⟨450388063,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4453_0_0v (fun _ => activeSpan127) n4453_0_0t6
private theorem n4453_0_0j7 : SpanFeatureComponent (atomOwner ⟨4453,by decide⟩) 127 (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) (⟨450388063,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4453_0_0v (by simp) n4453_0_0t7
private theorem n4453_0_0j8 : SpanFeatureComponent (atomOwner ⟨4453,by decide⟩) 127 (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) (⟨450388063,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4453_0_0v (by simp) n4453_0_0t8
private theorem n4453_0_0j9 : SpanFeatureComponent (atomOwner ⟨4453,by decide⟩) 127 (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) (⟨450388063,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4453_0_0v (by simp) n4453_0_0t9
private theorem n4453_0_0j4 : SpanFeatureComponent (atomOwner ⟨4453,by decide⟩) 127 (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) (⟨450388063,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4453_valid endpointValue4454_valid endpointPass4453_4
private theorem n4453_0_0j10 : SpanFeatureComponent (atomOwner ⟨4453,by decide⟩) 127 (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) (⟨450388063,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4453_valid endpointValue4454_valid endpointPass4453_10
theorem atomReplay4453 : Numerics.SpanFeatureBounds (atomOwner ⟨4453,by decide⟩) (atomSpan ⟨4453,by decide⟩) (atomLeft ⟨4453,by decide⟩) (atomRight ⟨4453,by decide⟩) := by
  have hs : atomSpan ⟨4453,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4453,by decide⟩ = (⟨5764888033,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4453,by decide⟩ = (⟨450388063,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4453_0_0j0
  · exact n4453_0_0j1
  · exact n4453_0_0j2
  · exact n4453_0_0j3
  · exact n4453_0_0j4
  · exact n4453_0_0j5
  · exact n4453_0_0j6
  · exact n4453_0_0j7
  · exact n4453_0_0j8
  · exact n4453_0_0j9
  · exact n4453_0_0j10
private theorem n4454_0_0j0 : SpanFeatureComponent (atomOwner ⟨4454,by decide⟩) 127 (⟨450388063,707788800,by decide,by decide⟩ : ℚ) (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4454_0_0v (by simp) n4454_0_0t0
private theorem n4454_0_0j1 : SpanFeatureComponent (atomOwner ⟨4454,by decide⟩) 127 (⟨450388063,707788800,by decide,by decide⟩ : ℚ) (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4454_0_0v (by simp) n4454_0_0t1
private theorem n4454_0_0j2 : SpanFeatureComponent (atomOwner ⟨4454,by decide⟩) 127 (⟨450388063,707788800,by decide,by decide⟩ : ℚ) (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4454_0_0v (by simp) n4454_0_0t2
private theorem n4454_0_0j3 : SpanFeatureComponent (atomOwner ⟨4454,by decide⟩) 127 (⟨450388063,707788800,by decide,by decide⟩ : ℚ) (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4454_0_0v (by simp) n4454_0_0t3
private theorem n4454_0_0j5 : SpanFeatureComponent (atomOwner ⟨4454,by decide⟩) 127 (⟨450388063,707788800,by decide,by decide⟩ : ℚ) (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4454_0_0v (by simp) n4454_0_0t5
private theorem n4454_0_0j6 : SpanFeatureComponent (atomOwner ⟨4454,by decide⟩) 127 (⟨450388063,707788800,by decide,by decide⟩ : ℚ) (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4454_0_0v (fun _ => activeSpan127) n4454_0_0t6
private theorem n4454_0_0j7 : SpanFeatureComponent (atomOwner ⟨4454,by decide⟩) 127 (⟨450388063,707788800,by decide,by decide⟩ : ℚ) (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4454_0_0v (by simp) n4454_0_0t7
private theorem n4454_0_0j8 : SpanFeatureComponent (atomOwner ⟨4454,by decide⟩) 127 (⟨450388063,707788800,by decide,by decide⟩ : ℚ) (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4454_0_0v (by simp) n4454_0_0t8
private theorem n4454_0_0j9 : SpanFeatureComponent (atomOwner ⟨4454,by decide⟩) 127 (⟨450388063,707788800,by decide,by decide⟩ : ℚ) (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4454_0_0v (by simp) n4454_0_0t9
private theorem n4454_0_0j4 : SpanFeatureComponent (atomOwner ⟨4454,by decide⟩) 127 (⟨450388063,707788800,by decide,by decide⟩ : ℚ) (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4454_valid endpointValue4455_valid endpointPass4454_4
private theorem n4454_0_0j10 : SpanFeatureComponent (atomOwner ⟨4454,by decide⟩) 127 (⟨450388063,707788800,by decide,by decide⟩ : ℚ) (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4454_valid endpointValue4455_valid endpointPass4454_10
theorem atomReplay4454 : Numerics.SpanFeatureBounds (atomOwner ⟨4454,by decide⟩) (atomSpan ⟨4454,by decide⟩) (atomLeft ⟨4454,by decide⟩) (atomRight ⟨4454,by decide⟩) := by
  have hs : atomSpan ⟨4454,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4454,by decide⟩ = (⟨450388063,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4454,by decide⟩ = (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4454_0_0j0
  · exact n4454_0_0j1
  · exact n4454_0_0j2
  · exact n4454_0_0j3
  · exact n4454_0_0j4
  · exact n4454_0_0j5
  · exact n4454_0_0j6
  · exact n4454_0_0j7
  · exact n4454_0_0j8
  · exact n4454_0_0j9
  · exact n4454_0_0j10
private theorem n4455_0_0j0 : SpanFeatureComponent (atomOwner ⟨4455,by decide⟩) 127 (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4455_0_0v (by simp) n4455_0_0t0
private theorem n4455_0_0j1 : SpanFeatureComponent (atomOwner ⟨4455,by decide⟩) 127 (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4455_0_0v (by simp) n4455_0_0t1
private theorem n4455_0_0j2 : SpanFeatureComponent (atomOwner ⟨4455,by decide⟩) 127 (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4455_0_0v (by simp) n4455_0_0t2
private theorem n4455_0_0j3 : SpanFeatureComponent (atomOwner ⟨4455,by decide⟩) 127 (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4455_0_0v (by simp) n4455_0_0t3
private theorem n4455_0_0j5 : SpanFeatureComponent (atomOwner ⟨4455,by decide⟩) 127 (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4455_0_0v (by simp) n4455_0_0t5
private theorem n4455_0_0j6 : SpanFeatureComponent (atomOwner ⟨4455,by decide⟩) 127 (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4455_0_0v (fun _ => activeSpan127) n4455_0_0t6
private theorem n4455_0_0j7 : SpanFeatureComponent (atomOwner ⟨4455,by decide⟩) 127 (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4455_0_0v (by simp) n4455_0_0t7
private theorem n4455_0_0j8 : SpanFeatureComponent (atomOwner ⟨4455,by decide⟩) 127 (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4455_0_0v (by simp) n4455_0_0t8
private theorem n4455_0_0j9 : SpanFeatureComponent (atomOwner ⟨4455,by decide⟩) 127 (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4455_0_0v (by simp) n4455_0_0t9
private theorem n4455_0_0j4 : SpanFeatureComponent (atomOwner ⟨4455,by decide⟩) 127 (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4455_valid endpointValue4456_valid endpointPass4455_4
private theorem n4455_0_0j10 : SpanFeatureComponent (atomOwner ⟨4455,by decide⟩) 127 (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4455_valid endpointValue4456_valid endpointPass4455_10
theorem atomReplay4455 : Numerics.SpanFeatureBounds (atomOwner ⟨4455,by decide⟩) (atomSpan ⟨4455,by decide⟩) (atomLeft ⟨4455,by decide⟩) (atomRight ⟨4455,by decide⟩) := by
  have hs : atomSpan ⟨4455,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4455,by decide⟩ = (⟨1067601209,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4455,by decide⟩ = (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4455_0_0j0
  · exact n4455_0_0j1
  · exact n4455_0_0j2
  · exact n4455_0_0j3
  · exact n4455_0_0j4
  · exact n4455_0_0j5
  · exact n4455_0_0j6
  · exact n4455_0_0j7
  · exact n4455_0_0j8
  · exact n4455_0_0j9
  · exact n4455_0_0j10
private theorem n4456_0_0j0 : SpanFeatureComponent (atomOwner ⟨4456,by decide⟩) 127 (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4456_0_0v (by simp) n4456_0_0t0
private theorem n4456_0_0j1 : SpanFeatureComponent (atomOwner ⟨4456,by decide⟩) 127 (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4456_0_0v (by simp) n4456_0_0t1
private theorem n4456_0_0j2 : SpanFeatureComponent (atomOwner ⟨4456,by decide⟩) 127 (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4456_0_0v (by simp) n4456_0_0t2
private theorem n4456_0_0j3 : SpanFeatureComponent (atomOwner ⟨4456,by decide⟩) 127 (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4456_0_0v (by simp) n4456_0_0t3
private theorem n4456_0_0j5 : SpanFeatureComponent (atomOwner ⟨4456,by decide⟩) 127 (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4456_0_0v (by simp) n4456_0_0t5
private theorem n4456_0_0j6 : SpanFeatureComponent (atomOwner ⟨4456,by decide⟩) 127 (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4456_0_0v (fun _ => activeSpan127) n4456_0_0t6
private theorem n4456_0_0j7 : SpanFeatureComponent (atomOwner ⟨4456,by decide⟩) 127 (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4456_0_0v (by simp) n4456_0_0t7
private theorem n4456_0_0j8 : SpanFeatureComponent (atomOwner ⟨4456,by decide⟩) 127 (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4456_0_0v (by simp) n4456_0_0t8
private theorem n4456_0_0j9 : SpanFeatureComponent (atomOwner ⟨4456,by decide⟩) 127 (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4456_0_0v (by simp) n4456_0_0t9
private theorem n4456_0_0j4 : SpanFeatureComponent (atomOwner ⟨4456,by decide⟩) 127 (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4456_valid endpointValue4457_valid endpointPass4456_4
private theorem n4456_0_0j10 : SpanFeatureComponent (atomOwner ⟨4456,by decide⟩) 127 (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4456_valid endpointValue4457_valid endpointPass4456_10
theorem atomReplay4456 : Numerics.SpanFeatureBounds (atomOwner ⟨4456,by decide⟩) (atomSpan ⟨4456,by decide⟩) (atomLeft ⟨4456,by decide⟩) (atomRight ⟨4456,by decide⟩) := by
  have hs : atomSpan ⟨4456,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4456,by decide⟩ = (⟨3603203749,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4456,by decide⟩ = (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4456_0_0j0
  · exact n4456_0_0j1
  · exact n4456_0_0j2
  · exact n4456_0_0j3
  · exact n4456_0_0j4
  · exact n4456_0_0j5
  · exact n4456_0_0j6
  · exact n4456_0_0j7
  · exact n4456_0_0j8
  · exact n4456_0_0j9
  · exact n4456_0_0j10
private theorem n4457_0_0j0 : SpanFeatureComponent (atomOwner ⟨4457,by decide⟩) 127 (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) (⟨417049,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4457_0_0v (by simp) n4457_0_0t0
private theorem n4457_0_0j1 : SpanFeatureComponent (atomOwner ⟨4457,by decide⟩) 127 (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) (⟨417049,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4457_0_0v (by simp) n4457_0_0t1
private theorem n4457_0_0j2 : SpanFeatureComponent (atomOwner ⟨4457,by decide⟩) 127 (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) (⟨417049,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4457_0_0v (by simp) n4457_0_0t2
private theorem n4457_0_0j3 : SpanFeatureComponent (atomOwner ⟨4457,by decide⟩) 127 (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) (⟨417049,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4457_0_0v (by simp) n4457_0_0t3
private theorem n4457_0_0j5 : SpanFeatureComponent (atomOwner ⟨4457,by decide⟩) 127 (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) (⟨417049,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4457_0_0v (by simp) n4457_0_0t5
private theorem n4457_0_0j6 : SpanFeatureComponent (atomOwner ⟨4457,by decide⟩) 127 (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) (⟨417049,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4457_0_0v (fun _ => activeSpan127) n4457_0_0t6
private theorem n4457_0_0j7 : SpanFeatureComponent (atomOwner ⟨4457,by decide⟩) 127 (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) (⟨417049,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4457_0_0v (by simp) n4457_0_0t7
private theorem n4457_0_0j8 : SpanFeatureComponent (atomOwner ⟨4457,by decide⟩) 127 (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) (⟨417049,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4457_0_0v (by simp) n4457_0_0t8
private theorem n4457_0_0j9 : SpanFeatureComponent (atomOwner ⟨4457,by decide⟩) 127 (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) (⟨417049,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4457_0_0v (by simp) n4457_0_0t9
private theorem n4457_0_0j4 : SpanFeatureComponent (atomOwner ⟨4457,by decide⟩) 127 (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) (⟨417049,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4457_valid endpointValue4458_valid endpointPass4457_4
private theorem n4457_0_0j10 : SpanFeatureComponent (atomOwner ⟨4457,by decide⟩) 127 (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) (⟨417049,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4457_valid endpointValue4458_valid endpointPass4457_10
theorem atomReplay4457 : Numerics.SpanFeatureBounds (atomOwner ⟨4457,by decide⟩) (atomSpan ⟨4457,by decide⟩) (atomLeft ⟨4457,by decide⟩) (atomRight ⟨4457,by decide⟩) := by
  have hs : atomSpan ⟨4457,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4457,by decide⟩ = (⟨28826028073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4457,by decide⟩ = (⟨417049,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4457_0_0j0
  · exact n4457_0_0j1
  · exact n4457_0_0j2
  · exact n4457_0_0j3
  · exact n4457_0_0j4
  · exact n4457_0_0j5
  · exact n4457_0_0j6
  · exact n4457_0_0j7
  · exact n4457_0_0j8
  · exact n4457_0_0j9
  · exact n4457_0_0j10
private theorem n4458_0_0j0 : SpanFeatureComponent (atomOwner ⟨4458,by decide⟩) 127 (⟨417049,655360,by decide,by decide⟩ : ℚ) (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4458_0_0v (by simp) n4458_0_0t0
private theorem n4458_0_0j1 : SpanFeatureComponent (atomOwner ⟨4458,by decide⟩) 127 (⟨417049,655360,by decide,by decide⟩ : ℚ) (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4458_0_0v (by simp) n4458_0_0t1
private theorem n4458_0_0j2 : SpanFeatureComponent (atomOwner ⟨4458,by decide⟩) 127 (⟨417049,655360,by decide,by decide⟩ : ℚ) (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4458_0_0v (by simp) n4458_0_0t2
private theorem n4458_0_0j3 : SpanFeatureComponent (atomOwner ⟨4458,by decide⟩) 127 (⟨417049,655360,by decide,by decide⟩ : ℚ) (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4458_0_0v (by simp) n4458_0_0t3
private theorem n4458_0_0j5 : SpanFeatureComponent (atomOwner ⟨4458,by decide⟩) 127 (⟨417049,655360,by decide,by decide⟩ : ℚ) (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4458_0_0v (by simp) n4458_0_0t5
private theorem n4458_0_0j6 : SpanFeatureComponent (atomOwner ⟨4458,by decide⟩) 127 (⟨417049,655360,by decide,by decide⟩ : ℚ) (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4458_0_0v (fun _ => activeSpan127) n4458_0_0t6
private theorem n4458_0_0j7 : SpanFeatureComponent (atomOwner ⟨4458,by decide⟩) 127 (⟨417049,655360,by decide,by decide⟩ : ℚ) (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4458_0_0v (by simp) n4458_0_0t7
private theorem n4458_0_0j8 : SpanFeatureComponent (atomOwner ⟨4458,by decide⟩) 127 (⟨417049,655360,by decide,by decide⟩ : ℚ) (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4458_0_0v (by simp) n4458_0_0t8
private theorem n4458_0_0j9 : SpanFeatureComponent (atomOwner ⟨4458,by decide⟩) 127 (⟨417049,655360,by decide,by decide⟩ : ℚ) (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4458_0_0v (by simp) n4458_0_0t9
private theorem n4458_0_0j4 : SpanFeatureComponent (atomOwner ⟨4458,by decide⟩) 127 (⟨417049,655360,by decide,by decide⟩ : ℚ) (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4458_valid endpointValue4459_valid endpointPass4458_4
private theorem n4458_0_0j10 : SpanFeatureComponent (atomOwner ⟨4458,by decide⟩) 127 (⟨417049,655360,by decide,by decide⟩ : ℚ) (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4458_valid endpointValue4459_valid endpointPass4458_10
theorem atomReplay4458 : Numerics.SpanFeatureBounds (atomOwner ⟨4458,by decide⟩) (atomSpan ⟨4458,by decide⟩) (atomLeft ⟨4458,by decide⟩) (atomRight ⟨4458,by decide⟩) := by
  have hs : atomSpan ⟨4458,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4458,by decide⟩ = (⟨417049,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4458,by decide⟩ = (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4458_0_0j0
  · exact n4458_0_0j1
  · exact n4458_0_0j2
  · exact n4458_0_0j3
  · exact n4458_0_0j4
  · exact n4458_0_0j5
  · exact n4458_0_0j6
  · exact n4458_0_0j7
  · exact n4458_0_0j8
  · exact n4458_0_0j9
  · exact n4458_0_0j10
private theorem n4459_0_0j0 : SpanFeatureComponent (atomOwner ⟨4459,by decide⟩) 127 (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4459_0_0v (by simp) n4459_0_0t0
private theorem n4459_0_0j1 : SpanFeatureComponent (atomOwner ⟨4459,by decide⟩) 127 (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4459_0_0v (by simp) n4459_0_0t1
private theorem n4459_0_0j2 : SpanFeatureComponent (atomOwner ⟨4459,by decide⟩) 127 (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4459_0_0v (by simp) n4459_0_0t2
private theorem n4459_0_0j3 : SpanFeatureComponent (atomOwner ⟨4459,by decide⟩) 127 (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4459_0_0v (by simp) n4459_0_0t3
private theorem n4459_0_0j5 : SpanFeatureComponent (atomOwner ⟨4459,by decide⟩) 127 (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4459_0_0v (by simp) n4459_0_0t5
private theorem n4459_0_0j6 : SpanFeatureComponent (atomOwner ⟨4459,by decide⟩) 127 (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4459_0_0v (fun _ => activeSpan127) n4459_0_0t6
private theorem n4459_0_0j7 : SpanFeatureComponent (atomOwner ⟨4459,by decide⟩) 127 (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4459_0_0v (by simp) n4459_0_0t7
private theorem n4459_0_0j8 : SpanFeatureComponent (atomOwner ⟨4459,by decide⟩) 127 (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4459_0_0v (by simp) n4459_0_0t8
private theorem n4459_0_0j9 : SpanFeatureComponent (atomOwner ⟨4459,by decide⟩) 127 (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4459_0_0v (by simp) n4459_0_0t9
private theorem n4459_0_0j4 : SpanFeatureComponent (atomOwner ⟨4459,by decide⟩) 127 (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4459_valid endpointValue4460_valid endpointPass4459_4
private theorem n4459_0_0j10 : SpanFeatureComponent (atomOwner ⟨4459,by decide⟩) 127 (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4459_valid endpointValue4460_valid endpointPass4459_10
theorem atomReplay4459 : Numerics.SpanFeatureBounds (atomOwner ⟨4459,by decide⟩) (atomSpan ⟨4459,by decide⟩) (atomLeft ⟨4459,by decide⟩) (atomRight ⟨4459,by decide⟩) := by
  have hs : atomSpan ⟨4459,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4459,by decide⟩ = (⟨28826826407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4459,by decide⟩ = (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4459_0_0j0
  · exact n4459_0_0j1
  · exact n4459_0_0j2
  · exact n4459_0_0j3
  · exact n4459_0_0j4
  · exact n4459_0_0j5
  · exact n4459_0_0j6
  · exact n4459_0_0j7
  · exact n4459_0_0j8
  · exact n4459_0_0j9
  · exact n4459_0_0j10
private theorem n4460_0_0j0 : SpanFeatureComponent (atomOwner ⟨4460,by decide⟩) 127 (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4460_0_0v (by simp) n4460_0_0t0
private theorem n4460_0_0j1 : SpanFeatureComponent (atomOwner ⟨4460,by decide⟩) 127 (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4460_0_0v (by simp) n4460_0_0t1
private theorem n4460_0_0j2 : SpanFeatureComponent (atomOwner ⟨4460,by decide⟩) 127 (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4460_0_0v (by simp) n4460_0_0t2
private theorem n4460_0_0j3 : SpanFeatureComponent (atomOwner ⟨4460,by decide⟩) 127 (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4460_0_0v (by simp) n4460_0_0t3
private theorem n4460_0_0j5 : SpanFeatureComponent (atomOwner ⟨4460,by decide⟩) 127 (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4460_0_0v (by simp) n4460_0_0t5
private theorem n4460_0_0j6 : SpanFeatureComponent (atomOwner ⟨4460,by decide⟩) 127 (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4460_0_0v (fun _ => activeSpan127) n4460_0_0t6
private theorem n4460_0_0j7 : SpanFeatureComponent (atomOwner ⟨4460,by decide⟩) 127 (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4460_0_0v (by simp) n4460_0_0t7
private theorem n4460_0_0j8 : SpanFeatureComponent (atomOwner ⟨4460,by decide⟩) 127 (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4460_0_0v (by simp) n4460_0_0t8
private theorem n4460_0_0j9 : SpanFeatureComponent (atomOwner ⟨4460,by decide⟩) 127 (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4460_0_0v (by simp) n4460_0_0t9
private theorem n4460_0_0j4 : SpanFeatureComponent (atomOwner ⟨4460,by decide⟩) 127 (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4460_valid endpointValue4461_valid endpointPass4460_4
private theorem n4460_0_0j10 : SpanFeatureComponent (atomOwner ⟨4460,by decide⟩) 127 (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4460_valid endpointValue4461_valid endpointPass4460_10
theorem atomReplay4460 : Numerics.SpanFeatureBounds (atomOwner ⟨4460,by decide⟩) (atomSpan ⟨4460,by decide⟩) (atomLeft ⟨4460,by decide⟩) (atomRight ⟨4460,by decide⟩) := by
  have hs : atomSpan ⟨4460,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4460,by decide⟩ = (⟨3603403331,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4460,by decide⟩ = (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4460_0_0j0
  · exact n4460_0_0j1
  · exact n4460_0_0j2
  · exact n4460_0_0j3
  · exact n4460_0_0j4
  · exact n4460_0_0j5
  · exact n4460_0_0j6
  · exact n4460_0_0j7
  · exact n4460_0_0j8
  · exact n4460_0_0j9
  · exact n4460_0_0j10
private theorem n4461_0_0j0 : SpanFeatureComponent (atomOwner ⟨4461,by decide⟩) 127 (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) (⟨450437957,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4461_0_0v (by simp) n4461_0_0t0
private theorem n4461_0_0j1 : SpanFeatureComponent (atomOwner ⟨4461,by decide⟩) 127 (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) (⟨450437957,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4461_0_0v (by simp) n4461_0_0t1
private theorem n4461_0_0j2 : SpanFeatureComponent (atomOwner ⟨4461,by decide⟩) 127 (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) (⟨450437957,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4461_0_0v (by simp) n4461_0_0t2
private theorem n4461_0_0j3 : SpanFeatureComponent (atomOwner ⟨4461,by decide⟩) 127 (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) (⟨450437957,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4461_0_0v (by simp) n4461_0_0t3
private theorem n4461_0_0j5 : SpanFeatureComponent (atomOwner ⟨4461,by decide⟩) 127 (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) (⟨450437957,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4461_0_0v (by simp) n4461_0_0t5
private theorem n4461_0_0j6 : SpanFeatureComponent (atomOwner ⟨4461,by decide⟩) 127 (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) (⟨450437957,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4461_0_0v (fun _ => activeSpan127) n4461_0_0t6
private theorem n4461_0_0j7 : SpanFeatureComponent (atomOwner ⟨4461,by decide⟩) 127 (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) (⟨450437957,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4461_0_0v (by simp) n4461_0_0t7
private theorem n4461_0_0j8 : SpanFeatureComponent (atomOwner ⟨4461,by decide⟩) 127 (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) (⟨450437957,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4461_0_0v (by simp) n4461_0_0t8
private theorem n4461_0_0j9 : SpanFeatureComponent (atomOwner ⟨4461,by decide⟩) 127 (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) (⟨450437957,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4461_0_0v (by simp) n4461_0_0t9
private theorem n4461_0_0j4 : SpanFeatureComponent (atomOwner ⟨4461,by decide⟩) 127 (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) (⟨450437957,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4461_valid endpointValue4462_valid endpointPass4461_4
private theorem n4461_0_0j10 : SpanFeatureComponent (atomOwner ⟨4461,by decide⟩) 127 (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) (⟨450437957,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4461_valid endpointValue4462_valid endpointPass4461_10
theorem atomReplay4461 : Numerics.SpanFeatureBounds (atomOwner ⟨4461,by decide⟩) (atomSpan ⟨4461,by decide⟩) (atomLeft ⟨4461,by decide⟩) (atomRight ⟨4461,by decide⟩) := by
  have hs : atomSpan ⟨4461,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4461,by decide⟩ = (⟨1067689911,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4461,by decide⟩ = (⟨450437957,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4461_0_0j0
  · exact n4461_0_0j1
  · exact n4461_0_0j2
  · exact n4461_0_0j3
  · exact n4461_0_0j4
  · exact n4461_0_0j5
  · exact n4461_0_0j6
  · exact n4461_0_0j7
  · exact n4461_0_0j8
  · exact n4461_0_0j9
  · exact n4461_0_0j10
private theorem n4462_0_0j0 : SpanFeatureComponent (atomOwner ⟨4462,by decide⟩) 127 (⟨450437957,707788800,by decide,by decide⟩ : ℚ) (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4462_0_0v (by simp) n4462_0_0t0
private theorem n4462_0_0j1 : SpanFeatureComponent (atomOwner ⟨4462,by decide⟩) 127 (⟨450437957,707788800,by decide,by decide⟩ : ℚ) (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4462_0_0v (by simp) n4462_0_0t1
private theorem n4462_0_0j2 : SpanFeatureComponent (atomOwner ⟨4462,by decide⟩) 127 (⟨450437957,707788800,by decide,by decide⟩ : ℚ) (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4462_0_0v (by simp) n4462_0_0t2
private theorem n4462_0_0j3 : SpanFeatureComponent (atomOwner ⟨4462,by decide⟩) 127 (⟨450437957,707788800,by decide,by decide⟩ : ℚ) (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4462_0_0v (by simp) n4462_0_0t3
private theorem n4462_0_0j5 : SpanFeatureComponent (atomOwner ⟨4462,by decide⟩) 127 (⟨450437957,707788800,by decide,by decide⟩ : ℚ) (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4462_0_0v (by simp) n4462_0_0t5
private theorem n4462_0_0j6 : SpanFeatureComponent (atomOwner ⟨4462,by decide⟩) 127 (⟨450437957,707788800,by decide,by decide⟩ : ℚ) (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4462_0_0v (fun _ => activeSpan127) n4462_0_0t6
private theorem n4462_0_0j7 : SpanFeatureComponent (atomOwner ⟨4462,by decide⟩) 127 (⟨450437957,707788800,by decide,by decide⟩ : ℚ) (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4462_0_0v (by simp) n4462_0_0t7
private theorem n4462_0_0j8 : SpanFeatureComponent (atomOwner ⟨4462,by decide⟩) 127 (⟨450437957,707788800,by decide,by decide⟩ : ℚ) (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4462_0_0v (by simp) n4462_0_0t8
private theorem n4462_0_0j9 : SpanFeatureComponent (atomOwner ⟨4462,by decide⟩) 127 (⟨450437957,707788800,by decide,by decide⟩ : ℚ) (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4462_0_0v (by simp) n4462_0_0t9
private theorem n4462_0_0j4 : SpanFeatureComponent (atomOwner ⟨4462,by decide⟩) 127 (⟨450437957,707788800,by decide,by decide⟩ : ℚ) (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4462_valid endpointValue4463_valid endpointPass4462_4
private theorem n4462_0_0j10 : SpanFeatureComponent (atomOwner ⟨4462,by decide⟩) 127 (⟨450437957,707788800,by decide,by decide⟩ : ℚ) (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4462_valid endpointValue4463_valid endpointPass4462_10
theorem atomReplay4462 : Numerics.SpanFeatureBounds (atomOwner ⟨4462,by decide⟩) (atomSpan ⟨4462,by decide⟩) (atomLeft ⟨4462,by decide⟩) (atomRight ⟨4462,by decide⟩) := by
  have hs : atomSpan ⟨4462,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4462,by decide⟩ = (⟨450437957,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4462,by decide⟩ = (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4462_0_0j0
  · exact n4462_0_0j1
  · exact n4462_0_0j2
  · exact n4462_0_0j3
  · exact n4462_0_0j4
  · exact n4462_0_0j5
  · exact n4462_0_0j6
  · exact n4462_0_0j7
  · exact n4462_0_0j8
  · exact n4462_0_0j9
  · exact n4462_0_0j10
private theorem n4463_0_0j0 : SpanFeatureComponent (atomOwner ⟨4463,by decide⟩) 127 (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) (⟨133466827,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4463_0_0v (by simp) n4463_0_0t0
private theorem n4463_0_0j1 : SpanFeatureComponent (atomOwner ⟨4463,by decide⟩) 127 (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) (⟨133466827,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4463_0_0v (by simp) n4463_0_0t1
private theorem n4463_0_0j2 : SpanFeatureComponent (atomOwner ⟨4463,by decide⟩) 127 (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) (⟨133466827,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4463_0_0v (by simp) n4463_0_0t2
private theorem n4463_0_0j3 : SpanFeatureComponent (atomOwner ⟨4463,by decide⟩) 127 (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) (⟨133466827,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4463_0_0v (by simp) n4463_0_0t3
private theorem n4463_0_0j5 : SpanFeatureComponent (atomOwner ⟨4463,by decide⟩) 127 (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) (⟨133466827,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4463_0_0v (by simp) n4463_0_0t5
private theorem n4463_0_0j6 : SpanFeatureComponent (atomOwner ⟨4463,by decide⟩) 127 (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) (⟨133466827,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4463_0_0v (fun _ => activeSpan127) n4463_0_0t6
private theorem n4463_0_0j7 : SpanFeatureComponent (atomOwner ⟨4463,by decide⟩) 127 (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) (⟨133466827,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4463_0_0v (by simp) n4463_0_0t7
private theorem n4463_0_0j8 : SpanFeatureComponent (atomOwner ⟨4463,by decide⟩) 127 (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) (⟨133466827,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4463_0_0v (by simp) n4463_0_0t8
private theorem n4463_0_0j9 : SpanFeatureComponent (atomOwner ⟨4463,by decide⟩) 127 (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) (⟨133466827,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4463_0_0v (by simp) n4463_0_0t9
private theorem n4463_0_0j4 : SpanFeatureComponent (atomOwner ⟨4463,by decide⟩) 127 (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) (⟨133466827,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4463_valid endpointValue4464_valid endpointPass4463_4
private theorem n4463_0_0j10 : SpanFeatureComponent (atomOwner ⟨4463,by decide⟩) 127 (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) (⟨133466827,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4463_valid endpointValue4464_valid endpointPass4463_10
theorem atomReplay4463 : Numerics.SpanFeatureBounds (atomOwner ⟨4463,by decide⟩) (atomSpan ⟨4463,by decide⟩) (atomLeft ⟨4463,by decide⟩) (atomRight ⟨4463,by decide⟩) := by
  have hs : atomSpan ⟨4463,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4463,by decide⟩ = (⟨5765686319,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4463,by decide⟩ = (⟨133466827,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4463_0_0j0
  · exact n4463_0_0j1
  · exact n4463_0_0j2
  · exact n4463_0_0j3
  · exact n4463_0_0j4
  · exact n4463_0_0j5
  · exact n4463_0_0j6
  · exact n4463_0_0j7
  · exact n4463_0_0j8
  · exact n4463_0_0j9
  · exact n4463_0_0j10
private theorem n4464_0_0j0 : SpanFeatureComponent (atomOwner ⟨4464,by decide⟩) 127 (⟨133466827,209715200,by decide,by decide⟩ : ℚ) (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4464_0_0v (by simp) n4464_0_0t0
private theorem n4464_0_0j1 : SpanFeatureComponent (atomOwner ⟨4464,by decide⟩) 127 (⟨133466827,209715200,by decide,by decide⟩ : ℚ) (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4464_0_0v (by simp) n4464_0_0t1
private theorem n4464_0_0j2 : SpanFeatureComponent (atomOwner ⟨4464,by decide⟩) 127 (⟨133466827,209715200,by decide,by decide⟩ : ℚ) (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4464_0_0v (by simp) n4464_0_0t2
private theorem n4464_0_0j3 : SpanFeatureComponent (atomOwner ⟨4464,by decide⟩) 127 (⟨133466827,209715200,by decide,by decide⟩ : ℚ) (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4464_0_0v (by simp) n4464_0_0t3
private theorem n4464_0_0j5 : SpanFeatureComponent (atomOwner ⟨4464,by decide⟩) 127 (⟨133466827,209715200,by decide,by decide⟩ : ℚ) (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4464_0_0v (by simp) n4464_0_0t5
private theorem n4464_0_0j6 : SpanFeatureComponent (atomOwner ⟨4464,by decide⟩) 127 (⟨133466827,209715200,by decide,by decide⟩ : ℚ) (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4464_0_0v (fun _ => activeSpan127) n4464_0_0t6
private theorem n4464_0_0j7 : SpanFeatureComponent (atomOwner ⟨4464,by decide⟩) 127 (⟨133466827,209715200,by decide,by decide⟩ : ℚ) (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4464_0_0v (by simp) n4464_0_0t7
private theorem n4464_0_0j8 : SpanFeatureComponent (atomOwner ⟨4464,by decide⟩) 127 (⟨133466827,209715200,by decide,by decide⟩ : ℚ) (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4464_0_0v (by simp) n4464_0_0t8
private theorem n4464_0_0j9 : SpanFeatureComponent (atomOwner ⟨4464,by decide⟩) 127 (⟨133466827,209715200,by decide,by decide⟩ : ℚ) (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4464_0_0v (by simp) n4464_0_0t9
private theorem n4464_0_0j4 : SpanFeatureComponent (atomOwner ⟨4464,by decide⟩) 127 (⟨133466827,209715200,by decide,by decide⟩ : ℚ) (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4464_valid endpointValue4465_valid endpointPass4464_4
private theorem n4464_0_0j10 : SpanFeatureComponent (atomOwner ⟨4464,by decide⟩) 127 (⟨133466827,209715200,by decide,by decide⟩ : ℚ) (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4464_valid endpointValue4465_valid endpointPass4464_10
theorem atomReplay4464 : Numerics.SpanFeatureBounds (atomOwner ⟨4464,by decide⟩) (atomSpan ⟨4464,by decide⟩) (atomLeft ⟨4464,by decide⟩) (atomRight ⟨4464,by decide⟩) := by
  have hs : atomSpan ⟨4464,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4464,by decide⟩ = (⟨133466827,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4464,by decide⟩ = (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4464_0_0j0
  · exact n4464_0_0j1
  · exact n4464_0_0j2
  · exact n4464_0_0j3
  · exact n4464_0_0j4
  · exact n4464_0_0j5
  · exact n4464_0_0j6
  · exact n4464_0_0j7
  · exact n4464_0_0j8
  · exact n4464_0_0j9
  · exact n4464_0_0j10
private theorem n4465_0_0j0 : SpanFeatureComponent (atomOwner ⟨4465,by decide⟩) 127 (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) (⟨7038487,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4465_0_0v (by simp) n4465_0_0t0
private theorem n4465_0_0j1 : SpanFeatureComponent (atomOwner ⟨4465,by decide⟩) 127 (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) (⟨7038487,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4465_0_0v (by simp) n4465_0_0t1
private theorem n4465_0_0j2 : SpanFeatureComponent (atomOwner ⟨4465,by decide⟩) 127 (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) (⟨7038487,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4465_0_0v (by simp) n4465_0_0t2
private theorem n4465_0_0j3 : SpanFeatureComponent (atomOwner ⟨4465,by decide⟩) 127 (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) (⟨7038487,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4465_0_0v (by simp) n4465_0_0t3
private theorem n4465_0_0j5 : SpanFeatureComponent (atomOwner ⟨4465,by decide⟩) 127 (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) (⟨7038487,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4465_0_0v (by simp) n4465_0_0t5
private theorem n4465_0_0j6 : SpanFeatureComponent (atomOwner ⟨4465,by decide⟩) 127 (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) (⟨7038487,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4465_0_0v (fun _ => activeSpan127) n4465_0_0t6
private theorem n4465_0_0j7 : SpanFeatureComponent (atomOwner ⟨4465,by decide⟩) 127 (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) (⟨7038487,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4465_0_0v (by simp) n4465_0_0t7
private theorem n4465_0_0j8 : SpanFeatureComponent (atomOwner ⟨4465,by decide⟩) 127 (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) (⟨7038487,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4465_0_0v (by simp) n4465_0_0t8
private theorem n4465_0_0j9 : SpanFeatureComponent (atomOwner ⟨4465,by decide⟩) 127 (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) (⟨7038487,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4465_0_0v (by simp) n4465_0_0t9
private theorem n4465_0_0j4 : SpanFeatureComponent (atomOwner ⟨4465,by decide⟩) 127 (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) (⟨7038487,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4465_valid endpointValue4466_valid endpointPass4465_4
private theorem n4465_0_0j10 : SpanFeatureComponent (atomOwner ⟨4465,by decide⟩) 127 (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) (⟨7038487,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4465_valid endpointValue4466_valid endpointPass4465_10
theorem atomReplay4465 : Numerics.SpanFeatureBounds (atomOwner ⟨4465,by decide⟩) (atomSpan ⟨4465,by decide⟩) (atomLeft ⟨4465,by decide⟩) (atomRight ⟨4465,by decide⟩) := by
  have hs : atomSpan ⟨4465,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4465,by decide⟩ = (⟨28829238353,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4465,by decide⟩ = (⟨7038487,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4465_0_0j0
  · exact n4465_0_0j1
  · exact n4465_0_0j2
  · exact n4465_0_0j3
  · exact n4465_0_0j4
  · exact n4465_0_0j5
  · exact n4465_0_0j6
  · exact n4465_0_0j7
  · exact n4465_0_0j8
  · exact n4465_0_0j9
  · exact n4465_0_0j10
private theorem n4466_0_0j0 : SpanFeatureComponent (atomOwner ⟨4466,by decide⟩) 127 (⟨7038487,11059200,by decide,by decide⟩ : ℚ) (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4466_0_0v (by simp) n4466_0_0t0
private theorem n4466_0_0j1 : SpanFeatureComponent (atomOwner ⟨4466,by decide⟩) 127 (⟨7038487,11059200,by decide,by decide⟩ : ℚ) (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4466_0_0v (by simp) n4466_0_0t1
private theorem n4466_0_0j2 : SpanFeatureComponent (atomOwner ⟨4466,by decide⟩) 127 (⟨7038487,11059200,by decide,by decide⟩ : ℚ) (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4466_0_0v (by simp) n4466_0_0t2
private theorem n4466_0_0j3 : SpanFeatureComponent (atomOwner ⟨4466,by decide⟩) 127 (⟨7038487,11059200,by decide,by decide⟩ : ℚ) (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4466_0_0v (by simp) n4466_0_0t3
private theorem n4466_0_0j5 : SpanFeatureComponent (atomOwner ⟨4466,by decide⟩) 127 (⟨7038487,11059200,by decide,by decide⟩ : ℚ) (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4466_0_0v (by simp) n4466_0_0t5
private theorem n4466_0_0j6 : SpanFeatureComponent (atomOwner ⟨4466,by decide⟩) 127 (⟨7038487,11059200,by decide,by decide⟩ : ℚ) (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4466_0_0v (fun _ => activeSpan127) n4466_0_0t6
private theorem n4466_0_0j7 : SpanFeatureComponent (atomOwner ⟨4466,by decide⟩) 127 (⟨7038487,11059200,by decide,by decide⟩ : ℚ) (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4466_0_0v (by simp) n4466_0_0t7
private theorem n4466_0_0j8 : SpanFeatureComponent (atomOwner ⟨4466,by decide⟩) 127 (⟨7038487,11059200,by decide,by decide⟩ : ℚ) (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4466_0_0v (by simp) n4466_0_0t8
private theorem n4466_0_0j9 : SpanFeatureComponent (atomOwner ⟨4466,by decide⟩) 127 (⟨7038487,11059200,by decide,by decide⟩ : ℚ) (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4466_0_0v (by simp) n4466_0_0t9
private theorem n4466_0_0j4 : SpanFeatureComponent (atomOwner ⟨4466,by decide⟩) 127 (⟨7038487,11059200,by decide,by decide⟩ : ℚ) (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4466_valid endpointValue4467_valid endpointPass4466_4
private theorem n4466_0_0j10 : SpanFeatureComponent (atomOwner ⟨4466,by decide⟩) 127 (⟨7038487,11059200,by decide,by decide⟩ : ℚ) (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4466_valid endpointValue4467_valid endpointPass4466_10
theorem atomReplay4466 : Numerics.SpanFeatureBounds (atomOwner ⟨4466,by decide⟩) (atomSpan ⟨4466,by decide⟩) (atomLeft ⟨4466,by decide⟩) (atomRight ⟨4466,by decide⟩) := by
  have hs : atomSpan ⟨4466,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4466,by decide⟩ = (⟨7038487,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4466,by decide⟩ = (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4466_0_0j0
  · exact n4466_0_0j1
  · exact n4466_0_0j2
  · exact n4466_0_0j3
  · exact n4466_0_0j4
  · exact n4466_0_0j5
  · exact n4466_0_0j6
  · exact n4466_0_0j7
  · exact n4466_0_0j8
  · exact n4466_0_0j9
  · exact n4466_0_0j10
private theorem n4467_0_0j0 : SpanFeatureComponent (atomOwner ⟨4467,by decide⟩) 127 (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4467_0_0v (by simp) n4467_0_0t0
private theorem n4467_0_0j1 : SpanFeatureComponent (atomOwner ⟨4467,by decide⟩) 127 (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4467_0_0v (by simp) n4467_0_0t1
private theorem n4467_0_0j2 : SpanFeatureComponent (atomOwner ⟨4467,by decide⟩) 127 (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4467_0_0v (by simp) n4467_0_0t2
private theorem n4467_0_0j3 : SpanFeatureComponent (atomOwner ⟨4467,by decide⟩) 127 (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4467_0_0v (by simp) n4467_0_0t3
private theorem n4467_0_0j5 : SpanFeatureComponent (atomOwner ⟨4467,by decide⟩) 127 (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4467_0_0v (by simp) n4467_0_0t5
private theorem n4467_0_0j6 : SpanFeatureComponent (atomOwner ⟨4467,by decide⟩) 127 (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4467_0_0v (fun _ => activeSpan127) n4467_0_0t6
private theorem n4467_0_0j7 : SpanFeatureComponent (atomOwner ⟨4467,by decide⟩) 127 (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4467_0_0v (by simp) n4467_0_0t7
private theorem n4467_0_0j8 : SpanFeatureComponent (atomOwner ⟨4467,by decide⟩) 127 (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4467_0_0v (by simp) n4467_0_0t8
private theorem n4467_0_0j9 : SpanFeatureComponent (atomOwner ⟨4467,by decide⟩) 127 (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4467_0_0v (by simp) n4467_0_0t9
private theorem n4467_0_0j4 : SpanFeatureComponent (atomOwner ⟨4467,by decide⟩) 127 (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4467_valid endpointValue4468_valid endpointPass4467_4
private theorem n4467_0_0j10 : SpanFeatureComponent (atomOwner ⟨4467,by decide⟩) 127 (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4467_valid endpointValue4468_valid endpointPass4467_10
theorem atomReplay4467 : Numerics.SpanFeatureBounds (atomOwner ⟨4467,by decide⟩) (atomSpan ⟨4467,by decide⟩) (atomLeft ⟨4467,by decide⟩) (atomRight ⟨4467,by decide⟩) := by
  have hs : atomSpan ⟨4467,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4467,by decide⟩ = (⟨1067779549,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4467,by decide⟩ = (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4467_0_0j0
  · exact n4467_0_0j1
  · exact n4467_0_0j2
  · exact n4467_0_0j3
  · exact n4467_0_0j4
  · exact n4467_0_0j5
  · exact n4467_0_0j6
  · exact n4467_0_0j7
  · exact n4467_0_0j8
  · exact n4467_0_0j9
  · exact n4467_0_0j10
private theorem n4468_0_0j0 : SpanFeatureComponent (atomOwner ⟨4468,by decide⟩) 127 (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4468_0_0v (by simp) n4468_0_0t0
private theorem n4468_0_0j1 : SpanFeatureComponent (atomOwner ⟨4468,by decide⟩) 127 (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4468_0_0v (by simp) n4468_0_0t1
private theorem n4468_0_0j2 : SpanFeatureComponent (atomOwner ⟨4468,by decide⟩) 127 (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4468_0_0v (by simp) n4468_0_0t2
private theorem n4468_0_0j3 : SpanFeatureComponent (atomOwner ⟨4468,by decide⟩) 127 (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4468_0_0v (by simp) n4468_0_0t3
private theorem n4468_0_0j5 : SpanFeatureComponent (atomOwner ⟨4468,by decide⟩) 127 (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4468_0_0v (by simp) n4468_0_0t5
private theorem n4468_0_0j6 : SpanFeatureComponent (atomOwner ⟨4468,by decide⟩) 127 (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4468_0_0v (fun _ => activeSpan127) n4468_0_0t6
private theorem n4468_0_0j7 : SpanFeatureComponent (atomOwner ⟨4468,by decide⟩) 127 (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4468_0_0v (by simp) n4468_0_0t7
private theorem n4468_0_0j8 : SpanFeatureComponent (atomOwner ⟨4468,by decide⟩) 127 (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4468_0_0v (by simp) n4468_0_0t8
private theorem n4468_0_0j9 : SpanFeatureComponent (atomOwner ⟨4468,by decide⟩) 127 (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4468_0_0v (by simp) n4468_0_0t9
private theorem n4468_0_0j4 : SpanFeatureComponent (atomOwner ⟨4468,by decide⟩) 127 (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4468_valid endpointValue4469_valid endpointPass4468_4
private theorem n4468_0_0j10 : SpanFeatureComponent (atomOwner ⟨4468,by decide⟩) 127 (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4468_valid endpointValue4469_valid endpointPass4468_10
theorem atomReplay4468 : Numerics.SpanFeatureBounds (atomOwner ⟨4468,by decide⟩) (atomSpan ⟨4468,by decide⟩) (atomLeft ⟨4468,by decide⟩) (atomRight ⟨4468,by decide⟩) := by
  have hs : atomSpan ⟨4468,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4468,by decide⟩ = (⟨720761339,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4468,by decide⟩ = (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4468_0_0j0
  · exact n4468_0_0j1
  · exact n4468_0_0j2
  · exact n4468_0_0j3
  · exact n4468_0_0j4
  · exact n4468_0_0j5
  · exact n4468_0_0j6
  · exact n4468_0_0j7
  · exact n4468_0_0j8
  · exact n4468_0_0j9
  · exact n4468_0_0j10
private theorem n4469_0_0j0 : SpanFeatureComponent (atomOwner ⟨4469,by decide⟩) 127 (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) (⟨16684761,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4469_0_0v (by simp) n4469_0_0t0
private theorem n4469_0_0j1 : SpanFeatureComponent (atomOwner ⟨4469,by decide⟩) 127 (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) (⟨16684761,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4469_0_0v (by simp) n4469_0_0t1
private theorem n4469_0_0j2 : SpanFeatureComponent (atomOwner ⟨4469,by decide⟩) 127 (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) (⟨16684761,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4469_0_0v (by simp) n4469_0_0t2
private theorem n4469_0_0j3 : SpanFeatureComponent (atomOwner ⟨4469,by decide⟩) 127 (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) (⟨16684761,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4469_0_0v (by simp) n4469_0_0t3
private theorem n4469_0_0j5 : SpanFeatureComponent (atomOwner ⟨4469,by decide⟩) 127 (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) (⟨16684761,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4469_0_0v (by simp) n4469_0_0t5
private theorem n4469_0_0j6 : SpanFeatureComponent (atomOwner ⟨4469,by decide⟩) 127 (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) (⟨16684761,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4469_0_0v (fun _ => activeSpan127) n4469_0_0t6
private theorem n4469_0_0j7 : SpanFeatureComponent (atomOwner ⟨4469,by decide⟩) 127 (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) (⟨16684761,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4469_0_0v (by simp) n4469_0_0t7
private theorem n4469_0_0j8 : SpanFeatureComponent (atomOwner ⟨4469,by decide⟩) 127 (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) (⟨16684761,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4469_0_0v (by simp) n4469_0_0t8
private theorem n4469_0_0j9 : SpanFeatureComponent (atomOwner ⟨4469,by decide⟩) 127 (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) (⟨16684761,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4469_0_0v (by simp) n4469_0_0t9
private theorem n4469_0_0j4 : SpanFeatureComponent (atomOwner ⟨4469,by decide⟩) 127 (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) (⟨16684761,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4469_valid endpointValue4470_valid endpointPass4469_4
private theorem n4469_0_0j10 : SpanFeatureComponent (atomOwner ⟨4469,by decide⟩) 127 (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) (⟨16684761,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4469_valid endpointValue4470_valid endpointPass4469_10
theorem atomReplay4469 : Numerics.SpanFeatureBounds (atomOwner ⟨4469,by decide⟩) (atomSpan ⟨4469,by decide⟩) (atomLeft ⟨4469,by decide⟩) (atomRight ⟨4469,by decide⟩) := by
  have hs : atomSpan ⟨4469,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4469,by decide⟩ = (⟨28830859957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4469,by decide⟩ = (⟨16684761,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4469_0_0j0
  · exact n4469_0_0j1
  · exact n4469_0_0j2
  · exact n4469_0_0j3
  · exact n4469_0_0j4
  · exact n4469_0_0j5
  · exact n4469_0_0j6
  · exact n4469_0_0j7
  · exact n4469_0_0j8
  · exact n4469_0_0j9
  · exact n4469_0_0j10
private theorem n4470_0_0j0 : SpanFeatureComponent (atomOwner ⟨4470,by decide⟩) 127 (⟨16684761,26214400,by decide,by decide⟩ : ℚ) (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4470_0_0v (by simp) n4470_0_0t0
private theorem n4470_0_0j1 : SpanFeatureComponent (atomOwner ⟨4470,by decide⟩) 127 (⟨16684761,26214400,by decide,by decide⟩ : ℚ) (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4470_0_0v (by simp) n4470_0_0t1
private theorem n4470_0_0j2 : SpanFeatureComponent (atomOwner ⟨4470,by decide⟩) 127 (⟨16684761,26214400,by decide,by decide⟩ : ℚ) (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4470_0_0v (by simp) n4470_0_0t2
private theorem n4470_0_0j3 : SpanFeatureComponent (atomOwner ⟨4470,by decide⟩) 127 (⟨16684761,26214400,by decide,by decide⟩ : ℚ) (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4470_0_0v (by simp) n4470_0_0t3
private theorem n4470_0_0j5 : SpanFeatureComponent (atomOwner ⟨4470,by decide⟩) 127 (⟨16684761,26214400,by decide,by decide⟩ : ℚ) (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4470_0_0v (by simp) n4470_0_0t5
private theorem n4470_0_0j6 : SpanFeatureComponent (atomOwner ⟨4470,by decide⟩) 127 (⟨16684761,26214400,by decide,by decide⟩ : ℚ) (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4470_0_0v (fun _ => activeSpan127) n4470_0_0t6
private theorem n4470_0_0j7 : SpanFeatureComponent (atomOwner ⟨4470,by decide⟩) 127 (⟨16684761,26214400,by decide,by decide⟩ : ℚ) (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4470_0_0v (by simp) n4470_0_0t7
private theorem n4470_0_0j8 : SpanFeatureComponent (atomOwner ⟨4470,by decide⟩) 127 (⟨16684761,26214400,by decide,by decide⟩ : ℚ) (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4470_0_0v (by simp) n4470_0_0t8
private theorem n4470_0_0j9 : SpanFeatureComponent (atomOwner ⟨4470,by decide⟩) 127 (⟨16684761,26214400,by decide,by decide⟩ : ℚ) (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4470_0_0v (by simp) n4470_0_0t9
private theorem n4470_0_0j4 : SpanFeatureComponent (atomOwner ⟨4470,by decide⟩) 127 (⟨16684761,26214400,by decide,by decide⟩ : ℚ) (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4470_valid endpointValue4471_valid endpointPass4470_4
private theorem n4470_0_0j10 : SpanFeatureComponent (atomOwner ⟨4470,by decide⟩) 127 (⟨16684761,26214400,by decide,by decide⟩ : ℚ) (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4470_valid endpointValue4471_valid endpointPass4470_10
theorem atomReplay4470 : Numerics.SpanFeatureBounds (atomOwner ⟨4470,by decide⟩) (atomSpan ⟨4470,by decide⟩) (atomLeft ⟨4470,by decide⟩) (atomRight ⟨4470,by decide⟩) := by
  have hs : atomSpan ⟨4470,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4470,by decide⟩ = (⟨16684761,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4470,by decide⟩ = (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4470_0_0j0
  · exact n4470_0_0j1
  · exact n4470_0_0j2
  · exact n4470_0_0j3
  · exact n4470_0_0j4
  · exact n4470_0_0j5
  · exact n4470_0_0j6
  · exact n4470_0_0j7
  · exact n4470_0_0j8
  · exact n4470_0_0j9
  · exact n4470_0_0j10
private theorem n4471_0_0j0 : SpanFeatureComponent (atomOwner ⟨4471,by decide⟩) 127 (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4471_0_0v (by simp) n4471_0_0t0
private theorem n4471_0_0j1 : SpanFeatureComponent (atomOwner ⟨4471,by decide⟩) 127 (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4471_0_0v (by simp) n4471_0_0t1
private theorem n4471_0_0j2 : SpanFeatureComponent (atomOwner ⟨4471,by decide⟩) 127 (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4471_0_0v (by simp) n4471_0_0t2
private theorem n4471_0_0j3 : SpanFeatureComponent (atomOwner ⟨4471,by decide⟩) 127 (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4471_0_0v (by simp) n4471_0_0t3
private theorem n4471_0_0j5 : SpanFeatureComponent (atomOwner ⟨4471,by decide⟩) 127 (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4471_0_0v (by simp) n4471_0_0t5
private theorem n4471_0_0j6 : SpanFeatureComponent (atomOwner ⟨4471,by decide⟩) 127 (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4471_0_0v (fun _ => activeSpan127) n4471_0_0t6
private theorem n4471_0_0j7 : SpanFeatureComponent (atomOwner ⟨4471,by decide⟩) 127 (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4471_0_0v (by simp) n4471_0_0t7
private theorem n4471_0_0j8 : SpanFeatureComponent (atomOwner ⟨4471,by decide⟩) 127 (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4471_0_0v (by simp) n4471_0_0t8
private theorem n4471_0_0j9 : SpanFeatureComponent (atomOwner ⟨4471,by decide⟩) 127 (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4471_0_0v (by simp) n4471_0_0t9
private theorem n4471_0_0j4 : SpanFeatureComponent (atomOwner ⟨4471,by decide⟩) 127 (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4471_valid endpointValue4472_valid endpointPass4471_4
private theorem n4471_0_0j10 : SpanFeatureComponent (atomOwner ⟨4471,by decide⟩) 127 (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4471_valid endpointValue4472_valid endpointPass4471_10
theorem atomReplay4471 : Numerics.SpanFeatureBounds (atomOwner ⟨4471,by decide⟩) (atomSpan ⟨4471,by decide⟩) (atomLeft ⟨4471,by decide⟩) (atomRight ⟨4471,by decide⟩) := by
  have hs : atomSpan ⟨4471,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4471,by decide⟩ = (⟨28831674707,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4471,by decide⟩ = (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4471_0_0j0
  · exact n4471_0_0j1
  · exact n4471_0_0j2
  · exact n4471_0_0j3
  · exact n4471_0_0j4
  · exact n4471_0_0j5
  · exact n4471_0_0j6
  · exact n4471_0_0j7
  · exact n4471_0_0j8
  · exact n4471_0_0j9
  · exact n4471_0_0j10
private theorem n4472_0_0j0 : SpanFeatureComponent (atomOwner ⟨4472,by decide⟩) 127 (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) (⟨42714803,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4472_0_0v (by simp) n4472_0_0t0
private theorem n4472_0_0j1 : SpanFeatureComponent (atomOwner ⟨4472,by decide⟩) 127 (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) (⟨42714803,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4472_0_0v (by simp) n4472_0_0t1
private theorem n4472_0_0j2 : SpanFeatureComponent (atomOwner ⟨4472,by decide⟩) 127 (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) (⟨42714803,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4472_0_0v (by simp) n4472_0_0t2
private theorem n4472_0_0j3 : SpanFeatureComponent (atomOwner ⟨4472,by decide⟩) 127 (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) (⟨42714803,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4472_0_0v (by simp) n4472_0_0t3
private theorem n4472_0_0j5 : SpanFeatureComponent (atomOwner ⟨4472,by decide⟩) 127 (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) (⟨42714803,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4472_0_0v (by simp) n4472_0_0t5
private theorem n4472_0_0j6 : SpanFeatureComponent (atomOwner ⟨4472,by decide⟩) 127 (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) (⟨42714803,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4472_0_0v (fun _ => activeSpan127) n4472_0_0t6
private theorem n4472_0_0j7 : SpanFeatureComponent (atomOwner ⟨4472,by decide⟩) 127 (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) (⟨42714803,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4472_0_0v (by simp) n4472_0_0t7
private theorem n4472_0_0j8 : SpanFeatureComponent (atomOwner ⟨4472,by decide⟩) 127 (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) (⟨42714803,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4472_0_0v (by simp) n4472_0_0t8
private theorem n4472_0_0j9 : SpanFeatureComponent (atomOwner ⟨4472,by decide⟩) 127 (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) (⟨42714803,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4472_0_0v (by simp) n4472_0_0t9
private theorem n4472_0_0j4 : SpanFeatureComponent (atomOwner ⟨4472,by decide⟩) 127 (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) (⟨42714803,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4472_valid endpointValue4473_valid endpointPass4472_4
private theorem n4472_0_0j10 : SpanFeatureComponent (atomOwner ⟨4472,by decide⟩) 127 (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) (⟨42714803,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4472_valid endpointValue4473_valid endpointPass4472_10
theorem atomReplay4472 : Numerics.SpanFeatureBounds (atomOwner ⟨4472,by decide⟩) (atomSpan ⟨4472,by decide⟩) (atomLeft ⟨4472,by decide⟩) (atomRight ⟨4472,by decide⟩) := by
  have hs : atomSpan ⟨4472,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4472,by decide⟩ = (⟨3604010381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4472,by decide⟩ = (⟨42714803,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4472_0_0j0
  · exact n4472_0_0j1
  · exact n4472_0_0j2
  · exact n4472_0_0j3
  · exact n4472_0_0j4
  · exact n4472_0_0j5
  · exact n4472_0_0j6
  · exact n4472_0_0j7
  · exact n4472_0_0j8
  · exact n4472_0_0j9
  · exact n4472_0_0j10
private theorem n4473_0_0j0 : SpanFeatureComponent (atomOwner ⟨4473,by decide⟩) 127 (⟨42714803,67108864,by decide,by decide⟩ : ℚ) (⟨56314261,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4473_0_0v (by simp) n4473_0_0t0
private theorem n4473_0_0j1 : SpanFeatureComponent (atomOwner ⟨4473,by decide⟩) 127 (⟨42714803,67108864,by decide,by decide⟩ : ℚ) (⟨56314261,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4473_0_0v (by simp) n4473_0_0t1
private theorem n4473_0_0j2 : SpanFeatureComponent (atomOwner ⟨4473,by decide⟩) 127 (⟨42714803,67108864,by decide,by decide⟩ : ℚ) (⟨56314261,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4473_0_0v (by simp) n4473_0_0t2
private theorem n4473_0_0j3 : SpanFeatureComponent (atomOwner ⟨4473,by decide⟩) 127 (⟨42714803,67108864,by decide,by decide⟩ : ℚ) (⟨56314261,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4473_0_0v (by simp) n4473_0_0t3
private theorem n4473_0_0j5 : SpanFeatureComponent (atomOwner ⟨4473,by decide⟩) 127 (⟨42714803,67108864,by decide,by decide⟩ : ℚ) (⟨56314261,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4473_0_0v (by simp) n4473_0_0t5
private theorem n4473_0_0j6 : SpanFeatureComponent (atomOwner ⟨4473,by decide⟩) 127 (⟨42714803,67108864,by decide,by decide⟩ : ℚ) (⟨56314261,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4473_0_0v (fun _ => activeSpan127) n4473_0_0t6
private theorem n4473_0_0j7 : SpanFeatureComponent (atomOwner ⟨4473,by decide⟩) 127 (⟨42714803,67108864,by decide,by decide⟩ : ℚ) (⟨56314261,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4473_0_0v (by simp) n4473_0_0t7
private theorem n4473_0_0j8 : SpanFeatureComponent (atomOwner ⟨4473,by decide⟩) 127 (⟨42714803,67108864,by decide,by decide⟩ : ℚ) (⟨56314261,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4473_0_0v (by simp) n4473_0_0t8
private theorem n4473_0_0j9 : SpanFeatureComponent (atomOwner ⟨4473,by decide⟩) 127 (⟨42714803,67108864,by decide,by decide⟩ : ℚ) (⟨56314261,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4473_0_0v (by simp) n4473_0_0t9
private theorem n4473_0_0j4 : SpanFeatureComponent (atomOwner ⟨4473,by decide⟩) 127 (⟨42714803,67108864,by decide,by decide⟩ : ℚ) (⟨56314261,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4473_valid endpointValue4474_valid endpointPass4473_4
private theorem n4473_0_0j10 : SpanFeatureComponent (atomOwner ⟨4473,by decide⟩) 127 (⟨42714803,67108864,by decide,by decide⟩ : ℚ) (⟨56314261,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4473_valid endpointValue4474_valid endpointPass4473_10
theorem atomReplay4473 : Numerics.SpanFeatureBounds (atomOwner ⟨4473,by decide⟩) (atomSpan ⟨4473,by decide⟩) (atomLeft ⟨4473,by decide⟩) (atomRight ⟨4473,by decide⟩) := by
  have hs : atomSpan ⟨4473,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4473,by decide⟩ = (⟨42714803,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4473,by decide⟩ = (⟨56314261,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4473_0_0j0
  · exact n4473_0_0j1
  · exact n4473_0_0j2
  · exact n4473_0_0j3
  · exact n4473_0_0j4
  · exact n4473_0_0j5
  · exact n4473_0_0j6
  · exact n4473_0_0j7
  · exact n4473_0_0j8
  · exact n4473_0_0j9
  · exact n4473_0_0j10
private theorem n4474_0_0j0 : SpanFeatureComponent (atomOwner ⟨4474,by decide⟩) 127 (⟨56314261,88473600,by decide,by decide⟩ : ℚ) (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4474_0_0v (by simp) n4474_0_0t0
private theorem n4474_0_0j1 : SpanFeatureComponent (atomOwner ⟨4474,by decide⟩) 127 (⟨56314261,88473600,by decide,by decide⟩ : ℚ) (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4474_0_0v (by simp) n4474_0_0t1
private theorem n4474_0_0j2 : SpanFeatureComponent (atomOwner ⟨4474,by decide⟩) 127 (⟨56314261,88473600,by decide,by decide⟩ : ℚ) (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4474_0_0v (by simp) n4474_0_0t2
private theorem n4474_0_0j3 : SpanFeatureComponent (atomOwner ⟨4474,by decide⟩) 127 (⟨56314261,88473600,by decide,by decide⟩ : ℚ) (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4474_0_0v (by simp) n4474_0_0t3
private theorem n4474_0_0j5 : SpanFeatureComponent (atomOwner ⟨4474,by decide⟩) 127 (⟨56314261,88473600,by decide,by decide⟩ : ℚ) (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4474_0_0v (by simp) n4474_0_0t5
private theorem n4474_0_0j6 : SpanFeatureComponent (atomOwner ⟨4474,by decide⟩) 127 (⟨56314261,88473600,by decide,by decide⟩ : ℚ) (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4474_0_0v (fun _ => activeSpan127) n4474_0_0t6
private theorem n4474_0_0j7 : SpanFeatureComponent (atomOwner ⟨4474,by decide⟩) 127 (⟨56314261,88473600,by decide,by decide⟩ : ℚ) (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4474_0_0v (by simp) n4474_0_0t7
private theorem n4474_0_0j8 : SpanFeatureComponent (atomOwner ⟨4474,by decide⟩) 127 (⟨56314261,88473600,by decide,by decide⟩ : ℚ) (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4474_0_0v (by simp) n4474_0_0t8
private theorem n4474_0_0j9 : SpanFeatureComponent (atomOwner ⟨4474,by decide⟩) 127 (⟨56314261,88473600,by decide,by decide⟩ : ℚ) (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4474_0_0v (by simp) n4474_0_0t9
private theorem n4474_0_0j4 : SpanFeatureComponent (atomOwner ⟨4474,by decide⟩) 127 (⟨56314261,88473600,by decide,by decide⟩ : ℚ) (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4474_valid endpointValue4475_valid endpointPass4474_4
private theorem n4474_0_0j10 : SpanFeatureComponent (atomOwner ⟨4474,by decide⟩) 127 (⟨56314261,88473600,by decide,by decide⟩ : ℚ) (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4474_valid endpointValue4475_valid endpointPass4474_10
theorem atomReplay4474 : Numerics.SpanFeatureBounds (atomOwner ⟨4474,by decide⟩) (atomSpan ⟨4474,by decide⟩) (atomLeft ⟨4474,by decide⟩) (atomRight ⟨4474,by decide⟩) := by
  have hs : atomSpan ⟨4474,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4474,by decide⟩ = (⟨56314261,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4474,by decide⟩ = (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4474_0_0j0
  · exact n4474_0_0j1
  · exact n4474_0_0j2
  · exact n4474_0_0j3
  · exact n4474_0_0j4
  · exact n4474_0_0j5
  · exact n4474_0_0j6
  · exact n4474_0_0j7
  · exact n4474_0_0j8
  · exact n4474_0_0j9
  · exact n4474_0_0j10
private theorem n4475_0_0j0 : SpanFeatureComponent (atomOwner ⟨4475,by decide⟩) 127 (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) (⟨133489457,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4475_0_0v (by simp) n4475_0_0t0
private theorem n4475_0_0j1 : SpanFeatureComponent (atomOwner ⟨4475,by decide⟩) 127 (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) (⟨133489457,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4475_0_0v (by simp) n4475_0_0t1
private theorem n4475_0_0j2 : SpanFeatureComponent (atomOwner ⟨4475,by decide⟩) 127 (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) (⟨133489457,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4475_0_0v (by simp) n4475_0_0t2
private theorem n4475_0_0j3 : SpanFeatureComponent (atomOwner ⟨4475,by decide⟩) 127 (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) (⟨133489457,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4475_0_0v (by simp) n4475_0_0t3
private theorem n4475_0_0j5 : SpanFeatureComponent (atomOwner ⟨4475,by decide⟩) 127 (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) (⟨133489457,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4475_0_0v (by simp) n4475_0_0t5
private theorem n4475_0_0j6 : SpanFeatureComponent (atomOwner ⟨4475,by decide⟩) 127 (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) (⟨133489457,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4475_0_0v (fun _ => activeSpan127) n4475_0_0t6
private theorem n4475_0_0j7 : SpanFeatureComponent (atomOwner ⟨4475,by decide⟩) 127 (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) (⟨133489457,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4475_0_0v (by simp) n4475_0_0t7
private theorem n4475_0_0j8 : SpanFeatureComponent (atomOwner ⟨4475,by decide⟩) 127 (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) (⟨133489457,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4475_0_0v (by simp) n4475_0_0t8
private theorem n4475_0_0j9 : SpanFeatureComponent (atomOwner ⟨4475,by decide⟩) 127 (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) (⟨133489457,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4475_0_0v (by simp) n4475_0_0t9
private theorem n4475_0_0j4 : SpanFeatureComponent (atomOwner ⟨4475,by decide⟩) 127 (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) (⟨133489457,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4475_valid endpointValue4476_valid endpointPass4475_4
private theorem n4475_0_0j10 : SpanFeatureComponent (atomOwner ⟨4475,by decide⟩) 127 (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) (⟨133489457,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4475_valid endpointValue4476_valid endpointPass4475_10
theorem atomReplay4475 : Numerics.SpanFeatureBounds (atomOwner ⟨4475,by decide⟩) (atomSpan ⟨4475,by decide⟩) (atomLeft ⟨4475,by decide⟩) (atomRight ⟨4475,by decide⟩) := by
  have hs : atomSpan ⟨4475,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4475,by decide⟩ = (⟨28833311863,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4475,by decide⟩ = (⟨133489457,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4475_0_0j0
  · exact n4475_0_0j1
  · exact n4475_0_0j2
  · exact n4475_0_0j3
  · exact n4475_0_0j4
  · exact n4475_0_0j5
  · exact n4475_0_0j6
  · exact n4475_0_0j7
  · exact n4475_0_0j8
  · exact n4475_0_0j9
  · exact n4475_0_0j10
private theorem n4476_0_0j0 : SpanFeatureComponent (atomOwner ⟨4476,by decide⟩) 127 (⟨133489457,209715200,by decide,by decide⟩ : ℚ) (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4476_0_0v (by simp) n4476_0_0t0
private theorem n4476_0_0j1 : SpanFeatureComponent (atomOwner ⟨4476,by decide⟩) 127 (⟨133489457,209715200,by decide,by decide⟩ : ℚ) (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4476_0_0v (by simp) n4476_0_0t1
private theorem n4476_0_0j2 : SpanFeatureComponent (atomOwner ⟨4476,by decide⟩) 127 (⟨133489457,209715200,by decide,by decide⟩ : ℚ) (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4476_0_0v (by simp) n4476_0_0t2
private theorem n4476_0_0j3 : SpanFeatureComponent (atomOwner ⟨4476,by decide⟩) 127 (⟨133489457,209715200,by decide,by decide⟩ : ℚ) (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4476_0_0v (by simp) n4476_0_0t3
private theorem n4476_0_0j5 : SpanFeatureComponent (atomOwner ⟨4476,by decide⟩) 127 (⟨133489457,209715200,by decide,by decide⟩ : ℚ) (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4476_0_0v (by simp) n4476_0_0t5
private theorem n4476_0_0j6 : SpanFeatureComponent (atomOwner ⟨4476,by decide⟩) 127 (⟨133489457,209715200,by decide,by decide⟩ : ℚ) (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4476_0_0v (fun _ => activeSpan127) n4476_0_0t6
private theorem n4476_0_0j7 : SpanFeatureComponent (atomOwner ⟨4476,by decide⟩) 127 (⟨133489457,209715200,by decide,by decide⟩ : ℚ) (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4476_0_0v (by simp) n4476_0_0t7
private theorem n4476_0_0j8 : SpanFeatureComponent (atomOwner ⟨4476,by decide⟩) 127 (⟨133489457,209715200,by decide,by decide⟩ : ℚ) (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4476_0_0v (by simp) n4476_0_0t8
private theorem n4476_0_0j9 : SpanFeatureComponent (atomOwner ⟨4476,by decide⟩) 127 (⟨133489457,209715200,by decide,by decide⟩ : ℚ) (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4476_0_0v (by simp) n4476_0_0t9
private theorem n4476_0_0j4 : SpanFeatureComponent (atomOwner ⟨4476,by decide⟩) 127 (⟨133489457,209715200,by decide,by decide⟩ : ℚ) (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4476_valid endpointValue4477_valid endpointPass4476_4
private theorem n4476_0_0j10 : SpanFeatureComponent (atomOwner ⟨4476,by decide⟩) 127 (⟨133489457,209715200,by decide,by decide⟩ : ℚ) (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4476_valid endpointValue4477_valid endpointPass4476_10
theorem atomReplay4476 : Numerics.SpanFeatureBounds (atomOwner ⟨4476,by decide⟩) (atomSpan ⟨4476,by decide⟩) (atomLeft ⟨4476,by decide⟩) (atomRight ⟨4476,by decide⟩) := by
  have hs : atomSpan ⟨4476,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4476,by decide⟩ = (⟨133489457,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4476,by decide⟩ = (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4476_0_0j0
  · exact n4476_0_0j1
  · exact n4476_0_0j2
  · exact n4476_0_0j3
  · exact n4476_0_0j4
  · exact n4476_0_0j5
  · exact n4476_0_0j6
  · exact n4476_0_0j7
  · exact n4476_0_0j8
  · exact n4476_0_0j9
  · exact n4476_0_0j10
private theorem n4477_0_0j0 : SpanFeatureComponent (atomOwner ⟨4477,by decide⟩) 127 (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) (⟨90107957,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4477_0_0v (by simp) n4477_0_0t0
private theorem n4477_0_0j1 : SpanFeatureComponent (atomOwner ⟨4477,by decide⟩) 127 (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) (⟨90107957,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4477_0_0v (by simp) n4477_0_0t1
private theorem n4477_0_0j2 : SpanFeatureComponent (atomOwner ⟨4477,by decide⟩) 127 (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) (⟨90107957,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4477_0_0v (by simp) n4477_0_0t2
private theorem n4477_0_0j3 : SpanFeatureComponent (atomOwner ⟨4477,by decide⟩) 127 (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) (⟨90107957,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4477_0_0v (by simp) n4477_0_0t3
private theorem n4477_0_0j5 : SpanFeatureComponent (atomOwner ⟨4477,by decide⟩) 127 (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) (⟨90107957,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4477_0_0v (by simp) n4477_0_0t5
private theorem n4477_0_0j6 : SpanFeatureComponent (atomOwner ⟨4477,by decide⟩) 127 (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) (⟨90107957,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4477_0_0v (fun _ => activeSpan127) n4477_0_0t6
private theorem n4477_0_0j7 : SpanFeatureComponent (atomOwner ⟨4477,by decide⟩) 127 (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) (⟨90107957,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4477_0_0v (by simp) n4477_0_0t7
private theorem n4477_0_0j8 : SpanFeatureComponent (atomOwner ⟨4477,by decide⟩) 127 (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) (⟨90107957,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4477_0_0v (by simp) n4477_0_0t8
private theorem n4477_0_0j9 : SpanFeatureComponent (atomOwner ⟨4477,by decide⟩) 127 (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) (⟨90107957,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4477_0_0v (by simp) n4477_0_0t9
private theorem n4477_0_0j4 : SpanFeatureComponent (atomOwner ⟨4477,by decide⟩) 127 (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) (⟨90107957,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4477_valid endpointValue4478_valid endpointPass4477_4
private theorem n4477_0_0j10 : SpanFeatureComponent (atomOwner ⟨4477,by decide⟩) 127 (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) (⟨90107957,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4477_valid endpointValue4478_valid endpointPass4477_10
theorem atomReplay4477 : Numerics.SpanFeatureBounds (atomOwner ⟨4477,by decide⟩) (atomSpan ⟨4477,by decide⟩) (atomLeft ⟨4477,by decide⟩) (atomRight ⟨4477,by decide⟩) := by
  have hs : atomSpan ⟨4477,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4477,by decide⟩ = (⟨28834134173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4477,by decide⟩ = (⟨90107957,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4477_0_0j0
  · exact n4477_0_0j1
  · exact n4477_0_0j2
  · exact n4477_0_0j3
  · exact n4477_0_0j4
  · exact n4477_0_0j5
  · exact n4477_0_0j6
  · exact n4477_0_0j7
  · exact n4477_0_0j8
  · exact n4477_0_0j9
  · exact n4477_0_0j10
private theorem n4478_0_0j0 : SpanFeatureComponent (atomOwner ⟨4478,by decide⟩) 127 (⟨90107957,141557760,by decide,by decide⟩ : ℚ) (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4478_0_0v (by simp) n4478_0_0t0
private theorem n4478_0_0j1 : SpanFeatureComponent (atomOwner ⟨4478,by decide⟩) 127 (⟨90107957,141557760,by decide,by decide⟩ : ℚ) (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4478_0_0v (by simp) n4478_0_0t1
private theorem n4478_0_0j2 : SpanFeatureComponent (atomOwner ⟨4478,by decide⟩) 127 (⟨90107957,141557760,by decide,by decide⟩ : ℚ) (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4478_0_0v (by simp) n4478_0_0t2
private theorem n4478_0_0j3 : SpanFeatureComponent (atomOwner ⟨4478,by decide⟩) 127 (⟨90107957,141557760,by decide,by decide⟩ : ℚ) (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4478_0_0v (by simp) n4478_0_0t3
private theorem n4478_0_0j5 : SpanFeatureComponent (atomOwner ⟨4478,by decide⟩) 127 (⟨90107957,141557760,by decide,by decide⟩ : ℚ) (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4478_0_0v (by simp) n4478_0_0t5
private theorem n4478_0_0j6 : SpanFeatureComponent (atomOwner ⟨4478,by decide⟩) 127 (⟨90107957,141557760,by decide,by decide⟩ : ℚ) (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4478_0_0v (fun _ => activeSpan127) n4478_0_0t6
private theorem n4478_0_0j7 : SpanFeatureComponent (atomOwner ⟨4478,by decide⟩) 127 (⟨90107957,141557760,by decide,by decide⟩ : ℚ) (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4478_0_0v (by simp) n4478_0_0t7
private theorem n4478_0_0j8 : SpanFeatureComponent (atomOwner ⟨4478,by decide⟩) 127 (⟨90107957,141557760,by decide,by decide⟩ : ℚ) (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4478_0_0v (by simp) n4478_0_0t8
private theorem n4478_0_0j9 : SpanFeatureComponent (atomOwner ⟨4478,by decide⟩) 127 (⟨90107957,141557760,by decide,by decide⟩ : ℚ) (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4478_0_0v (by simp) n4478_0_0t9
private theorem n4478_0_0j4 : SpanFeatureComponent (atomOwner ⟨4478,by decide⟩) 127 (⟨90107957,141557760,by decide,by decide⟩ : ℚ) (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4478_valid endpointValue4479_valid endpointPass4478_4
private theorem n4478_0_0j10 : SpanFeatureComponent (atomOwner ⟨4478,by decide⟩) 127 (⟨90107957,141557760,by decide,by decide⟩ : ℚ) (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4478_valid endpointValue4479_valid endpointPass4478_10
theorem atomReplay4478 : Numerics.SpanFeatureBounds (atomOwner ⟨4478,by decide⟩) (atomSpan ⟨4478,by decide⟩) (atomLeft ⟨4478,by decide⟩) (atomRight ⟨4478,by decide⟩) := by
  have hs : atomSpan ⟨4478,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4478,by decide⟩ = (⟨90107957,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4478,by decide⟩ = (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4478_0_0j0
  · exact n4478_0_0j1
  · exact n4478_0_0j2
  · exact n4478_0_0j3
  · exact n4478_0_0j4
  · exact n4478_0_0j5
  · exact n4478_0_0j6
  · exact n4478_0_0j7
  · exact n4478_0_0j8
  · exact n4478_0_0j9
  · exact n4478_0_0j10
private theorem n4479_0_0j0 : SpanFeatureComponent (atomOwner ⟨4479,by decide⟩) 127 (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4479_0_0v (by simp) n4479_0_0t0
private theorem n4479_0_0j1 : SpanFeatureComponent (atomOwner ⟨4479,by decide⟩) 127 (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4479_0_0v (by simp) n4479_0_0t1
private theorem n4479_0_0j2 : SpanFeatureComponent (atomOwner ⟨4479,by decide⟩) 127 (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4479_0_0v (by simp) n4479_0_0t2
private theorem n4479_0_0j3 : SpanFeatureComponent (atomOwner ⟨4479,by decide⟩) 127 (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4479_0_0v (by simp) n4479_0_0t3
private theorem n4479_0_0j5 : SpanFeatureComponent (atomOwner ⟨4479,by decide⟩) 127 (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4479_0_0v (by simp) n4479_0_0t5
private theorem n4479_0_0j6 : SpanFeatureComponent (atomOwner ⟨4479,by decide⟩) 127 (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4479_0_0v (fun _ => activeSpan127) n4479_0_0t6
private theorem n4479_0_0j7 : SpanFeatureComponent (atomOwner ⟨4479,by decide⟩) 127 (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4479_0_0v (by simp) n4479_0_0t7
private theorem n4479_0_0j8 : SpanFeatureComponent (atomOwner ⟨4479,by decide⟩) 127 (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4479_0_0v (by simp) n4479_0_0t8
private theorem n4479_0_0j9 : SpanFeatureComponent (atomOwner ⟨4479,by decide⟩) 127 (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4479_0_0v (by simp) n4479_0_0t9
private theorem n4479_0_0j4 : SpanFeatureComponent (atomOwner ⟨4479,by decide⟩) 127 (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4479_valid endpointValue4480_valid endpointPass4479_4
private theorem n4479_0_0j10 : SpanFeatureComponent (atomOwner ⟨4479,by decide⟩) 127 (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4479_valid endpointValue4480_valid endpointPass4479_10
theorem atomReplay4479 : Numerics.SpanFeatureBounds (atomOwner ⟨4479,by decide⟩) (atomSpan ⟨4479,by decide⟩) (atomLeft ⟨4479,by decide⟩) (atomRight ⟨4479,by decide⟩) := by
  have hs : atomSpan ⟨4479,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4479,by decide⟩ = (⟨1067961441,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4479,by decide⟩ = (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4479_0_0j0
  · exact n4479_0_0j1
  · exact n4479_0_0j2
  · exact n4479_0_0j3
  · exact n4479_0_0j4
  · exact n4479_0_0j5
  · exact n4479_0_0j6
  · exact n4479_0_0j7
  · exact n4479_0_0j8
  · exact n4479_0_0j9
  · exact n4479_0_0j10

theorem replayPart139 : CoversIndices AtomReplayed 4448 4480 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4448 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4448
  · intro h
    exact atomReplay4449
  · intro h
    exact atomReplay4450
  · intro h
    exact atomReplay4451
  · intro h
    exact atomReplay4452
  · intro h
    exact atomReplay4453
  · intro h
    exact atomReplay4454
  · intro h
    exact atomReplay4455
  · intro h
    exact atomReplay4456
  · intro h
    exact atomReplay4457
  · intro h
    exact atomReplay4458
  · intro h
    exact atomReplay4459
  · intro h
    exact atomReplay4460
  · intro h
    exact atomReplay4461
  · intro h
    exact atomReplay4462
  · intro h
    exact atomReplay4463
  · intro h
    exact atomReplay4464
  · intro h
    exact atomReplay4465
  · intro h
    exact atomReplay4466
  · intro h
    exact atomReplay4467
  · intro h
    exact atomReplay4468
  · intro h
    exact atomReplay4469
  · intro h
    exact atomReplay4470
  · intro h
    exact atomReplay4471
  · intro h
    exact atomReplay4472
  · intro h
    exact atomReplay4473
  · intro h
    exact atomReplay4474
  · intro h
    exact atomReplay4475
  · intro h
    exact atomReplay4476
  · intro h
    exact atomReplay4477
  · intro h
    exact atomReplay4478
  · intro h
    exact atomReplay4479
end Frankl.CertificateFeature
