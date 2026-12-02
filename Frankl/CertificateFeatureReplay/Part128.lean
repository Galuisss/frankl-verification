import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part128
import Frankl.CertificateFeatureReplay.Part126
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4096_0_0j0 : SpanFeatureComponent (atomOwner ⟨4096,by decide⟩) 126 (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) (⟨56116727,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4096_0_0v (by simp) n4096_0_0t0
private theorem n4096_0_0j1 : SpanFeatureComponent (atomOwner ⟨4096,by decide⟩) 126 (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) (⟨56116727,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4096_0_0v (by simp) n4096_0_0t1
private theorem n4096_0_0j2 : SpanFeatureComponent (atomOwner ⟨4096,by decide⟩) 126 (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) (⟨56116727,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4096_0_0v (by simp) n4096_0_0t2
private theorem n4096_0_0j3 : SpanFeatureComponent (atomOwner ⟨4096,by decide⟩) 126 (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) (⟨56116727,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4096_0_0v (by simp) n4096_0_0t3
private theorem n4096_0_0j5 : SpanFeatureComponent (atomOwner ⟨4096,by decide⟩) 126 (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) (⟨56116727,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4096_0_0v (by simp) n4096_0_0t5
private theorem n4096_0_0j6 : SpanFeatureComponent (atomOwner ⟨4096,by decide⟩) 126 (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) (⟨56116727,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4096_0_0v (fun _ => activeSpan126) n4096_0_0t6
private theorem n4096_0_0j7 : SpanFeatureComponent (atomOwner ⟨4096,by decide⟩) 126 (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) (⟨56116727,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4096_0_0v (by simp) n4096_0_0t7
private theorem n4096_0_0j8 : SpanFeatureComponent (atomOwner ⟨4096,by decide⟩) 126 (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) (⟨56116727,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4096_0_0v (by simp) n4096_0_0t8
private theorem n4096_0_0j9 : SpanFeatureComponent (atomOwner ⟨4096,by decide⟩) 126 (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) (⟨56116727,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4096_0_0v (by simp) n4096_0_0t9
private theorem n4096_0_0j4 : SpanFeatureComponent (atomOwner ⟨4096,by decide⟩) 126 (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) (⟨56116727,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4096_valid endpointValue4097_valid endpointPass4096_4
private theorem n4096_0_0j10 : SpanFeatureComponent (atomOwner ⟨4096,by decide⟩) 126 (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) (⟨56116727,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4096_valid endpointValue4097_valid endpointPass4096_10
theorem atomReplay4096 : Numerics.SpanFeatureBounds (atomOwner ⟨4096,by decide⟩) (atomSpan ⟨4096,by decide⟩) (atomLeft ⟨4096,by decide⟩) (atomRight ⟨4096,by decide⟩) := by
  have hs : atomSpan ⟨4096,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4096,by decide⟩ = (⟨28731441257,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4096,by decide⟩ = (⟨56116727,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4096_0_0j0
  · exact n4096_0_0j1
  · exact n4096_0_0j2
  · exact n4096_0_0j3
  · exact n4096_0_0j4
  · exact n4096_0_0j5
  · exact n4096_0_0j6
  · exact n4096_0_0j7
  · exact n4096_0_0j8
  · exact n4096_0_0j9
  · exact n4096_0_0j10
private theorem n4097_0_0j0 : SpanFeatureComponent (atomOwner ⟨4097,by decide⟩) 126 (⟨56116727,88473600,by decide,by decide⟩ : ℚ) (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4097_0_0v (by simp) n4097_0_0t0
private theorem n4097_0_0j1 : SpanFeatureComponent (atomOwner ⟨4097,by decide⟩) 126 (⟨56116727,88473600,by decide,by decide⟩ : ℚ) (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4097_0_0v (by simp) n4097_0_0t1
private theorem n4097_0_0j2 : SpanFeatureComponent (atomOwner ⟨4097,by decide⟩) 126 (⟨56116727,88473600,by decide,by decide⟩ : ℚ) (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4097_0_0v (by simp) n4097_0_0t2
private theorem n4097_0_0j3 : SpanFeatureComponent (atomOwner ⟨4097,by decide⟩) 126 (⟨56116727,88473600,by decide,by decide⟩ : ℚ) (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4097_0_0v (by simp) n4097_0_0t3
private theorem n4097_0_0j5 : SpanFeatureComponent (atomOwner ⟨4097,by decide⟩) 126 (⟨56116727,88473600,by decide,by decide⟩ : ℚ) (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4097_0_0v (by simp) n4097_0_0t5
private theorem n4097_0_0j6 : SpanFeatureComponent (atomOwner ⟨4097,by decide⟩) 126 (⟨56116727,88473600,by decide,by decide⟩ : ℚ) (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4097_0_0v (fun _ => activeSpan126) n4097_0_0t6
private theorem n4097_0_0j7 : SpanFeatureComponent (atomOwner ⟨4097,by decide⟩) 126 (⟨56116727,88473600,by decide,by decide⟩ : ℚ) (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4097_0_0v (by simp) n4097_0_0t7
private theorem n4097_0_0j8 : SpanFeatureComponent (atomOwner ⟨4097,by decide⟩) 126 (⟨56116727,88473600,by decide,by decide⟩ : ℚ) (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4097_0_0v (by simp) n4097_0_0t8
private theorem n4097_0_0j9 : SpanFeatureComponent (atomOwner ⟨4097,by decide⟩) 126 (⟨56116727,88473600,by decide,by decide⟩ : ℚ) (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4097_0_0v (by simp) n4097_0_0t9
private theorem n4097_0_0j4 : SpanFeatureComponent (atomOwner ⟨4097,by decide⟩) 126 (⟨56116727,88473600,by decide,by decide⟩ : ℚ) (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4097_valid endpointValue4098_valid endpointPass4097_4
private theorem n4097_0_0j10 : SpanFeatureComponent (atomOwner ⟨4097,by decide⟩) 126 (⟨56116727,88473600,by decide,by decide⟩ : ℚ) (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4097_valid endpointValue4098_valid endpointPass4097_10
theorem atomReplay4097 : Numerics.SpanFeatureBounds (atomOwner ⟨4097,by decide⟩) (atomSpan ⟨4097,by decide⟩) (atomLeft ⟨4097,by decide⟩) (atomRight ⟨4097,by decide⟩) := by
  have hs : atomSpan ⟨4097,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4097,by decide⟩ = (⟨56116727,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4097,by decide⟩ = (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4097_0_0j0
  · exact n4097_0_0j1
  · exact n4097_0_0j2
  · exact n4097_0_0j3
  · exact n4097_0_0j4
  · exact n4097_0_0j5
  · exact n4097_0_0j6
  · exact n4097_0_0j7
  · exact n4097_0_0j8
  · exact n4097_0_0j9
  · exact n4097_0_0j10
private theorem n4098_0_0j0 : SpanFeatureComponent (atomOwner ⟨4098,by decide⟩) 126 (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4098_0_0v (by simp) n4098_0_0t0
private theorem n4098_0_0j1 : SpanFeatureComponent (atomOwner ⟨4098,by decide⟩) 126 (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4098_0_0v (by simp) n4098_0_0t1
private theorem n4098_0_0j2 : SpanFeatureComponent (atomOwner ⟨4098,by decide⟩) 126 (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4098_0_0v (by simp) n4098_0_0t2
private theorem n4098_0_0j3 : SpanFeatureComponent (atomOwner ⟨4098,by decide⟩) 126 (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4098_0_0v (by simp) n4098_0_0t3
private theorem n4098_0_0j5 : SpanFeatureComponent (atomOwner ⟨4098,by decide⟩) 126 (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4098_0_0v (by simp) n4098_0_0t5
private theorem n4098_0_0j6 : SpanFeatureComponent (atomOwner ⟨4098,by decide⟩) 126 (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4098_0_0v (fun _ => activeSpan126) n4098_0_0t6
private theorem n4098_0_0j7 : SpanFeatureComponent (atomOwner ⟨4098,by decide⟩) 126 (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4098_0_0v (by simp) n4098_0_0t7
private theorem n4098_0_0j8 : SpanFeatureComponent (atomOwner ⟨4098,by decide⟩) 126 (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4098_0_0v (by simp) n4098_0_0t8
private theorem n4098_0_0j9 : SpanFeatureComponent (atomOwner ⟨4098,by decide⟩) 126 (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4098_0_0v (by simp) n4098_0_0t9
private theorem n4098_0_0j4 : SpanFeatureComponent (atomOwner ⟨4098,by decide⟩) 126 (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4098_valid endpointValue4099_valid endpointPass4098_4
private theorem n4098_0_0j10 : SpanFeatureComponent (atomOwner ⟨4098,by decide⟩) 126 (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4098_valid endpointValue4099_valid endpointPass4098_10
theorem atomReplay4098 : Numerics.SpanFeatureBounds (atomOwner ⟨4098,by decide⟩) (atomSpan ⟨4098,by decide⟩) (atomLeft ⟨4098,by decide⟩) (atomRight ⟨4098,by decide⟩) := by
  have hs : atomSpan ⟨4098,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4098,by decide⟩ = (⟨1064151333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4098,by decide⟩ = (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4098_0_0j0
  · exact n4098_0_0j1
  · exact n4098_0_0j2
  · exact n4098_0_0j3
  · exact n4098_0_0j4
  · exact n4098_0_0j5
  · exact n4098_0_0j6
  · exact n4098_0_0j7
  · exact n4098_0_0j8
  · exact n4098_0_0j9
  · exact n4098_0_0j10
private theorem n4099_0_0j0 : SpanFeatureComponent (atomOwner ⟨4099,by decide⟩) 126 (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4099_0_0v (by simp) n4099_0_0t0
private theorem n4099_0_0j1 : SpanFeatureComponent (atomOwner ⟨4099,by decide⟩) 126 (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4099_0_0v (by simp) n4099_0_0t1
private theorem n4099_0_0j2 : SpanFeatureComponent (atomOwner ⟨4099,by decide⟩) 126 (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4099_0_0v (by simp) n4099_0_0t2
private theorem n4099_0_0j3 : SpanFeatureComponent (atomOwner ⟨4099,by decide⟩) 126 (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4099_0_0v (by simp) n4099_0_0t3
private theorem n4099_0_0j5 : SpanFeatureComponent (atomOwner ⟨4099,by decide⟩) 126 (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4099_0_0v (by simp) n4099_0_0t5
private theorem n4099_0_0j6 : SpanFeatureComponent (atomOwner ⟨4099,by decide⟩) 126 (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4099_0_0v (fun _ => activeSpan126) n4099_0_0t6
private theorem n4099_0_0j7 : SpanFeatureComponent (atomOwner ⟨4099,by decide⟩) 126 (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4099_0_0v (by simp) n4099_0_0t7
private theorem n4099_0_0j8 : SpanFeatureComponent (atomOwner ⟨4099,by decide⟩) 126 (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4099_0_0v (by simp) n4099_0_0t8
private theorem n4099_0_0j9 : SpanFeatureComponent (atomOwner ⟨4099,by decide⟩) 126 (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4099_0_0v (by simp) n4099_0_0t9
private theorem n4099_0_0j4 : SpanFeatureComponent (atomOwner ⟨4099,by decide⟩) 126 (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4099_valid endpointValue4100_valid endpointPass4099_4
private theorem n4099_0_0j10 : SpanFeatureComponent (atomOwner ⟨4099,by decide⟩) 126 (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4099_valid endpointValue4100_valid endpointPass4099_10
theorem atomReplay4099 : Numerics.SpanFeatureBounds (atomOwner ⟨4099,by decide⟩) (atomSpan ⟨4099,by decide⟩) (atomLeft ⟨4099,by decide⟩) (atomRight ⟨4099,by decide⟩) := by
  have hs : atomSpan ⟨4099,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4099,by decide⟩ = (⟨3591550819,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4099,by decide⟩ = (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4099_0_0j0
  · exact n4099_0_0j1
  · exact n4099_0_0j2
  · exact n4099_0_0j3
  · exact n4099_0_0j4
  · exact n4099_0_0j5
  · exact n4099_0_0j6
  · exact n4099_0_0j7
  · exact n4099_0_0j8
  · exact n4099_0_0j9
  · exact n4099_0_0j10
private theorem n4100_0_0j0 : SpanFeatureComponent (atomOwner ⟨4100,by decide⟩) 126 (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) (⟨16627919,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4100_0_0v (by simp) n4100_0_0t0
private theorem n4100_0_0j1 : SpanFeatureComponent (atomOwner ⟨4100,by decide⟩) 126 (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) (⟨16627919,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4100_0_0v (by simp) n4100_0_0t1
private theorem n4100_0_0j2 : SpanFeatureComponent (atomOwner ⟨4100,by decide⟩) 126 (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) (⟨16627919,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4100_0_0v (by simp) n4100_0_0t2
private theorem n4100_0_0j3 : SpanFeatureComponent (atomOwner ⟨4100,by decide⟩) 126 (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) (⟨16627919,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4100_0_0v (by simp) n4100_0_0t3
private theorem n4100_0_0j5 : SpanFeatureComponent (atomOwner ⟨4100,by decide⟩) 126 (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) (⟨16627919,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4100_0_0v (by simp) n4100_0_0t5
private theorem n4100_0_0j6 : SpanFeatureComponent (atomOwner ⟨4100,by decide⟩) 126 (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) (⟨16627919,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4100_0_0v (fun _ => activeSpan126) n4100_0_0t6
private theorem n4100_0_0j7 : SpanFeatureComponent (atomOwner ⟨4100,by decide⟩) 126 (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) (⟨16627919,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4100_0_0v (by simp) n4100_0_0t7
private theorem n4100_0_0j8 : SpanFeatureComponent (atomOwner ⟨4100,by decide⟩) 126 (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) (⟨16627919,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4100_0_0v (by simp) n4100_0_0t8
private theorem n4100_0_0j9 : SpanFeatureComponent (atomOwner ⟨4100,by decide⟩) 126 (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) (⟨16627919,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4100_0_0v (by simp) n4100_0_0t9
private theorem n4100_0_0j4 : SpanFeatureComponent (atomOwner ⟨4100,by decide⟩) 126 (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) (⟨16627919,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4100_valid endpointValue4101_valid endpointPass4100_4
private theorem n4100_0_0j10 : SpanFeatureComponent (atomOwner ⟨4100,by decide⟩) 126 (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) (⟨16627919,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4100_valid endpointValue4101_valid endpointPass4100_10
theorem atomReplay4100 : Numerics.SpanFeatureBounds (atomOwner ⟨4100,by decide⟩) (atomSpan ⟨4100,by decide⟩) (atomLeft ⟨4100,by decide⟩) (atomRight ⟨4100,by decide⟩) := by
  have hs : atomSpan ⟨4100,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4100,by decide⟩ = (⟨28732725901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4100,by decide⟩ = (⟨16627919,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4100_0_0j0
  · exact n4100_0_0j1
  · exact n4100_0_0j2
  · exact n4100_0_0j3
  · exact n4100_0_0j4
  · exact n4100_0_0j5
  · exact n4100_0_0j6
  · exact n4100_0_0j7
  · exact n4100_0_0j8
  · exact n4100_0_0j9
  · exact n4100_0_0j10
private theorem n4101_0_0j0 : SpanFeatureComponent (atomOwner ⟨4101,by decide⟩) 126 (⟨16627919,26214400,by decide,by decide⟩ : ℚ) (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4101_0_0v (by simp) n4101_0_0t0
private theorem n4101_0_0j1 : SpanFeatureComponent (atomOwner ⟨4101,by decide⟩) 126 (⟨16627919,26214400,by decide,by decide⟩ : ℚ) (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4101_0_0v (by simp) n4101_0_0t1
private theorem n4101_0_0j2 : SpanFeatureComponent (atomOwner ⟨4101,by decide⟩) 126 (⟨16627919,26214400,by decide,by decide⟩ : ℚ) (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4101_0_0v (by simp) n4101_0_0t2
private theorem n4101_0_0j3 : SpanFeatureComponent (atomOwner ⟨4101,by decide⟩) 126 (⟨16627919,26214400,by decide,by decide⟩ : ℚ) (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4101_0_0v (by simp) n4101_0_0t3
private theorem n4101_0_0j5 : SpanFeatureComponent (atomOwner ⟨4101,by decide⟩) 126 (⟨16627919,26214400,by decide,by decide⟩ : ℚ) (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4101_0_0v (by simp) n4101_0_0t5
private theorem n4101_0_0j6 : SpanFeatureComponent (atomOwner ⟨4101,by decide⟩) 126 (⟨16627919,26214400,by decide,by decide⟩ : ℚ) (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4101_0_0v (fun _ => activeSpan126) n4101_0_0t6
private theorem n4101_0_0j7 : SpanFeatureComponent (atomOwner ⟨4101,by decide⟩) 126 (⟨16627919,26214400,by decide,by decide⟩ : ℚ) (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4101_0_0v (by simp) n4101_0_0t7
private theorem n4101_0_0j8 : SpanFeatureComponent (atomOwner ⟨4101,by decide⟩) 126 (⟨16627919,26214400,by decide,by decide⟩ : ℚ) (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4101_0_0v (by simp) n4101_0_0t8
private theorem n4101_0_0j9 : SpanFeatureComponent (atomOwner ⟨4101,by decide⟩) 126 (⟨16627919,26214400,by decide,by decide⟩ : ℚ) (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4101_0_0v (by simp) n4101_0_0t9
private theorem n4101_0_0j4 : SpanFeatureComponent (atomOwner ⟨4101,by decide⟩) 126 (⟨16627919,26214400,by decide,by decide⟩ : ℚ) (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4101_valid endpointValue4102_valid endpointPass4101_4
private theorem n4101_0_0j10 : SpanFeatureComponent (atomOwner ⟨4101,by decide⟩) 126 (⟨16627919,26214400,by decide,by decide⟩ : ℚ) (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4101_valid endpointValue4102_valid endpointPass4101_10
theorem atomReplay4101 : Numerics.SpanFeatureBounds (atomOwner ⟨4101,by decide⟩) (atomSpan ⟨4101,by decide⟩) (atomLeft ⟨4101,by decide⟩) (atomRight ⟨4101,by decide⟩) := by
  have hs : atomSpan ⟨4101,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4101,by decide⟩ = (⟨16627919,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4101,by decide⟩ = (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4101_0_0j0
  · exact n4101_0_0j1
  · exact n4101_0_0j2
  · exact n4101_0_0j3
  · exact n4101_0_0j4
  · exact n4101_0_0j5
  · exact n4101_0_0j6
  · exact n4101_0_0j7
  · exact n4101_0_0j8
  · exact n4101_0_0j9
  · exact n4101_0_0j10
private theorem n4102_0_0j0 : SpanFeatureComponent (atomOwner ⟨4102,by decide⟩) 126 (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4102_0_0v (by simp) n4102_0_0t0
private theorem n4102_0_0j1 : SpanFeatureComponent (atomOwner ⟨4102,by decide⟩) 126 (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4102_0_0v (by simp) n4102_0_0t1
private theorem n4102_0_0j2 : SpanFeatureComponent (atomOwner ⟨4102,by decide⟩) 126 (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4102_0_0v (by simp) n4102_0_0t2
private theorem n4102_0_0j3 : SpanFeatureComponent (atomOwner ⟨4102,by decide⟩) 126 (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4102_0_0v (by simp) n4102_0_0t3
private theorem n4102_0_0j5 : SpanFeatureComponent (atomOwner ⟨4102,by decide⟩) 126 (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4102_0_0v (by simp) n4102_0_0t5
private theorem n4102_0_0j6 : SpanFeatureComponent (atomOwner ⟨4102,by decide⟩) 126 (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4102_0_0v (fun _ => activeSpan126) n4102_0_0t6
private theorem n4102_0_0j7 : SpanFeatureComponent (atomOwner ⟨4102,by decide⟩) 126 (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4102_0_0v (by simp) n4102_0_0t7
private theorem n4102_0_0j8 : SpanFeatureComponent (atomOwner ⟨4102,by decide⟩) 126 (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4102_0_0v (by simp) n4102_0_0t8
private theorem n4102_0_0j9 : SpanFeatureComponent (atomOwner ⟨4102,by decide⟩) 126 (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4102_0_0v (by simp) n4102_0_0t9
private theorem n4102_0_0j4 : SpanFeatureComponent (atomOwner ⟨4102,by decide⟩) 126 (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4102_valid endpointValue4103_valid endpointPass4102_4
private theorem n4102_0_0j10 : SpanFeatureComponent (atomOwner ⟨4102,by decide⟩) 126 (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4102_valid endpointValue4103_valid endpointPass4102_10
theorem atomReplay4102 : Numerics.SpanFeatureBounds (atomOwner ⟨4102,by decide⟩) (atomSpan ⟨4102,by decide⟩) (atomLeft ⟨4102,by decide⟩) (atomRight ⟨4102,by decide⟩) := by
  have hs : atomSpan ⟨4102,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4102,by decide⟩ = (⟨28733360939,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4102,by decide⟩ = (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4102_0_0j0
  · exact n4102_0_0j1
  · exact n4102_0_0j2
  · exact n4102_0_0j3
  · exact n4102_0_0j4
  · exact n4102_0_0j5
  · exact n4102_0_0j6
  · exact n4102_0_0j7
  · exact n4102_0_0j8
  · exact n4102_0_0j9
  · exact n4102_0_0j10
private theorem n4103_0_0j0 : SpanFeatureComponent (atomOwner ⟨4103,by decide⟩) 126 (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4103_0_0v (by simp) n4103_0_0t0
private theorem n4103_0_0j1 : SpanFeatureComponent (atomOwner ⟨4103,by decide⟩) 126 (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4103_0_0v (by simp) n4103_0_0t1
private theorem n4103_0_0j2 : SpanFeatureComponent (atomOwner ⟨4103,by decide⟩) 126 (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4103_0_0v (by simp) n4103_0_0t2
private theorem n4103_0_0j3 : SpanFeatureComponent (atomOwner ⟨4103,by decide⟩) 126 (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4103_0_0v (by simp) n4103_0_0t3
private theorem n4103_0_0j5 : SpanFeatureComponent (atomOwner ⟨4103,by decide⟩) 126 (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4103_0_0v (by simp) n4103_0_0t5
private theorem n4103_0_0j6 : SpanFeatureComponent (atomOwner ⟨4103,by decide⟩) 126 (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4103_0_0v (fun _ => activeSpan126) n4103_0_0t6
private theorem n4103_0_0j7 : SpanFeatureComponent (atomOwner ⟨4103,by decide⟩) 126 (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4103_0_0v (by simp) n4103_0_0t7
private theorem n4103_0_0j8 : SpanFeatureComponent (atomOwner ⟨4103,by decide⟩) 126 (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4103_0_0v (by simp) n4103_0_0t8
private theorem n4103_0_0j9 : SpanFeatureComponent (atomOwner ⟨4103,by decide⟩) 126 (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4103_0_0v (by simp) n4103_0_0t9
private theorem n4103_0_0j4 : SpanFeatureComponent (atomOwner ⟨4103,by decide⟩) 126 (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4103_valid endpointValue4104_valid endpointPass4103_4
private theorem n4103_0_0j10 : SpanFeatureComponent (atomOwner ⟨4103,by decide⟩) 126 (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4103_valid endpointValue4104_valid endpointPass4103_10
theorem atomReplay4103 : Numerics.SpanFeatureBounds (atomOwner ⟨4103,by decide⟩) (atomSpan ⟨4103,by decide⟩) (atomLeft ⟨4103,by decide⟩) (atomRight ⟨4103,by decide⟩) := by
  have hs : atomSpan ⟨4103,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4103,by decide⟩ = (⟨3591709577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4103,by decide⟩ = (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4103_0_0j0
  · exact n4103_0_0j1
  · exact n4103_0_0j2
  · exact n4103_0_0j3
  · exact n4103_0_0j4
  · exact n4103_0_0j5
  · exact n4103_0_0j6
  · exact n4103_0_0j7
  · exact n4103_0_0j8
  · exact n4103_0_0j9
  · exact n4103_0_0j10
private theorem n4104_0_0j0 : SpanFeatureComponent (atomOwner ⟨4104,by decide⟩) 126 (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) (⟨7015211,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4104_0_0v (by simp) n4104_0_0t0
private theorem n4104_0_0j1 : SpanFeatureComponent (atomOwner ⟨4104,by decide⟩) 126 (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) (⟨7015211,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4104_0_0v (by simp) n4104_0_0t1
private theorem n4104_0_0j2 : SpanFeatureComponent (atomOwner ⟨4104,by decide⟩) 126 (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) (⟨7015211,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4104_0_0v (by simp) n4104_0_0t2
private theorem n4104_0_0j3 : SpanFeatureComponent (atomOwner ⟨4104,by decide⟩) 126 (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) (⟨7015211,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4104_0_0v (by simp) n4104_0_0t3
private theorem n4104_0_0j5 : SpanFeatureComponent (atomOwner ⟨4104,by decide⟩) 126 (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) (⟨7015211,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4104_0_0v (by simp) n4104_0_0t5
private theorem n4104_0_0j6 : SpanFeatureComponent (atomOwner ⟨4104,by decide⟩) 126 (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) (⟨7015211,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4104_0_0v (fun _ => activeSpan126) n4104_0_0t6
private theorem n4104_0_0j7 : SpanFeatureComponent (atomOwner ⟨4104,by decide⟩) 126 (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) (⟨7015211,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4104_0_0v (by simp) n4104_0_0t7
private theorem n4104_0_0j8 : SpanFeatureComponent (atomOwner ⟨4104,by decide⟩) 126 (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) (⟨7015211,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4104_0_0v (by simp) n4104_0_0t8
private theorem n4104_0_0j9 : SpanFeatureComponent (atomOwner ⟨4104,by decide⟩) 126 (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) (⟨7015211,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4104_0_0v (by simp) n4104_0_0t9
private theorem n4104_0_0j4 : SpanFeatureComponent (atomOwner ⟨4104,by decide⟩) 126 (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) (⟨7015211,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4104_valid endpointValue4105_valid endpointPass4104_4
private theorem n4104_0_0j10 : SpanFeatureComponent (atomOwner ⟨4104,by decide⟩) 126 (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) (⟨7015211,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4104_valid endpointValue4105_valid endpointPass4104_10
theorem atomReplay4104 : Numerics.SpanFeatureBounds (atomOwner ⟨4104,by decide⟩) (atomSpan ⟨4104,by decide⟩) (atomLeft ⟨4104,by decide⟩) (atomRight ⟨4104,by decide⟩) := by
  have hs : atomSpan ⟨4104,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4104,by decide⟩ = (⟨1064221891,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4104,by decide⟩ = (⟨7015211,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4104_0_0j0
  · exact n4104_0_0j1
  · exact n4104_0_0j2
  · exact n4104_0_0j3
  · exact n4104_0_0j4
  · exact n4104_0_0j5
  · exact n4104_0_0j6
  · exact n4104_0_0j7
  · exact n4104_0_0j8
  · exact n4104_0_0j9
  · exact n4104_0_0j10
private theorem n4105_0_0j0 : SpanFeatureComponent (atomOwner ⟨4105,by decide⟩) 126 (⟨7015211,11059200,by decide,by decide⟩ : ℚ) (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4105_0_0v (by simp) n4105_0_0t0
private theorem n4105_0_0j1 : SpanFeatureComponent (atomOwner ⟨4105,by decide⟩) 126 (⟨7015211,11059200,by decide,by decide⟩ : ℚ) (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4105_0_0v (by simp) n4105_0_0t1
private theorem n4105_0_0j2 : SpanFeatureComponent (atomOwner ⟨4105,by decide⟩) 126 (⟨7015211,11059200,by decide,by decide⟩ : ℚ) (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4105_0_0v (by simp) n4105_0_0t2
private theorem n4105_0_0j3 : SpanFeatureComponent (atomOwner ⟨4105,by decide⟩) 126 (⟨7015211,11059200,by decide,by decide⟩ : ℚ) (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4105_0_0v (by simp) n4105_0_0t3
private theorem n4105_0_0j5 : SpanFeatureComponent (atomOwner ⟨4105,by decide⟩) 126 (⟨7015211,11059200,by decide,by decide⟩ : ℚ) (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4105_0_0v (by simp) n4105_0_0t5
private theorem n4105_0_0j6 : SpanFeatureComponent (atomOwner ⟨4105,by decide⟩) 126 (⟨7015211,11059200,by decide,by decide⟩ : ℚ) (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4105_0_0v (fun _ => activeSpan126) n4105_0_0t6
private theorem n4105_0_0j7 : SpanFeatureComponent (atomOwner ⟨4105,by decide⟩) 126 (⟨7015211,11059200,by decide,by decide⟩ : ℚ) (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4105_0_0v (by simp) n4105_0_0t7
private theorem n4105_0_0j8 : SpanFeatureComponent (atomOwner ⟨4105,by decide⟩) 126 (⟨7015211,11059200,by decide,by decide⟩ : ℚ) (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4105_0_0v (by simp) n4105_0_0t8
private theorem n4105_0_0j9 : SpanFeatureComponent (atomOwner ⟨4105,by decide⟩) 126 (⟨7015211,11059200,by decide,by decide⟩ : ℚ) (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4105_0_0v (by simp) n4105_0_0t9
private theorem n4105_0_0j4 : SpanFeatureComponent (atomOwner ⟨4105,by decide⟩) 126 (⟨7015211,11059200,by decide,by decide⟩ : ℚ) (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4105_valid endpointValue4106_valid endpointPass4105_4
private theorem n4105_0_0j10 : SpanFeatureComponent (atomOwner ⟨4105,by decide⟩) 126 (⟨7015211,11059200,by decide,by decide⟩ : ℚ) (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4105_valid endpointValue4106_valid endpointPass4105_10
theorem atomReplay4105 : Numerics.SpanFeatureBounds (atomOwner ⟨4105,by decide⟩) (atomSpan ⟨4105,by decide⟩) (atomLeft ⟨4105,by decide⟩) (atomRight ⟨4105,by decide⟩) := by
  have hs : atomSpan ⟨4105,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4105,by decide⟩ = (⟨7015211,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4105,by decide⟩ = (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4105_0_0j0
  · exact n4105_0_0j1
  · exact n4105_0_0j2
  · exact n4105_0_0j3
  · exact n4105_0_0j4
  · exact n4105_0_0j5
  · exact n4105_0_0j6
  · exact n4105_0_0j7
  · exact n4105_0_0j8
  · exact n4105_0_0j9
  · exact n4105_0_0j10
private theorem n4106_0_0j0 : SpanFeatureComponent (atomOwner ⟨4106,by decide⟩) 126 (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) (⟨133032069,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4106_0_0v (by simp) n4106_0_0t0
private theorem n4106_0_0j1 : SpanFeatureComponent (atomOwner ⟨4106,by decide⟩) 126 (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) (⟨133032069,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4106_0_0v (by simp) n4106_0_0t1
private theorem n4106_0_0j2 : SpanFeatureComponent (atomOwner ⟨4106,by decide⟩) 126 (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) (⟨133032069,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4106_0_0v (by simp) n4106_0_0t2
private theorem n4106_0_0j3 : SpanFeatureComponent (atomOwner ⟨4106,by decide⟩) 126 (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) (⟨133032069,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4106_0_0v (by simp) n4106_0_0t3
private theorem n4106_0_0j5 : SpanFeatureComponent (atomOwner ⟨4106,by decide⟩) 126 (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) (⟨133032069,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4106_0_0v (by simp) n4106_0_0t5
private theorem n4106_0_0j6 : SpanFeatureComponent (atomOwner ⟨4106,by decide⟩) 126 (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) (⟨133032069,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4106_0_0v (fun _ => activeSpan126) n4106_0_0t6
private theorem n4106_0_0j7 : SpanFeatureComponent (atomOwner ⟨4106,by decide⟩) 126 (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) (⟨133032069,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4106_0_0v (by simp) n4106_0_0t7
private theorem n4106_0_0j8 : SpanFeatureComponent (atomOwner ⟨4106,by decide⟩) 126 (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) (⟨133032069,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4106_0_0v (by simp) n4106_0_0t8
private theorem n4106_0_0j9 : SpanFeatureComponent (atomOwner ⟨4106,by decide⟩) 126 (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) (⟨133032069,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4106_0_0v (by simp) n4106_0_0t9
private theorem n4106_0_0j4 : SpanFeatureComponent (atomOwner ⟨4106,by decide⟩) 126 (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) (⟨133032069,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4106_valid endpointValue4107_valid endpointPass4106_4
private theorem n4106_0_0j10 : SpanFeatureComponent (atomOwner ⟨4106,by decide⟩) 126 (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) (⟨133032069,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4106_valid endpointValue4107_valid endpointPass4106_10
theorem atomReplay4106 : Numerics.SpanFeatureBounds (atomOwner ⟨4106,by decide⟩) (atomSpan ⟨4106,by decide⟩) (atomLeft ⟨4106,by decide⟩) (atomRight ⟨4106,by decide⟩) := by
  have hs : atomSpan ⟨4106,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4106,by decide⟩ = (⟨28734616207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4106,by decide⟩ = (⟨133032069,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4106_0_0j0
  · exact n4106_0_0j1
  · exact n4106_0_0j2
  · exact n4106_0_0j3
  · exact n4106_0_0j4
  · exact n4106_0_0j5
  · exact n4106_0_0j6
  · exact n4106_0_0j7
  · exact n4106_0_0j8
  · exact n4106_0_0j9
  · exact n4106_0_0j10
private theorem n4107_0_0j0 : SpanFeatureComponent (atomOwner ⟨4107,by decide⟩) 126 (⟨133032069,209715200,by decide,by decide⟩ : ℚ) (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4107_0_0v (by simp) n4107_0_0t0
private theorem n4107_0_0j1 : SpanFeatureComponent (atomOwner ⟨4107,by decide⟩) 126 (⟨133032069,209715200,by decide,by decide⟩ : ℚ) (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4107_0_0v (by simp) n4107_0_0t1
private theorem n4107_0_0j2 : SpanFeatureComponent (atomOwner ⟨4107,by decide⟩) 126 (⟨133032069,209715200,by decide,by decide⟩ : ℚ) (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4107_0_0v (by simp) n4107_0_0t2
private theorem n4107_0_0j3 : SpanFeatureComponent (atomOwner ⟨4107,by decide⟩) 126 (⟨133032069,209715200,by decide,by decide⟩ : ℚ) (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4107_0_0v (by simp) n4107_0_0t3
private theorem n4107_0_0j5 : SpanFeatureComponent (atomOwner ⟨4107,by decide⟩) 126 (⟨133032069,209715200,by decide,by decide⟩ : ℚ) (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4107_0_0v (by simp) n4107_0_0t5
private theorem n4107_0_0j6 : SpanFeatureComponent (atomOwner ⟨4107,by decide⟩) 126 (⟨133032069,209715200,by decide,by decide⟩ : ℚ) (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4107_0_0v (fun _ => activeSpan126) n4107_0_0t6
private theorem n4107_0_0j7 : SpanFeatureComponent (atomOwner ⟨4107,by decide⟩) 126 (⟨133032069,209715200,by decide,by decide⟩ : ℚ) (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4107_0_0v (by simp) n4107_0_0t7
private theorem n4107_0_0j8 : SpanFeatureComponent (atomOwner ⟨4107,by decide⟩) 126 (⟨133032069,209715200,by decide,by decide⟩ : ℚ) (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4107_0_0v (by simp) n4107_0_0t8
private theorem n4107_0_0j9 : SpanFeatureComponent (atomOwner ⟨4107,by decide⟩) 126 (⟨133032069,209715200,by decide,by decide⟩ : ℚ) (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4107_0_0v (by simp) n4107_0_0t9
private theorem n4107_0_0j4 : SpanFeatureComponent (atomOwner ⟨4107,by decide⟩) 126 (⟨133032069,209715200,by decide,by decide⟩ : ℚ) (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4107_valid endpointValue4108_valid endpointPass4107_4
private theorem n4107_0_0j10 : SpanFeatureComponent (atomOwner ⟨4107,by decide⟩) 126 (⟨133032069,209715200,by decide,by decide⟩ : ℚ) (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4107_valid endpointValue4108_valid endpointPass4107_10
theorem atomReplay4107 : Numerics.SpanFeatureBounds (atomOwner ⟨4107,by decide⟩) (atomSpan ⟨4107,by decide⟩) (atomLeft ⟨4107,by decide⟩) (atomRight ⟨4107,by decide⟩) := by
  have hs : atomSpan ⟨4107,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4107,by decide⟩ = (⟨133032069,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4107,by decide⟩ = (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4107_0_0j0
  · exact n4107_0_0j1
  · exact n4107_0_0j2
  · exact n4107_0_0j3
  · exact n4107_0_0j4
  · exact n4107_0_0j5
  · exact n4107_0_0j6
  · exact n4107_0_0j7
  · exact n4107_0_0j8
  · exact n4107_0_0j9
  · exact n4107_0_0j10
private theorem n4108_0_0j0 : SpanFeatureComponent (atomOwner ⟨4108,by decide⟩) 126 (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) (⟨448992883,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4108_0_0v (by simp) n4108_0_0t0
private theorem n4108_0_0j1 : SpanFeatureComponent (atomOwner ⟨4108,by decide⟩) 126 (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) (⟨448992883,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4108_0_0v (by simp) n4108_0_0t1
private theorem n4108_0_0j2 : SpanFeatureComponent (atomOwner ⟨4108,by decide⟩) 126 (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) (⟨448992883,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4108_0_0v (by simp) n4108_0_0t2
private theorem n4108_0_0j3 : SpanFeatureComponent (atomOwner ⟨4108,by decide⟩) 126 (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) (⟨448992883,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4108_0_0v (by simp) n4108_0_0t3
private theorem n4108_0_0j5 : SpanFeatureComponent (atomOwner ⟨4108,by decide⟩) 126 (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) (⟨448992883,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4108_0_0v (by simp) n4108_0_0t5
private theorem n4108_0_0j6 : SpanFeatureComponent (atomOwner ⟨4108,by decide⟩) 126 (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) (⟨448992883,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4108_0_0v (fun _ => activeSpan126) n4108_0_0t6
private theorem n4108_0_0j7 : SpanFeatureComponent (atomOwner ⟨4108,by decide⟩) 126 (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) (⟨448992883,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4108_0_0v (by simp) n4108_0_0t7
private theorem n4108_0_0j8 : SpanFeatureComponent (atomOwner ⟨4108,by decide⟩) 126 (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) (⟨448992883,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4108_0_0v (by simp) n4108_0_0t8
private theorem n4108_0_0j9 : SpanFeatureComponent (atomOwner ⟨4108,by decide⟩) 126 (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) (⟨448992883,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4108_0_0v (by simp) n4108_0_0t9
private theorem n4108_0_0j4 : SpanFeatureComponent (atomOwner ⟨4108,by decide⟩) 126 (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) (⟨448992883,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4108_valid endpointValue4109_valid endpointPass4108_4
private theorem n4108_0_0j10 : SpanFeatureComponent (atomOwner ⟨4108,by decide⟩) 126 (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) (⟨448992883,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4108_valid endpointValue4109_valid endpointPass4108_10
theorem atomReplay4108 : Numerics.SpanFeatureBounds (atomOwner ⟨4108,by decide⟩) (atomSpan ⟨4108,by decide⟩) (atomLeft ⟨4108,by decide⟩) (atomRight ⟨4108,by decide⟩) := by
  have hs : atomSpan ⟨4108,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4108,by decide⟩ = (⟨28735236341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4108,by decide⟩ = (⟨448992883,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4108_0_0j0
  · exact n4108_0_0j1
  · exact n4108_0_0j2
  · exact n4108_0_0j3
  · exact n4108_0_0j4
  · exact n4108_0_0j5
  · exact n4108_0_0j6
  · exact n4108_0_0j7
  · exact n4108_0_0j8
  · exact n4108_0_0j9
  · exact n4108_0_0j10
private theorem n4109_0_0j0 : SpanFeatureComponent (atomOwner ⟨4109,by decide⟩) 126 (⟨448992883,707788800,by decide,by decide⟩ : ℚ) (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4109_0_0v (by simp) n4109_0_0t0
private theorem n4109_0_0j1 : SpanFeatureComponent (atomOwner ⟨4109,by decide⟩) 126 (⟨448992883,707788800,by decide,by decide⟩ : ℚ) (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4109_0_0v (by simp) n4109_0_0t1
private theorem n4109_0_0j2 : SpanFeatureComponent (atomOwner ⟨4109,by decide⟩) 126 (⟨448992883,707788800,by decide,by decide⟩ : ℚ) (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4109_0_0v (by simp) n4109_0_0t2
private theorem n4109_0_0j3 : SpanFeatureComponent (atomOwner ⟨4109,by decide⟩) 126 (⟨448992883,707788800,by decide,by decide⟩ : ℚ) (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4109_0_0v (by simp) n4109_0_0t3
private theorem n4109_0_0j5 : SpanFeatureComponent (atomOwner ⟨4109,by decide⟩) 126 (⟨448992883,707788800,by decide,by decide⟩ : ℚ) (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4109_0_0v (by simp) n4109_0_0t5
private theorem n4109_0_0j6 : SpanFeatureComponent (atomOwner ⟨4109,by decide⟩) 126 (⟨448992883,707788800,by decide,by decide⟩ : ℚ) (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4109_0_0v (fun _ => activeSpan126) n4109_0_0t6
private theorem n4109_0_0j7 : SpanFeatureComponent (atomOwner ⟨4109,by decide⟩) 126 (⟨448992883,707788800,by decide,by decide⟩ : ℚ) (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4109_0_0v (by simp) n4109_0_0t7
private theorem n4109_0_0j8 : SpanFeatureComponent (atomOwner ⟨4109,by decide⟩) 126 (⟨448992883,707788800,by decide,by decide⟩ : ℚ) (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4109_0_0v (by simp) n4109_0_0t8
private theorem n4109_0_0j9 : SpanFeatureComponent (atomOwner ⟨4109,by decide⟩) 126 (⟨448992883,707788800,by decide,by decide⟩ : ℚ) (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4109_0_0v (by simp) n4109_0_0t9
private theorem n4109_0_0j4 : SpanFeatureComponent (atomOwner ⟨4109,by decide⟩) 126 (⟨448992883,707788800,by decide,by decide⟩ : ℚ) (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4109_valid endpointValue4110_valid endpointPass4109_4
private theorem n4109_0_0j10 : SpanFeatureComponent (atomOwner ⟨4109,by decide⟩) 126 (⟨448992883,707788800,by decide,by decide⟩ : ℚ) (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4109_valid endpointValue4110_valid endpointPass4109_10
theorem atomReplay4109 : Numerics.SpanFeatureBounds (atomOwner ⟨4109,by decide⟩) (atomSpan ⟨4109,by decide⟩) (atomLeft ⟨4109,by decide⟩) (atomRight ⟨4109,by decide⟩) := by
  have hs : atomSpan ⟨4109,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4109,by decide⟩ = (⟨448992883,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4109,by decide⟩ = (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4109_0_0j0
  · exact n4109_0_0j1
  · exact n4109_0_0j2
  · exact n4109_0_0j3
  · exact n4109_0_0j4
  · exact n4109_0_0j5
  · exact n4109_0_0j6
  · exact n4109_0_0j7
  · exact n4109_0_0j8
  · exact n4109_0_0j9
  · exact n4109_0_0j10
private theorem n4110_0_0j0 : SpanFeatureComponent (atomOwner ⟨4110,by decide⟩) 126 (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4110_0_0v (by simp) n4110_0_0t0
private theorem n4110_0_0j1 : SpanFeatureComponent (atomOwner ⟨4110,by decide⟩) 126 (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4110_0_0v (by simp) n4110_0_0t1
private theorem n4110_0_0j2 : SpanFeatureComponent (atomOwner ⟨4110,by decide⟩) 126 (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4110_0_0v (by simp) n4110_0_0t2
private theorem n4110_0_0j3 : SpanFeatureComponent (atomOwner ⟨4110,by decide⟩) 126 (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4110_0_0v (by simp) n4110_0_0t3
private theorem n4110_0_0j5 : SpanFeatureComponent (atomOwner ⟨4110,by decide⟩) 126 (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4110_0_0v (by simp) n4110_0_0t5
private theorem n4110_0_0j6 : SpanFeatureComponent (atomOwner ⟨4110,by decide⟩) 126 (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4110_0_0v (fun _ => activeSpan126) n4110_0_0t6
private theorem n4110_0_0j7 : SpanFeatureComponent (atomOwner ⟨4110,by decide⟩) 126 (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4110_0_0v (by simp) n4110_0_0t7
private theorem n4110_0_0j8 : SpanFeatureComponent (atomOwner ⟨4110,by decide⟩) 126 (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4110_0_0v (by simp) n4110_0_0t8
private theorem n4110_0_0j9 : SpanFeatureComponent (atomOwner ⟨4110,by decide⟩) 126 (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4110_0_0v (by simp) n4110_0_0t9
private theorem n4110_0_0j4 : SpanFeatureComponent (atomOwner ⟨4110,by decide⟩) 126 (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4110_valid endpointValue4111_valid endpointPass4110_4
private theorem n4110_0_0j10 : SpanFeatureComponent (atomOwner ⟨4110,by decide⟩) 126 (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4110_valid endpointValue4111_valid endpointPass4110_10
theorem atomReplay4110 : Numerics.SpanFeatureBounds (atomOwner ⟨4110,by decide⟩) (atomSpan ⟨4110,by decide⟩) (atomLeft ⟨4110,by decide⟩) (atomRight ⟨4110,by decide⟩) := by
  have hs : atomSpan ⟨4110,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4110,by decide⟩ = (⟨1064290793,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4110,by decide⟩ = (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4110_0_0j0
  · exact n4110_0_0j1
  · exact n4110_0_0j2
  · exact n4110_0_0j3
  · exact n4110_0_0j4
  · exact n4110_0_0j5
  · exact n4110_0_0j6
  · exact n4110_0_0j7
  · exact n4110_0_0j8
  · exact n4110_0_0j9
  · exact n4110_0_0j10
private theorem n4111_0_0j0 : SpanFeatureComponent (atomOwner ⟨4111,by decide⟩) 126 (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4111_0_0v (by simp) n4111_0_0t0
private theorem n4111_0_0j1 : SpanFeatureComponent (atomOwner ⟨4111,by decide⟩) 126 (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4111_0_0v (by simp) n4111_0_0t1
private theorem n4111_0_0j2 : SpanFeatureComponent (atomOwner ⟨4111,by decide⟩) 126 (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4111_0_0v (by simp) n4111_0_0t2
private theorem n4111_0_0j3 : SpanFeatureComponent (atomOwner ⟨4111,by decide⟩) 126 (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4111_0_0v (by simp) n4111_0_0t3
private theorem n4111_0_0j5 : SpanFeatureComponent (atomOwner ⟨4111,by decide⟩) 126 (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4111_0_0v (by simp) n4111_0_0t5
private theorem n4111_0_0j6 : SpanFeatureComponent (atomOwner ⟨4111,by decide⟩) 126 (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4111_0_0v (fun _ => activeSpan126) n4111_0_0t6
private theorem n4111_0_0j7 : SpanFeatureComponent (atomOwner ⟨4111,by decide⟩) 126 (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4111_0_0v (by simp) n4111_0_0t7
private theorem n4111_0_0j8 : SpanFeatureComponent (atomOwner ⟨4111,by decide⟩) 126 (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4111_0_0v (by simp) n4111_0_0t8
private theorem n4111_0_0j9 : SpanFeatureComponent (atomOwner ⟨4111,by decide⟩) 126 (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4111_0_0v (by simp) n4111_0_0t9
private theorem n4111_0_0j4 : SpanFeatureComponent (atomOwner ⟨4111,by decide⟩) 126 (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4111_valid endpointValue4112_valid endpointPass4111_4
private theorem n4111_0_0j10 : SpanFeatureComponent (atomOwner ⟨4111,by decide⟩) 126 (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4111_valid endpointValue4112_valid endpointPass4111_10
theorem atomReplay4111 : Numerics.SpanFeatureBounds (atomOwner ⟨4111,by decide⟩) (atomSpan ⟨4111,by decide⟩) (atomLeft ⟨4111,by decide⟩) (atomRight ⟨4111,by decide⟩) := by
  have hs : atomSpan ⟨4111,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4111,by decide⟩ = (⟨3592019629,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4111,by decide⟩ = (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4111_0_0j0
  · exact n4111_0_0j1
  · exact n4111_0_0j2
  · exact n4111_0_0j3
  · exact n4111_0_0j4
  · exact n4111_0_0j5
  · exact n4111_0_0j6
  · exact n4111_0_0j7
  · exact n4111_0_0j8
  · exact n4111_0_0j9
  · exact n4111_0_0j10
private theorem n4112_0_0j0 : SpanFeatureComponent (atomOwner ⟨4112,by decide⟩) 126 (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) (⟨2078759,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4112_0_0v (by simp) n4112_0_0t0
private theorem n4112_0_0j1 : SpanFeatureComponent (atomOwner ⟨4112,by decide⟩) 126 (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) (⟨2078759,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4112_0_0v (by simp) n4112_0_0t1
private theorem n4112_0_0j2 : SpanFeatureComponent (atomOwner ⟨4112,by decide⟩) 126 (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) (⟨2078759,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4112_0_0v (by simp) n4112_0_0t2
private theorem n4112_0_0j3 : SpanFeatureComponent (atomOwner ⟨4112,by decide⟩) 126 (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) (⟨2078759,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4112_0_0v (by simp) n4112_0_0t3
private theorem n4112_0_0j5 : SpanFeatureComponent (atomOwner ⟨4112,by decide⟩) 126 (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) (⟨2078759,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4112_0_0v (by simp) n4112_0_0t5
private theorem n4112_0_0j6 : SpanFeatureComponent (atomOwner ⟨4112,by decide⟩) 126 (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) (⟨2078759,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4112_0_0v (fun _ => activeSpan126) n4112_0_0t6
private theorem n4112_0_0j7 : SpanFeatureComponent (atomOwner ⟨4112,by decide⟩) 126 (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) (⟨2078759,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4112_0_0v (by simp) n4112_0_0t7
private theorem n4112_0_0j8 : SpanFeatureComponent (atomOwner ⟨4112,by decide⟩) 126 (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) (⟨2078759,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4112_0_0v (by simp) n4112_0_0t8
private theorem n4112_0_0j9 : SpanFeatureComponent (atomOwner ⟨4112,by decide⟩) 126 (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) (⟨2078759,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4112_0_0v (by simp) n4112_0_0t9
private theorem n4112_0_0j4 : SpanFeatureComponent (atomOwner ⟨4112,by decide⟩) 126 (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) (⟨2078759,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4112_valid endpointValue4113_valid endpointPass4112_4
private theorem n4112_0_0j10 : SpanFeatureComponent (atomOwner ⟨4112,by decide⟩) 126 (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) (⟨2078759,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4112_valid endpointValue4113_valid endpointPass4112_10
theorem atomReplay4112 : Numerics.SpanFeatureBounds (atomOwner ⟨4112,by decide⟩) (atomSpan ⟨4112,by decide⟩) (atomLeft ⟨4112,by decide⟩) (atomRight ⟨4112,by decide⟩) := by
  have hs : atomSpan ⟨4112,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4112,by decide⟩ = (⟨28736461369,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4112,by decide⟩ = (⟨2078759,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4112_0_0j0
  · exact n4112_0_0j1
  · exact n4112_0_0j2
  · exact n4112_0_0j3
  · exact n4112_0_0j4
  · exact n4112_0_0j5
  · exact n4112_0_0j6
  · exact n4112_0_0j7
  · exact n4112_0_0j8
  · exact n4112_0_0j9
  · exact n4112_0_0j10
private theorem n4113_0_0j0 : SpanFeatureComponent (atomOwner ⟨4113,by decide⟩) 126 (⟨2078759,3276800,by decide,by decide⟩ : ℚ) (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4113_0_0v (by simp) n4113_0_0t0
private theorem n4113_0_0j1 : SpanFeatureComponent (atomOwner ⟨4113,by decide⟩) 126 (⟨2078759,3276800,by decide,by decide⟩ : ℚ) (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4113_0_0v (by simp) n4113_0_0t1
private theorem n4113_0_0j2 : SpanFeatureComponent (atomOwner ⟨4113,by decide⟩) 126 (⟨2078759,3276800,by decide,by decide⟩ : ℚ) (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4113_0_0v (by simp) n4113_0_0t2
private theorem n4113_0_0j3 : SpanFeatureComponent (atomOwner ⟨4113,by decide⟩) 126 (⟨2078759,3276800,by decide,by decide⟩ : ℚ) (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4113_0_0v (by simp) n4113_0_0t3
private theorem n4113_0_0j5 : SpanFeatureComponent (atomOwner ⟨4113,by decide⟩) 126 (⟨2078759,3276800,by decide,by decide⟩ : ℚ) (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4113_0_0v (by simp) n4113_0_0t5
private theorem n4113_0_0j6 : SpanFeatureComponent (atomOwner ⟨4113,by decide⟩) 126 (⟨2078759,3276800,by decide,by decide⟩ : ℚ) (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4113_0_0v (fun _ => activeSpan126) n4113_0_0t6
private theorem n4113_0_0j7 : SpanFeatureComponent (atomOwner ⟨4113,by decide⟩) 126 (⟨2078759,3276800,by decide,by decide⟩ : ℚ) (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4113_0_0v (by simp) n4113_0_0t7
private theorem n4113_0_0j8 : SpanFeatureComponent (atomOwner ⟨4113,by decide⟩) 126 (⟨2078759,3276800,by decide,by decide⟩ : ℚ) (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4113_0_0v (by simp) n4113_0_0t8
private theorem n4113_0_0j9 : SpanFeatureComponent (atomOwner ⟨4113,by decide⟩) 126 (⟨2078759,3276800,by decide,by decide⟩ : ℚ) (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4113_0_0v (by simp) n4113_0_0t9
private theorem n4113_0_0j4 : SpanFeatureComponent (atomOwner ⟨4113,by decide⟩) 126 (⟨2078759,3276800,by decide,by decide⟩ : ℚ) (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4113_valid endpointValue4114_valid endpointPass4113_4
private theorem n4113_0_0j10 : SpanFeatureComponent (atomOwner ⟨4113,by decide⟩) 126 (⟨2078759,3276800,by decide,by decide⟩ : ℚ) (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4113_valid endpointValue4114_valid endpointPass4113_10
theorem atomReplay4113 : Numerics.SpanFeatureBounds (atomOwner ⟨4113,by decide⟩) (atomSpan ⟨4113,by decide⟩) (atomLeft ⟨4113,by decide⟩) (atomRight ⟨4113,by decide⟩) := by
  have hs : atomSpan ⟨4113,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4113,by decide⟩ = (⟨2078759,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4113,by decide⟩ = (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4113_0_0j0
  · exact n4113_0_0j1
  · exact n4113_0_0j2
  · exact n4113_0_0j3
  · exact n4113_0_0j4
  · exact n4113_0_0j5
  · exact n4113_0_0j6
  · exact n4113_0_0j7
  · exact n4113_0_0j8
  · exact n4113_0_0j9
  · exact n4113_0_0j10
private theorem n4114_0_0j0 : SpanFeatureComponent (atomOwner ⟨4114,by decide⟩) 126 (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4114_0_0v (by simp) n4114_0_0t0
private theorem n4114_0_0j1 : SpanFeatureComponent (atomOwner ⟨4114,by decide⟩) 126 (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4114_0_0v (by simp) n4114_0_0t1
private theorem n4114_0_0j2 : SpanFeatureComponent (atomOwner ⟨4114,by decide⟩) 126 (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4114_0_0v (by simp) n4114_0_0t2
private theorem n4114_0_0j3 : SpanFeatureComponent (atomOwner ⟨4114,by decide⟩) 126 (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4114_0_0v (by simp) n4114_0_0t3
private theorem n4114_0_0j5 : SpanFeatureComponent (atomOwner ⟨4114,by decide⟩) 126 (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4114_0_0v (by simp) n4114_0_0t5
private theorem n4114_0_0j6 : SpanFeatureComponent (atomOwner ⟨4114,by decide⟩) 126 (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4114_0_0v (fun _ => activeSpan126) n4114_0_0t6
private theorem n4114_0_0j7 : SpanFeatureComponent (atomOwner ⟨4114,by decide⟩) 126 (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4114_0_0v (by simp) n4114_0_0t7
private theorem n4114_0_0j8 : SpanFeatureComponent (atomOwner ⟨4114,by decide⟩) 126 (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4114_0_0v (by simp) n4114_0_0t8
private theorem n4114_0_0j9 : SpanFeatureComponent (atomOwner ⟨4114,by decide⟩) 126 (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4114_0_0v (by simp) n4114_0_0t9
private theorem n4114_0_0j4 : SpanFeatureComponent (atomOwner ⟨4114,by decide⟩) 126 (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4114_valid endpointValue4115_valid endpointPass4114_4
private theorem n4114_0_0j10 : SpanFeatureComponent (atomOwner ⟨4114,by decide⟩) 126 (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4114_valid endpointValue4115_valid endpointPass4114_10
theorem atomReplay4114 : Numerics.SpanFeatureBounds (atomOwner ⟨4114,by decide⟩) (atomSpan ⟨4114,by decide⟩) (atomLeft ⟨4114,by decide⟩) (atomRight ⟨4114,by decide⟩) := by
  have hs : atomSpan ⟨4114,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4114,by decide⟩ = (⟨28737066167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4114,by decide⟩ = (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4114_0_0j0
  · exact n4114_0_0j1
  · exact n4114_0_0j2
  · exact n4114_0_0j3
  · exact n4114_0_0j4
  · exact n4114_0_0j5
  · exact n4114_0_0j6
  · exact n4114_0_0j7
  · exact n4114_0_0j8
  · exact n4114_0_0j9
  · exact n4114_0_0j10
private theorem n4115_0_0j0 : SpanFeatureComponent (atomOwner ⟨4115,by decide⟩) 126 (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4115_0_0v (by simp) n4115_0_0t0
private theorem n4115_0_0j1 : SpanFeatureComponent (atomOwner ⟨4115,by decide⟩) 126 (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4115_0_0v (by simp) n4115_0_0t1
private theorem n4115_0_0j2 : SpanFeatureComponent (atomOwner ⟨4115,by decide⟩) 126 (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4115_0_0v (by simp) n4115_0_0t2
private theorem n4115_0_0j3 : SpanFeatureComponent (atomOwner ⟨4115,by decide⟩) 126 (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4115_0_0v (by simp) n4115_0_0t3
private theorem n4115_0_0j5 : SpanFeatureComponent (atomOwner ⟨4115,by decide⟩) 126 (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4115_0_0v (by simp) n4115_0_0t5
private theorem n4115_0_0j6 : SpanFeatureComponent (atomOwner ⟨4115,by decide⟩) 126 (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4115_0_0v (fun _ => activeSpan126) n4115_0_0t6
private theorem n4115_0_0j7 : SpanFeatureComponent (atomOwner ⟨4115,by decide⟩) 126 (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4115_0_0v (by simp) n4115_0_0t7
private theorem n4115_0_0j8 : SpanFeatureComponent (atomOwner ⟨4115,by decide⟩) 126 (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4115_0_0v (by simp) n4115_0_0t8
private theorem n4115_0_0j9 : SpanFeatureComponent (atomOwner ⟨4115,by decide⟩) 126 (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4115_0_0v (by simp) n4115_0_0t9
private theorem n4115_0_0j4 : SpanFeatureComponent (atomOwner ⟨4115,by decide⟩) 126 (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4115_valid endpointValue4116_valid endpointPass4115_4
private theorem n4115_0_0j10 : SpanFeatureComponent (atomOwner ⟨4115,by decide⟩) 126 (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4115_valid endpointValue4116_valid endpointPass4115_10
theorem atomReplay4115 : Numerics.SpanFeatureBounds (atomOwner ⟨4115,by decide⟩) (atomSpan ⟨4115,by decide⟩) (atomLeft ⟨4115,by decide⟩) (atomRight ⟨4115,by decide⟩) := by
  have hs : atomSpan ⟨4115,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4115,by decide⟩ = (⟨3592170827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4115,by decide⟩ = (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4115_0_0j0
  · exact n4115_0_0j1
  · exact n4115_0_0j2
  · exact n4115_0_0j3
  · exact n4115_0_0j4
  · exact n4115_0_0j5
  · exact n4115_0_0j6
  · exact n4115_0_0j7
  · exact n4115_0_0j8
  · exact n4115_0_0j9
  · exact n4115_0_0j10
private theorem n4116_0_0j0 : SpanFeatureComponent (atomOwner ⟨4116,by decide⟩) 126 (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) (⟨449030681,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4116_0_0v (by simp) n4116_0_0t0
private theorem n4116_0_0j1 : SpanFeatureComponent (atomOwner ⟨4116,by decide⟩) 126 (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) (⟨449030681,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4116_0_0v (by simp) n4116_0_0t1
private theorem n4116_0_0j2 : SpanFeatureComponent (atomOwner ⟨4116,by decide⟩) 126 (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) (⟨449030681,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4116_0_0v (by simp) n4116_0_0t2
private theorem n4116_0_0j3 : SpanFeatureComponent (atomOwner ⟨4116,by decide⟩) 126 (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) (⟨449030681,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4116_0_0v (by simp) n4116_0_0t3
private theorem n4116_0_0j5 : SpanFeatureComponent (atomOwner ⟨4116,by decide⟩) 126 (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) (⟨449030681,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4116_0_0v (by simp) n4116_0_0t5
private theorem n4116_0_0j6 : SpanFeatureComponent (atomOwner ⟨4116,by decide⟩) 126 (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) (⟨449030681,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4116_0_0v (fun _ => activeSpan126) n4116_0_0t6
private theorem n4116_0_0j7 : SpanFeatureComponent (atomOwner ⟨4116,by decide⟩) 126 (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) (⟨449030681,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4116_0_0v (by simp) n4116_0_0t7
private theorem n4116_0_0j8 : SpanFeatureComponent (atomOwner ⟨4116,by decide⟩) 126 (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) (⟨449030681,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4116_0_0v (by simp) n4116_0_0t8
private theorem n4116_0_0j9 : SpanFeatureComponent (atomOwner ⟨4116,by decide⟩) 126 (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) (⟨449030681,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4116_0_0v (by simp) n4116_0_0t9
private theorem n4116_0_0j4 : SpanFeatureComponent (atomOwner ⟨4116,by decide⟩) 126 (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) (⟨449030681,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4116_valid endpointValue4117_valid endpointPass4116_4
private theorem n4116_0_0j10 : SpanFeatureComponent (atomOwner ⟨4116,by decide⟩) 126 (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) (⟨449030681,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4116_valid endpointValue4117_valid endpointPass4116_10
theorem atomReplay4116 : Numerics.SpanFeatureBounds (atomOwner ⟨4116,by decide⟩) (atomSpan ⟨4116,by decide⟩) (atomLeft ⟨4116,by decide⟩) (atomRight ⟨4116,by decide⟩) := by
  have hs : atomSpan ⟨4116,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4116,by decide⟩ = (⟨1064357991,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4116,by decide⟩ = (⟨449030681,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4116_0_0j0
  · exact n4116_0_0j1
  · exact n4116_0_0j2
  · exact n4116_0_0j3
  · exact n4116_0_0j4
  · exact n4116_0_0j5
  · exact n4116_0_0j6
  · exact n4116_0_0j7
  · exact n4116_0_0j8
  · exact n4116_0_0j9
  · exact n4116_0_0j10
private theorem n4117_0_0j0 : SpanFeatureComponent (atomOwner ⟨4117,by decide⟩) 126 (⟨449030681,707788800,by decide,by decide⟩ : ℚ) (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4117_0_0v (by simp) n4117_0_0t0
private theorem n4117_0_0j1 : SpanFeatureComponent (atomOwner ⟨4117,by decide⟩) 126 (⟨449030681,707788800,by decide,by decide⟩ : ℚ) (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4117_0_0v (by simp) n4117_0_0t1
private theorem n4117_0_0j2 : SpanFeatureComponent (atomOwner ⟨4117,by decide⟩) 126 (⟨449030681,707788800,by decide,by decide⟩ : ℚ) (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4117_0_0v (by simp) n4117_0_0t2
private theorem n4117_0_0j3 : SpanFeatureComponent (atomOwner ⟨4117,by decide⟩) 126 (⟨449030681,707788800,by decide,by decide⟩ : ℚ) (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4117_0_0v (by simp) n4117_0_0t3
private theorem n4117_0_0j5 : SpanFeatureComponent (atomOwner ⟨4117,by decide⟩) 126 (⟨449030681,707788800,by decide,by decide⟩ : ℚ) (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4117_0_0v (by simp) n4117_0_0t5
private theorem n4117_0_0j6 : SpanFeatureComponent (atomOwner ⟨4117,by decide⟩) 126 (⟨449030681,707788800,by decide,by decide⟩ : ℚ) (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4117_0_0v (fun _ => activeSpan126) n4117_0_0t6
private theorem n4117_0_0j7 : SpanFeatureComponent (atomOwner ⟨4117,by decide⟩) 126 (⟨449030681,707788800,by decide,by decide⟩ : ℚ) (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4117_0_0v (by simp) n4117_0_0t7
private theorem n4117_0_0j8 : SpanFeatureComponent (atomOwner ⟨4117,by decide⟩) 126 (⟨449030681,707788800,by decide,by decide⟩ : ℚ) (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4117_0_0v (by simp) n4117_0_0t8
private theorem n4117_0_0j9 : SpanFeatureComponent (atomOwner ⟨4117,by decide⟩) 126 (⟨449030681,707788800,by decide,by decide⟩ : ℚ) (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4117_0_0v (by simp) n4117_0_0t9
private theorem n4117_0_0j4 : SpanFeatureComponent (atomOwner ⟨4117,by decide⟩) 126 (⟨449030681,707788800,by decide,by decide⟩ : ℚ) (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4117_valid endpointValue4118_valid endpointPass4117_4
private theorem n4117_0_0j10 : SpanFeatureComponent (atomOwner ⟨4117,by decide⟩) 126 (⟨449030681,707788800,by decide,by decide⟩ : ℚ) (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4117_valid endpointValue4118_valid endpointPass4117_10
theorem atomReplay4117 : Numerics.SpanFeatureBounds (atomOwner ⟨4117,by decide⟩) (atomSpan ⟨4117,by decide⟩) (atomLeft ⟨4117,by decide⟩) (atomRight ⟨4117,by decide⟩) := by
  have hs : atomSpan ⟨4117,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4117,by decide⟩ = (⟨449030681,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4117,by decide⟩ = (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4117_0_0j0
  · exact n4117_0_0j1
  · exact n4117_0_0j2
  · exact n4117_0_0j3
  · exact n4117_0_0j4
  · exact n4117_0_0j5
  · exact n4117_0_0j6
  · exact n4117_0_0j7
  · exact n4117_0_0j8
  · exact n4117_0_0j9
  · exact n4117_0_0j10
private theorem n4118_0_0j0 : SpanFeatureComponent (atomOwner ⟨4118,by decide⟩) 126 (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) (⟨133048867,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4118_0_0v (by simp) n4118_0_0t0
private theorem n4118_0_0j1 : SpanFeatureComponent (atomOwner ⟨4118,by decide⟩) 126 (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) (⟨133048867,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4118_0_0v (by simp) n4118_0_0t1
private theorem n4118_0_0j2 : SpanFeatureComponent (atomOwner ⟨4118,by decide⟩) 126 (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) (⟨133048867,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4118_0_0v (by simp) n4118_0_0t2
private theorem n4118_0_0j3 : SpanFeatureComponent (atomOwner ⟨4118,by decide⟩) 126 (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) (⟨133048867,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4118_0_0v (by simp) n4118_0_0t3
private theorem n4118_0_0j5 : SpanFeatureComponent (atomOwner ⟨4118,by decide⟩) 126 (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) (⟨133048867,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4118_0_0v (by simp) n4118_0_0t5
private theorem n4118_0_0j6 : SpanFeatureComponent (atomOwner ⟨4118,by decide⟩) 126 (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) (⟨133048867,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4118_0_0v (fun _ => activeSpan126) n4118_0_0t6
private theorem n4118_0_0j7 : SpanFeatureComponent (atomOwner ⟨4118,by decide⟩) 126 (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) (⟨133048867,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4118_0_0v (by simp) n4118_0_0t7
private theorem n4118_0_0j8 : SpanFeatureComponent (atomOwner ⟨4118,by decide⟩) 126 (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) (⟨133048867,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4118_0_0v (by simp) n4118_0_0t8
private theorem n4118_0_0j9 : SpanFeatureComponent (atomOwner ⟨4118,by decide⟩) 126 (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) (⟨133048867,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4118_0_0v (by simp) n4118_0_0t9
private theorem n4118_0_0j4 : SpanFeatureComponent (atomOwner ⟨4118,by decide⟩) 126 (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) (⟨133048867,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4118_valid endpointValue4119_valid endpointPass4118_4
private theorem n4118_0_0j10 : SpanFeatureComponent (atomOwner ⟨4118,by decide⟩) 126 (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) (⟨133048867,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4118_valid endpointValue4119_valid endpointPass4118_10
theorem atomReplay4118 : Numerics.SpanFeatureBounds (atomOwner ⟨4118,by decide⟩) (atomSpan ⟨4118,by decide⟩) (atomLeft ⟨4118,by decide⟩) (atomRight ⟨4118,by decide⟩) := by
  have hs : atomSpan ⟨4118,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4118,by decide⟩ = (⟨28738260091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4118,by decide⟩ = (⟨133048867,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4118_0_0j0
  · exact n4118_0_0j1
  · exact n4118_0_0j2
  · exact n4118_0_0j3
  · exact n4118_0_0j4
  · exact n4118_0_0j5
  · exact n4118_0_0j6
  · exact n4118_0_0j7
  · exact n4118_0_0j8
  · exact n4118_0_0j9
  · exact n4118_0_0j10
private theorem n4119_0_0j0 : SpanFeatureComponent (atomOwner ⟨4119,by decide⟩) 126 (⟨133048867,209715200,by decide,by decide⟩ : ℚ) (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4119_0_0v (by simp) n4119_0_0t0
private theorem n4119_0_0j1 : SpanFeatureComponent (atomOwner ⟨4119,by decide⟩) 126 (⟨133048867,209715200,by decide,by decide⟩ : ℚ) (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4119_0_0v (by simp) n4119_0_0t1
private theorem n4119_0_0j2 : SpanFeatureComponent (atomOwner ⟨4119,by decide⟩) 126 (⟨133048867,209715200,by decide,by decide⟩ : ℚ) (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4119_0_0v (by simp) n4119_0_0t2
private theorem n4119_0_0j3 : SpanFeatureComponent (atomOwner ⟨4119,by decide⟩) 126 (⟨133048867,209715200,by decide,by decide⟩ : ℚ) (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4119_0_0v (by simp) n4119_0_0t3
private theorem n4119_0_0j5 : SpanFeatureComponent (atomOwner ⟨4119,by decide⟩) 126 (⟨133048867,209715200,by decide,by decide⟩ : ℚ) (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4119_0_0v (by simp) n4119_0_0t5
private theorem n4119_0_0j6 : SpanFeatureComponent (atomOwner ⟨4119,by decide⟩) 126 (⟨133048867,209715200,by decide,by decide⟩ : ℚ) (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4119_0_0v (fun _ => activeSpan126) n4119_0_0t6
private theorem n4119_0_0j7 : SpanFeatureComponent (atomOwner ⟨4119,by decide⟩) 126 (⟨133048867,209715200,by decide,by decide⟩ : ℚ) (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4119_0_0v (by simp) n4119_0_0t7
private theorem n4119_0_0j8 : SpanFeatureComponent (atomOwner ⟨4119,by decide⟩) 126 (⟨133048867,209715200,by decide,by decide⟩ : ℚ) (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4119_0_0v (by simp) n4119_0_0t8
private theorem n4119_0_0j9 : SpanFeatureComponent (atomOwner ⟨4119,by decide⟩) 126 (⟨133048867,209715200,by decide,by decide⟩ : ℚ) (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4119_0_0v (by simp) n4119_0_0t9
private theorem n4119_0_0j4 : SpanFeatureComponent (atomOwner ⟨4119,by decide⟩) 126 (⟨133048867,209715200,by decide,by decide⟩ : ℚ) (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4119_valid endpointValue4120_valid endpointPass4119_4
private theorem n4119_0_0j10 : SpanFeatureComponent (atomOwner ⟨4119,by decide⟩) 126 (⟨133048867,209715200,by decide,by decide⟩ : ℚ) (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4119_valid endpointValue4120_valid endpointPass4119_10
theorem atomReplay4119 : Numerics.SpanFeatureBounds (atomOwner ⟨4119,by decide⟩) (atomSpan ⟨4119,by decide⟩) (atomLeft ⟨4119,by decide⟩) (atomRight ⟨4119,by decide⟩) := by
  have hs : atomSpan ⟨4119,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4119,by decide⟩ = (⟨133048867,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4119,by decide⟩ = (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4119_0_0j0
  · exact n4119_0_0j1
  · exact n4119_0_0j2
  · exact n4119_0_0j3
  · exact n4119_0_0j4
  · exact n4119_0_0j5
  · exact n4119_0_0j6
  · exact n4119_0_0j7
  · exact n4119_0_0j8
  · exact n4119_0_0j9
  · exact n4119_0_0j10
private theorem n4120_0_0j0 : SpanFeatureComponent (atomOwner ⟨4120,by decide⟩) 126 (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) (⟨877049,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4120_0_0v (by simp) n4120_0_0t0
private theorem n4120_0_0j1 : SpanFeatureComponent (atomOwner ⟨4120,by decide⟩) 126 (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) (⟨877049,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4120_0_0v (by simp) n4120_0_0t1
private theorem n4120_0_0j2 : SpanFeatureComponent (atomOwner ⟨4120,by decide⟩) 126 (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) (⟨877049,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4120_0_0v (by simp) n4120_0_0t2
private theorem n4120_0_0j3 : SpanFeatureComponent (atomOwner ⟨4120,by decide⟩) 126 (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) (⟨877049,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4120_0_0v (by simp) n4120_0_0t3
private theorem n4120_0_0j5 : SpanFeatureComponent (atomOwner ⟨4120,by decide⟩) 126 (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) (⟨877049,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4120_0_0v (by simp) n4120_0_0t5
private theorem n4120_0_0j6 : SpanFeatureComponent (atomOwner ⟨4120,by decide⟩) 126 (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) (⟨877049,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4120_0_0v (fun _ => activeSpan126) n4120_0_0t6
private theorem n4120_0_0j7 : SpanFeatureComponent (atomOwner ⟨4120,by decide⟩) 126 (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) (⟨877049,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4120_0_0v (by simp) n4120_0_0t7
private theorem n4120_0_0j8 : SpanFeatureComponent (atomOwner ⟨4120,by decide⟩) 126 (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) (⟨877049,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4120_0_0v (by simp) n4120_0_0t8
private theorem n4120_0_0j9 : SpanFeatureComponent (atomOwner ⟨4120,by decide⟩) 126 (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) (⟨877049,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4120_0_0v (by simp) n4120_0_0t9
private theorem n4120_0_0j4 : SpanFeatureComponent (atomOwner ⟨4120,by decide⟩) 126 (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) (⟨877049,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4120_valid endpointValue4121_valid endpointPass4120_4
private theorem n4120_0_0j10 : SpanFeatureComponent (atomOwner ⟨4120,by decide⟩) 126 (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) (⟨877049,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4120_valid endpointValue4121_valid endpointPass4120_10
theorem atomReplay4120 : Numerics.SpanFeatureBounds (atomOwner ⟨4120,by decide⟩) (atomSpan ⟨4120,by decide⟩) (atomLeft ⟨4120,by decide⟩) (atomRight ⟨4120,by decide⟩) := by
  have hs : atomSpan ⟨4120,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4120,by decide⟩ = (⟨28738849121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4120,by decide⟩ = (⟨877049,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4120_0_0j0
  · exact n4120_0_0j1
  · exact n4120_0_0j2
  · exact n4120_0_0j3
  · exact n4120_0_0j4
  · exact n4120_0_0j5
  · exact n4120_0_0j6
  · exact n4120_0_0j7
  · exact n4120_0_0j8
  · exact n4120_0_0j9
  · exact n4120_0_0j10
private theorem n4121_0_0j0 : SpanFeatureComponent (atomOwner ⟨4121,by decide⟩) 126 (⟨877049,1382400,by decide,by decide⟩ : ℚ) (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4121_0_0v (by simp) n4121_0_0t0
private theorem n4121_0_0j1 : SpanFeatureComponent (atomOwner ⟨4121,by decide⟩) 126 (⟨877049,1382400,by decide,by decide⟩ : ℚ) (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4121_0_0v (by simp) n4121_0_0t1
private theorem n4121_0_0j2 : SpanFeatureComponent (atomOwner ⟨4121,by decide⟩) 126 (⟨877049,1382400,by decide,by decide⟩ : ℚ) (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4121_0_0v (by simp) n4121_0_0t2
private theorem n4121_0_0j3 : SpanFeatureComponent (atomOwner ⟨4121,by decide⟩) 126 (⟨877049,1382400,by decide,by decide⟩ : ℚ) (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4121_0_0v (by simp) n4121_0_0t3
private theorem n4121_0_0j5 : SpanFeatureComponent (atomOwner ⟨4121,by decide⟩) 126 (⟨877049,1382400,by decide,by decide⟩ : ℚ) (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4121_0_0v (by simp) n4121_0_0t5
private theorem n4121_0_0j6 : SpanFeatureComponent (atomOwner ⟨4121,by decide⟩) 126 (⟨877049,1382400,by decide,by decide⟩ : ℚ) (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4121_0_0v (fun _ => activeSpan126) n4121_0_0t6
private theorem n4121_0_0j7 : SpanFeatureComponent (atomOwner ⟨4121,by decide⟩) 126 (⟨877049,1382400,by decide,by decide⟩ : ℚ) (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4121_0_0v (by simp) n4121_0_0t7
private theorem n4121_0_0j8 : SpanFeatureComponent (atomOwner ⟨4121,by decide⟩) 126 (⟨877049,1382400,by decide,by decide⟩ : ℚ) (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4121_0_0v (by simp) n4121_0_0t8
private theorem n4121_0_0j9 : SpanFeatureComponent (atomOwner ⟨4121,by decide⟩) 126 (⟨877049,1382400,by decide,by decide⟩ : ℚ) (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4121_0_0v (by simp) n4121_0_0t9
private theorem n4121_0_0j4 : SpanFeatureComponent (atomOwner ⟨4121,by decide⟩) 126 (⟨877049,1382400,by decide,by decide⟩ : ℚ) (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4121_valid endpointValue4122_valid endpointPass4121_4
private theorem n4121_0_0j10 : SpanFeatureComponent (atomOwner ⟨4121,by decide⟩) 126 (⟨877049,1382400,by decide,by decide⟩ : ℚ) (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4121_valid endpointValue4122_valid endpointPass4121_10
theorem atomReplay4121 : Numerics.SpanFeatureBounds (atomOwner ⟨4121,by decide⟩) (atomSpan ⟨4121,by decide⟩) (atomLeft ⟨4121,by decide⟩) (atomRight ⟨4121,by decide⟩) := by
  have hs : atomSpan ⟨4121,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4121,by decide⟩ = (⟨877049,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4121,by decide⟩ = (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4121_0_0j0
  · exact n4121_0_0j1
  · exact n4121_0_0j2
  · exact n4121_0_0j3
  · exact n4121_0_0j4
  · exact n4121_0_0j5
  · exact n4121_0_0j6
  · exact n4121_0_0j7
  · exact n4121_0_0j8
  · exact n4121_0_0j9
  · exact n4121_0_0j10
private theorem n4122_0_0j0 : SpanFeatureComponent (atomOwner ⟨4122,by decide⟩) 126 (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4122_0_0v (by simp) n4122_0_0t0
private theorem n4122_0_0j1 : SpanFeatureComponent (atomOwner ⟨4122,by decide⟩) 126 (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4122_0_0v (by simp) n4122_0_0t1
private theorem n4122_0_0j2 : SpanFeatureComponent (atomOwner ⟨4122,by decide⟩) 126 (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4122_0_0v (by simp) n4122_0_0t2
private theorem n4122_0_0j3 : SpanFeatureComponent (atomOwner ⟨4122,by decide⟩) 126 (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4122_0_0v (by simp) n4122_0_0t3
private theorem n4122_0_0j5 : SpanFeatureComponent (atomOwner ⟨4122,by decide⟩) 126 (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4122_0_0v (by simp) n4122_0_0t5
private theorem n4122_0_0j6 : SpanFeatureComponent (atomOwner ⟨4122,by decide⟩) 126 (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4122_0_0v (fun _ => activeSpan126) n4122_0_0t6
private theorem n4122_0_0j7 : SpanFeatureComponent (atomOwner ⟨4122,by decide⟩) 126 (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4122_0_0v (by simp) n4122_0_0t7
private theorem n4122_0_0j8 : SpanFeatureComponent (atomOwner ⟨4122,by decide⟩) 126 (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4122_0_0v (by simp) n4122_0_0t8
private theorem n4122_0_0j9 : SpanFeatureComponent (atomOwner ⟨4122,by decide⟩) 126 (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4122_0_0v (by simp) n4122_0_0t9
private theorem n4122_0_0j4 : SpanFeatureComponent (atomOwner ⟨4122,by decide⟩) 126 (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4122_valid endpointValue4123_valid endpointPass4122_4
private theorem n4122_0_0j10 : SpanFeatureComponent (atomOwner ⟨4122,by decide⟩) 126 (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4122_valid endpointValue4123_valid endpointPass4122_10
theorem atomReplay4122 : Numerics.SpanFeatureBounds (atomOwner ⟨4122,by decide⟩) (atomSpan ⟨4122,by decide⟩) (atomLeft ⟨4122,by decide⟩) (atomRight ⟨4122,by decide⟩) := by
  have hs : atomSpan ⟨4122,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4122,by decide⟩ = (⟨1064423437,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4122,by decide⟩ = (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4122_0_0j0
  · exact n4122_0_0j1
  · exact n4122_0_0j2
  · exact n4122_0_0j3
  · exact n4122_0_0j4
  · exact n4122_0_0j5
  · exact n4122_0_0j6
  · exact n4122_0_0j7
  · exact n4122_0_0j8
  · exact n4122_0_0j9
  · exact n4122_0_0j10
private theorem n4123_0_0j0 : SpanFeatureComponent (atomOwner ⟨4123,by decide⟩) 126 (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4123_0_0v (by simp) n4123_0_0t0
private theorem n4123_0_0j1 : SpanFeatureComponent (atomOwner ⟨4123,by decide⟩) 126 (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4123_0_0v (by simp) n4123_0_0t1
private theorem n4123_0_0j2 : SpanFeatureComponent (atomOwner ⟨4123,by decide⟩) 126 (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4123_0_0v (by simp) n4123_0_0t2
private theorem n4123_0_0j3 : SpanFeatureComponent (atomOwner ⟨4123,by decide⟩) 126 (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4123_0_0v (by simp) n4123_0_0t3
private theorem n4123_0_0j5 : SpanFeatureComponent (atomOwner ⟨4123,by decide⟩) 126 (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4123_0_0v (by simp) n4123_0_0t5
private theorem n4123_0_0j6 : SpanFeatureComponent (atomOwner ⟨4123,by decide⟩) 126 (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4123_0_0v (fun _ => activeSpan126) n4123_0_0t6
private theorem n4123_0_0j7 : SpanFeatureComponent (atomOwner ⟨4123,by decide⟩) 126 (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4123_0_0v (by simp) n4123_0_0t7
private theorem n4123_0_0j8 : SpanFeatureComponent (atomOwner ⟨4123,by decide⟩) 126 (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4123_0_0v (by simp) n4123_0_0t8
private theorem n4123_0_0j9 : SpanFeatureComponent (atomOwner ⟨4123,by decide⟩) 126 (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4123_0_0v (by simp) n4123_0_0t9
private theorem n4123_0_0j4 : SpanFeatureComponent (atomOwner ⟨4123,by decide⟩) 126 (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4123_valid endpointValue4124_valid endpointPass4123_4
private theorem n4123_0_0j10 : SpanFeatureComponent (atomOwner ⟨4123,by decide⟩) 126 (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4123_valid endpointValue4124_valid endpointPass4123_10
theorem atomReplay4123 : Numerics.SpanFeatureBounds (atomOwner ⟨4123,by decide⟩) (atomSpan ⟨4123,by decide⟩) (atomLeft ⟨4123,by decide⟩) (atomRight ⟨4123,by decide⟩) := by
  have hs : atomSpan ⟨4123,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4123,by decide⟩ = (⟨3592465327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4123,by decide⟩ = (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4123_0_0j0
  · exact n4123_0_0j1
  · exact n4123_0_0j2
  · exact n4123_0_0j3
  · exact n4123_0_0j4
  · exact n4123_0_0j5
  · exact n4123_0_0j6
  · exact n4123_0_0j7
  · exact n4123_0_0j8
  · exact n4123_0_0j9
  · exact n4123_0_0j10
private theorem n4124_0_0j0 : SpanFeatureComponent (atomOwner ⟨4124,by decide⟩) 126 (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) (⟨16632117,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4124_0_0v (by simp) n4124_0_0t0
private theorem n4124_0_0j1 : SpanFeatureComponent (atomOwner ⟨4124,by decide⟩) 126 (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) (⟨16632117,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4124_0_0v (by simp) n4124_0_0t1
private theorem n4124_0_0j2 : SpanFeatureComponent (atomOwner ⟨4124,by decide⟩) 126 (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) (⟨16632117,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4124_0_0v (by simp) n4124_0_0t2
private theorem n4124_0_0j3 : SpanFeatureComponent (atomOwner ⟨4124,by decide⟩) 126 (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) (⟨16632117,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4124_0_0v (by simp) n4124_0_0t3
private theorem n4124_0_0j5 : SpanFeatureComponent (atomOwner ⟨4124,by decide⟩) 126 (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) (⟨16632117,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4124_0_0v (by simp) n4124_0_0t5
private theorem n4124_0_0j6 : SpanFeatureComponent (atomOwner ⟨4124,by decide⟩) 126 (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) (⟨16632117,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4124_0_0v (fun _ => activeSpan126) n4124_0_0t6
private theorem n4124_0_0j7 : SpanFeatureComponent (atomOwner ⟨4124,by decide⟩) 126 (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) (⟨16632117,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4124_0_0v (by simp) n4124_0_0t7
private theorem n4124_0_0j8 : SpanFeatureComponent (atomOwner ⟨4124,by decide⟩) 126 (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) (⟨16632117,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4124_0_0v (by simp) n4124_0_0t8
private theorem n4124_0_0j9 : SpanFeatureComponent (atomOwner ⟨4124,by decide⟩) 126 (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) (⟨16632117,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4124_0_0v (by simp) n4124_0_0t9
private theorem n4124_0_0j4 : SpanFeatureComponent (atomOwner ⟨4124,by decide⟩) 126 (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) (⟨16632117,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4124_valid endpointValue4125_valid endpointPass4124_4
private theorem n4124_0_0j10 : SpanFeatureComponent (atomOwner ⟨4124,by decide⟩) 126 (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) (⟨16632117,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4124_valid endpointValue4125_valid endpointPass4124_10
theorem atomReplay4124 : Numerics.SpanFeatureBounds (atomOwner ⟨4124,by decide⟩) (atomSpan ⟨4124,by decide⟩) (atomLeft ⟨4124,by decide⟩) (atomRight ⟨4124,by decide⟩) := by
  have hs : atomSpan ⟨4124,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4124,by decide⟩ = (⟨28740011077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4124,by decide⟩ = (⟨16632117,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4124_0_0j0
  · exact n4124_0_0j1
  · exact n4124_0_0j2
  · exact n4124_0_0j3
  · exact n4124_0_0j4
  · exact n4124_0_0j5
  · exact n4124_0_0j6
  · exact n4124_0_0j7
  · exact n4124_0_0j8
  · exact n4124_0_0j9
  · exact n4124_0_0j10
private theorem n4125_0_0j0 : SpanFeatureComponent (atomOwner ⟨4125,by decide⟩) 126 (⟨16632117,26214400,by decide,by decide⟩ : ℚ) (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4125_0_0v (by simp) n4125_0_0t0
private theorem n4125_0_0j1 : SpanFeatureComponent (atomOwner ⟨4125,by decide⟩) 126 (⟨16632117,26214400,by decide,by decide⟩ : ℚ) (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4125_0_0v (by simp) n4125_0_0t1
private theorem n4125_0_0j2 : SpanFeatureComponent (atomOwner ⟨4125,by decide⟩) 126 (⟨16632117,26214400,by decide,by decide⟩ : ℚ) (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4125_0_0v (by simp) n4125_0_0t2
private theorem n4125_0_0j3 : SpanFeatureComponent (atomOwner ⟨4125,by decide⟩) 126 (⟨16632117,26214400,by decide,by decide⟩ : ℚ) (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4125_0_0v (by simp) n4125_0_0t3
private theorem n4125_0_0j5 : SpanFeatureComponent (atomOwner ⟨4125,by decide⟩) 126 (⟨16632117,26214400,by decide,by decide⟩ : ℚ) (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4125_0_0v (by simp) n4125_0_0t5
private theorem n4125_0_0j6 : SpanFeatureComponent (atomOwner ⟨4125,by decide⟩) 126 (⟨16632117,26214400,by decide,by decide⟩ : ℚ) (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4125_0_0v (fun _ => activeSpan126) n4125_0_0t6
private theorem n4125_0_0j7 : SpanFeatureComponent (atomOwner ⟨4125,by decide⟩) 126 (⟨16632117,26214400,by decide,by decide⟩ : ℚ) (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4125_0_0v (by simp) n4125_0_0t7
private theorem n4125_0_0j8 : SpanFeatureComponent (atomOwner ⟨4125,by decide⟩) 126 (⟨16632117,26214400,by decide,by decide⟩ : ℚ) (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4125_0_0v (by simp) n4125_0_0t8
private theorem n4125_0_0j9 : SpanFeatureComponent (atomOwner ⟨4125,by decide⟩) 126 (⟨16632117,26214400,by decide,by decide⟩ : ℚ) (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4125_0_0v (by simp) n4125_0_0t9
private theorem n4125_0_0j4 : SpanFeatureComponent (atomOwner ⟨4125,by decide⟩) 126 (⟨16632117,26214400,by decide,by decide⟩ : ℚ) (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4125_valid endpointValue4126_valid endpointPass4125_4
private theorem n4125_0_0j10 : SpanFeatureComponent (atomOwner ⟨4125,by decide⟩) 126 (⟨16632117,26214400,by decide,by decide⟩ : ℚ) (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4125_valid endpointValue4126_valid endpointPass4125_10
theorem atomReplay4125 : Numerics.SpanFeatureBounds (atomOwner ⟨4125,by decide⟩) (atomSpan ⟨4125,by decide⟩) (atomLeft ⟨4125,by decide⟩) (atomRight ⟨4125,by decide⟩) := by
  have hs : atomSpan ⟨4125,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4125,by decide⟩ = (⟨16632117,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4125,by decide⟩ = (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4125_0_0j0
  · exact n4125_0_0j1
  · exact n4125_0_0j2
  · exact n4125_0_0j3
  · exact n4125_0_0j4
  · exact n4125_0_0j5
  · exact n4125_0_0j6
  · exact n4125_0_0j7
  · exact n4125_0_0j8
  · exact n4125_0_0j9
  · exact n4125_0_0j10
private theorem n4126_0_0j0 : SpanFeatureComponent (atomOwner ⟨4126,by decide⟩) 126 (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4126_0_0v (by simp) n4126_0_0t0
private theorem n4126_0_0j1 : SpanFeatureComponent (atomOwner ⟨4126,by decide⟩) 126 (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4126_0_0v (by simp) n4126_0_0t1
private theorem n4126_0_0j2 : SpanFeatureComponent (atomOwner ⟨4126,by decide⟩) 126 (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4126_0_0v (by simp) n4126_0_0t2
private theorem n4126_0_0j3 : SpanFeatureComponent (atomOwner ⟨4126,by decide⟩) 126 (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4126_0_0v (by simp) n4126_0_0t3
private theorem n4126_0_0j5 : SpanFeatureComponent (atomOwner ⟨4126,by decide⟩) 126 (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4126_0_0v (by simp) n4126_0_0t5
private theorem n4126_0_0j6 : SpanFeatureComponent (atomOwner ⟨4126,by decide⟩) 126 (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4126_0_0v (fun _ => activeSpan126) n4126_0_0t6
private theorem n4126_0_0j7 : SpanFeatureComponent (atomOwner ⟨4126,by decide⟩) 126 (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4126_0_0v (by simp) n4126_0_0t7
private theorem n4126_0_0j8 : SpanFeatureComponent (atomOwner ⟨4126,by decide⟩) 126 (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4126_0_0v (by simp) n4126_0_0t8
private theorem n4126_0_0j9 : SpanFeatureComponent (atomOwner ⟨4126,by decide⟩) 126 (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4126_0_0v (by simp) n4126_0_0t9
private theorem n4126_0_0j4 : SpanFeatureComponent (atomOwner ⟨4126,by decide⟩) 126 (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4126_valid endpointValue4127_valid endpointPass4126_4
private theorem n4126_0_0j10 : SpanFeatureComponent (atomOwner ⟨4126,by decide⟩) 126 (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4126_valid endpointValue4127_valid endpointPass4126_10
theorem atomReplay4126 : Numerics.SpanFeatureBounds (atomOwner ⟨4126,by decide⟩) (atomSpan ⟨4126,by decide⟩) (atomLeft ⟨4126,by decide⟩) (atomRight ⟨4126,by decide⟩) := by
  have hs : atomSpan ⟨4126,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4126,by decide⟩ = (⟨28740583907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4126,by decide⟩ = (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4126_0_0j0
  · exact n4126_0_0j1
  · exact n4126_0_0j2
  · exact n4126_0_0j3
  · exact n4126_0_0j4
  · exact n4126_0_0j5
  · exact n4126_0_0j6
  · exact n4126_0_0j7
  · exact n4126_0_0j8
  · exact n4126_0_0j9
  · exact n4126_0_0j10
private theorem n4127_0_0j0 : SpanFeatureComponent (atomOwner ⟨4127,by decide⟩) 126 (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4127_0_0v (by simp) n4127_0_0t0
private theorem n4127_0_0j1 : SpanFeatureComponent (atomOwner ⟨4127,by decide⟩) 126 (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4127_0_0v (by simp) n4127_0_0t1
private theorem n4127_0_0j2 : SpanFeatureComponent (atomOwner ⟨4127,by decide⟩) 126 (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4127_0_0v (by simp) n4127_0_0t2
private theorem n4127_0_0j3 : SpanFeatureComponent (atomOwner ⟨4127,by decide⟩) 126 (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4127_0_0v (by simp) n4127_0_0t3
private theorem n4127_0_0j5 : SpanFeatureComponent (atomOwner ⟨4127,by decide⟩) 126 (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4127_0_0v (by simp) n4127_0_0t5
private theorem n4127_0_0j6 : SpanFeatureComponent (atomOwner ⟨4127,by decide⟩) 126 (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4127_0_0v (fun _ => activeSpan126) n4127_0_0t6
private theorem n4127_0_0j7 : SpanFeatureComponent (atomOwner ⟨4127,by decide⟩) 126 (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4127_0_0v (by simp) n4127_0_0t7
private theorem n4127_0_0j8 : SpanFeatureComponent (atomOwner ⟨4127,by decide⟩) 126 (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4127_0_0v (by simp) n4127_0_0t8
private theorem n4127_0_0j9 : SpanFeatureComponent (atomOwner ⟨4127,by decide⟩) 126 (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4127_0_0v (by simp) n4127_0_0t9
private theorem n4127_0_0j4 : SpanFeatureComponent (atomOwner ⟨4127,by decide⟩) 126 (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4127_valid endpointValue4128_valid endpointPass4127_4
private theorem n4127_0_0j10 : SpanFeatureComponent (atomOwner ⟨4127,by decide⟩) 126 (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4127_valid endpointValue4128_valid endpointPass4127_10
theorem atomReplay4127 : Numerics.SpanFeatureBounds (atomOwner ⟨4127,by decide⟩) (atomSpan ⟨4127,by decide⟩) (atomLeft ⟨4127,by decide⟩) (atomRight ⟨4127,by decide⟩) := by
  have hs : atomSpan ⟨4127,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4127,by decide⟩ = (⟨3592608533,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4127,by decide⟩ = (⟨1064487083,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4127_0_0j0
  · exact n4127_0_0j1
  · exact n4127_0_0j2
  · exact n4127_0_0j3
  · exact n4127_0_0j4
  · exact n4127_0_0j5
  · exact n4127_0_0j6
  · exact n4127_0_0j7
  · exact n4127_0_0j8
  · exact n4127_0_0j9
  · exact n4127_0_0j10

theorem replayPart128 : CoversIndices AtomReplayed 4096 4128 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4096 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4096
  · intro h
    exact atomReplay4097
  · intro h
    exact atomReplay4098
  · intro h
    exact atomReplay4099
  · intro h
    exact atomReplay4100
  · intro h
    exact atomReplay4101
  · intro h
    exact atomReplay4102
  · intro h
    exact atomReplay4103
  · intro h
    exact atomReplay4104
  · intro h
    exact atomReplay4105
  · intro h
    exact atomReplay4106
  · intro h
    exact atomReplay4107
  · intro h
    exact atomReplay4108
  · intro h
    exact atomReplay4109
  · intro h
    exact atomReplay4110
  · intro h
    exact atomReplay4111
  · intro h
    exact atomReplay4112
  · intro h
    exact atomReplay4113
  · intro h
    exact atomReplay4114
  · intro h
    exact atomReplay4115
  · intro h
    exact atomReplay4116
  · intro h
    exact atomReplay4117
  · intro h
    exact atomReplay4118
  · intro h
    exact atomReplay4119
  · intro h
    exact atomReplay4120
  · intro h
    exact atomReplay4121
  · intro h
    exact atomReplay4122
  · intro h
    exact atomReplay4123
  · intro h
    exact atomReplay4124
  · intro h
    exact atomReplay4125
  · intro h
    exact atomReplay4126
  · intro h
    exact atomReplay4127
end Frankl.CertificateFeature
