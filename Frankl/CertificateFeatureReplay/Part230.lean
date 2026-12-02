import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part230
import Frankl.CertificateFeatureReplay.Part228
import Frankl.CertificateActiveSets.Part032
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7360_0_0j0 : SpanFeatureComponent (atomOwner ⟨7360,by decide⟩) 131 (⟨138372207,209715200,by decide,by decide⟩ : ℚ) (⟨58376483,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7360_0_0v (by simp) n7360_0_0t0
private theorem n7360_0_0j1 : SpanFeatureComponent (atomOwner ⟨7360,by decide⟩) 131 (⟨138372207,209715200,by decide,by decide⟩ : ℚ) (⟨58376483,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7360_0_0v (by simp) n7360_0_0t1
private theorem n7360_0_0j2 : SpanFeatureComponent (atomOwner ⟨7360,by decide⟩) 131 (⟨138372207,209715200,by decide,by decide⟩ : ℚ) (⟨58376483,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7360_0_0v (by simp) n7360_0_0t2
private theorem n7360_0_0j3 : SpanFeatureComponent (atomOwner ⟨7360,by decide⟩) 131 (⟨138372207,209715200,by decide,by decide⟩ : ℚ) (⟨58376483,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7360_0_0v (by simp) n7360_0_0t3
private theorem n7360_0_0j5 : SpanFeatureComponent (atomOwner ⟨7360,by decide⟩) 131 (⟨138372207,209715200,by decide,by decide⟩ : ℚ) (⟨58376483,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7360_0_0v (by simp) n7360_0_0t5
private theorem n7360_0_0j6 : SpanFeatureComponent (atomOwner ⟨7360,by decide⟩) 131 (⟨138372207,209715200,by decide,by decide⟩ : ℚ) (⟨58376483,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7360_0_0v (fun _ => activeSpan131) n7360_0_0t6
private theorem n7360_0_0j7 : SpanFeatureComponent (atomOwner ⟨7360,by decide⟩) 131 (⟨138372207,209715200,by decide,by decide⟩ : ℚ) (⟨58376483,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7360_0_0v (by simp) n7360_0_0t7
private theorem n7360_0_0j8 : SpanFeatureComponent (atomOwner ⟨7360,by decide⟩) 131 (⟨138372207,209715200,by decide,by decide⟩ : ℚ) (⟨58376483,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7360_0_0v (by simp) n7360_0_0t8
private theorem n7360_0_0j9 : SpanFeatureComponent (atomOwner ⟨7360,by decide⟩) 131 (⟨138372207,209715200,by decide,by decide⟩ : ℚ) (⟨58376483,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7360_0_0v (by simp) n7360_0_0t9
private theorem n7360_0_0j4 : SpanFeatureComponent (atomOwner ⟨7360,by decide⟩) 131 (⟨138372207,209715200,by decide,by decide⟩ : ℚ) (⟨58376483,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7360_valid endpointValue7361_valid endpointPass7360_4
private theorem n7360_0_0j10 : SpanFeatureComponent (atomOwner ⟨7360,by decide⟩) 131 (⟨138372207,209715200,by decide,by decide⟩ : ℚ) (⟨58376483,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7360_valid endpointValue7361_valid endpointPass7360_10
theorem atomReplay7360 : Numerics.SpanFeatureBounds (atomOwner ⟨7360,by decide⟩) (atomSpan ⟨7360,by decide⟩) (atomLeft ⟨7360,by decide⟩) (atomRight ⟨7360,by decide⟩) := by
  have hs : atomSpan ⟨7360,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7360,by decide⟩ = (⟨138372207,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7360,by decide⟩ = (⟨58376483,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7360_0_0j0
  · exact n7360_0_0j1
  · exact n7360_0_0j2
  · exact n7360_0_0j3
  · exact n7360_0_0j4
  · exact n7360_0_0j5
  · exact n7360_0_0j6
  · exact n7360_0_0j7
  · exact n7360_0_0j8
  · exact n7360_0_0j9
  · exact n7360_0_0j10
private theorem n7361_0_0j0 : SpanFeatureComponent (atomOwner ⟨7361,by decide⟩) 131 (⟨58376483,88473600,by decide,by decide⟩ : ℚ) (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7361_0_0v (by simp) n7361_0_0t0
private theorem n7361_0_0j1 : SpanFeatureComponent (atomOwner ⟨7361,by decide⟩) 131 (⟨58376483,88473600,by decide,by decide⟩ : ℚ) (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7361_0_0v (by simp) n7361_0_0t1
private theorem n7361_0_0j2 : SpanFeatureComponent (atomOwner ⟨7361,by decide⟩) 131 (⟨58376483,88473600,by decide,by decide⟩ : ℚ) (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7361_0_0v (by simp) n7361_0_0t2
private theorem n7361_0_0j3 : SpanFeatureComponent (atomOwner ⟨7361,by decide⟩) 131 (⟨58376483,88473600,by decide,by decide⟩ : ℚ) (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7361_0_0v (by simp) n7361_0_0t3
private theorem n7361_0_0j5 : SpanFeatureComponent (atomOwner ⟨7361,by decide⟩) 131 (⟨58376483,88473600,by decide,by decide⟩ : ℚ) (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7361_0_0v (by simp) n7361_0_0t5
private theorem n7361_0_0j6 : SpanFeatureComponent (atomOwner ⟨7361,by decide⟩) 131 (⟨58376483,88473600,by decide,by decide⟩ : ℚ) (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7361_0_0v (fun _ => activeSpan131) n7361_0_0t6
private theorem n7361_0_0j7 : SpanFeatureComponent (atomOwner ⟨7361,by decide⟩) 131 (⟨58376483,88473600,by decide,by decide⟩ : ℚ) (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7361_0_0v (by simp) n7361_0_0t7
private theorem n7361_0_0j8 : SpanFeatureComponent (atomOwner ⟨7361,by decide⟩) 131 (⟨58376483,88473600,by decide,by decide⟩ : ℚ) (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7361_0_0v (by simp) n7361_0_0t8
private theorem n7361_0_0j9 : SpanFeatureComponent (atomOwner ⟨7361,by decide⟩) 131 (⟨58376483,88473600,by decide,by decide⟩ : ℚ) (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7361_0_0v (by simp) n7361_0_0t9
private theorem n7361_0_0j4 : SpanFeatureComponent (atomOwner ⟨7361,by decide⟩) 131 (⟨58376483,88473600,by decide,by decide⟩ : ℚ) (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7361_valid endpointValue7362_valid endpointPass7361_4
private theorem n7361_0_0j10 : SpanFeatureComponent (atomOwner ⟨7361,by decide⟩) 131 (⟨58376483,88473600,by decide,by decide⟩ : ℚ) (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7361_valid endpointValue7362_valid endpointPass7361_10
theorem atomReplay7361 : Numerics.SpanFeatureBounds (atomOwner ⟨7361,by decide⟩) (atomSpan ⟨7361,by decide⟩) (atomLeft ⟨7361,by decide⟩) (atomRight ⟨7361,by decide⟩) := by
  have hs : atomSpan ⟨7361,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7361,by decide⟩ = (⟨58376483,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7361,by decide⟩ = (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7361_0_0j0
  · exact n7361_0_0j1
  · exact n7361_0_0j2
  · exact n7361_0_0j3
  · exact n7361_0_0j4
  · exact n7361_0_0j5
  · exact n7361_0_0j6
  · exact n7361_0_0j7
  · exact n7361_0_0j8
  · exact n7361_0_0j9
  · exact n7361_0_0j10
private theorem n7362_0_0j0 : SpanFeatureComponent (atomOwner ⟨7362,by decide⟩) 131 (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) (⟨17297143,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7362_0_0v (by simp) n7362_0_0t0
private theorem n7362_0_0j1 : SpanFeatureComponent (atomOwner ⟨7362,by decide⟩) 131 (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) (⟨17297143,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7362_0_0v (by simp) n7362_0_0t1
private theorem n7362_0_0j2 : SpanFeatureComponent (atomOwner ⟨7362,by decide⟩) 131 (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) (⟨17297143,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7362_0_0v (by simp) n7362_0_0t2
private theorem n7362_0_0j3 : SpanFeatureComponent (atomOwner ⟨7362,by decide⟩) 131 (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) (⟨17297143,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7362_0_0v (by simp) n7362_0_0t3
private theorem n7362_0_0j5 : SpanFeatureComponent (atomOwner ⟨7362,by decide⟩) 131 (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) (⟨17297143,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7362_0_0v (by simp) n7362_0_0t5
private theorem n7362_0_0j6 : SpanFeatureComponent (atomOwner ⟨7362,by decide⟩) 131 (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) (⟨17297143,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7362_0_0v (fun _ => activeSpan131) n7362_0_0t6
private theorem n7362_0_0j7 : SpanFeatureComponent (atomOwner ⟨7362,by decide⟩) 131 (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) (⟨17297143,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7362_0_0v (by simp) n7362_0_0t7
private theorem n7362_0_0j8 : SpanFeatureComponent (atomOwner ⟨7362,by decide⟩) 131 (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) (⟨17297143,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7362_0_0v (by simp) n7362_0_0t8
private theorem n7362_0_0j9 : SpanFeatureComponent (atomOwner ⟨7362,by decide⟩) 131 (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) (⟨17297143,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7362_0_0v (by simp) n7362_0_0t9
private theorem n7362_0_0j4 : SpanFeatureComponent (atomOwner ⟨7362,by decide⟩) 131 (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) (⟨17297143,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7362_valid endpointValue7363_valid endpointPass7362_4
private theorem n7362_0_0j10 : SpanFeatureComponent (atomOwner ⟨7362,by decide⟩) 131 (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) (⟨17297143,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7362_valid endpointValue7363_valid endpointPass7362_10
theorem atomReplay7362 : Numerics.SpanFeatureBounds (atomOwner ⟨7362,by decide⟩) (atomSpan ⟨7362,by decide⟩) (atomLeft ⟨7362,by decide⟩) (atomRight ⟨7362,by decide⟩) := by
  have hs : atomSpan ⟨7362,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7362,by decide⟩ = (⟨3736139347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7362,by decide⟩ = (⟨17297143,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7362_0_0j0
  · exact n7362_0_0j1
  · exact n7362_0_0j2
  · exact n7362_0_0j3
  · exact n7362_0_0j4
  · exact n7362_0_0j5
  · exact n7362_0_0j6
  · exact n7362_0_0j7
  · exact n7362_0_0j8
  · exact n7362_0_0j9
  · exact n7362_0_0j10
private theorem n7363_0_0j0 : SpanFeatureComponent (atomOwner ⟨7363,by decide⟩) 131 (⟨17297143,26214400,by decide,by decide⟩ : ℚ) (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7363_0_0v (by simp) n7363_0_0t0
private theorem n7363_0_0j1 : SpanFeatureComponent (atomOwner ⟨7363,by decide⟩) 131 (⟨17297143,26214400,by decide,by decide⟩ : ℚ) (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7363_0_0v (by simp) n7363_0_0t1
private theorem n7363_0_0j2 : SpanFeatureComponent (atomOwner ⟨7363,by decide⟩) 131 (⟨17297143,26214400,by decide,by decide⟩ : ℚ) (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7363_0_0v (by simp) n7363_0_0t2
private theorem n7363_0_0j3 : SpanFeatureComponent (atomOwner ⟨7363,by decide⟩) 131 (⟨17297143,26214400,by decide,by decide⟩ : ℚ) (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7363_0_0v (by simp) n7363_0_0t3
private theorem n7363_0_0j5 : SpanFeatureComponent (atomOwner ⟨7363,by decide⟩) 131 (⟨17297143,26214400,by decide,by decide⟩ : ℚ) (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7363_0_0v (by simp) n7363_0_0t5
private theorem n7363_0_0j6 : SpanFeatureComponent (atomOwner ⟨7363,by decide⟩) 131 (⟨17297143,26214400,by decide,by decide⟩ : ℚ) (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7363_0_0v (fun _ => activeSpan131) n7363_0_0t6
private theorem n7363_0_0j7 : SpanFeatureComponent (atomOwner ⟨7363,by decide⟩) 131 (⟨17297143,26214400,by decide,by decide⟩ : ℚ) (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7363_0_0v (by simp) n7363_0_0t7
private theorem n7363_0_0j8 : SpanFeatureComponent (atomOwner ⟨7363,by decide⟩) 131 (⟨17297143,26214400,by decide,by decide⟩ : ℚ) (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7363_0_0v (by simp) n7363_0_0t8
private theorem n7363_0_0j9 : SpanFeatureComponent (atomOwner ⟨7363,by decide⟩) 131 (⟨17297143,26214400,by decide,by decide⟩ : ℚ) (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7363_0_0v (by simp) n7363_0_0t9
private theorem n7363_0_0j4 : SpanFeatureComponent (atomOwner ⟨7363,by decide⟩) 131 (⟨17297143,26214400,by decide,by decide⟩ : ℚ) (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7363_valid endpointValue7364_valid endpointPass7363_4
private theorem n7363_0_0j10 : SpanFeatureComponent (atomOwner ⟨7363,by decide⟩) 131 (⟨17297143,26214400,by decide,by decide⟩ : ℚ) (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7363_valid endpointValue7364_valid endpointPass7363_10
theorem atomReplay7363 : Numerics.SpanFeatureBounds (atomOwner ⟨7363,by decide⟩) (atomSpan ⟨7363,by decide⟩) (atomLeft ⟨7363,by decide⟩) (atomRight ⟨7363,by decide⟩) := by
  have hs : atomSpan ⟨7363,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7363,by decide⟩ = (⟨17297143,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7363,by decide⟩ = (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7363_0_0j0
  · exact n7363_0_0j1
  · exact n7363_0_0j2
  · exact n7363_0_0j3
  · exact n7363_0_0j4
  · exact n7363_0_0j5
  · exact n7363_0_0j6
  · exact n7363_0_0j7
  · exact n7363_0_0j8
  · exact n7363_0_0j9
  · exact n7363_0_0j10
private theorem n7364_0_0j0 : SpanFeatureComponent (atomOwner ⟨7364,by decide⟩) 131 (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) (⟨7297397,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7364_0_0v (by simp) n7364_0_0t0
private theorem n7364_0_0j1 : SpanFeatureComponent (atomOwner ⟨7364,by decide⟩) 131 (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) (⟨7297397,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7364_0_0v (by simp) n7364_0_0t1
private theorem n7364_0_0j2 : SpanFeatureComponent (atomOwner ⟨7364,by decide⟩) 131 (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) (⟨7297397,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7364_0_0v (by simp) n7364_0_0t2
private theorem n7364_0_0j3 : SpanFeatureComponent (atomOwner ⟨7364,by decide⟩) 131 (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) (⟨7297397,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7364_0_0v (by simp) n7364_0_0t3
private theorem n7364_0_0j5 : SpanFeatureComponent (atomOwner ⟨7364,by decide⟩) 131 (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) (⟨7297397,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7364_0_0v (by simp) n7364_0_0t5
private theorem n7364_0_0j6 : SpanFeatureComponent (atomOwner ⟨7364,by decide⟩) 131 (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) (⟨7297397,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7364_0_0v (fun _ => activeSpan131) n7364_0_0t6
private theorem n7364_0_0j7 : SpanFeatureComponent (atomOwner ⟨7364,by decide⟩) 131 (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) (⟨7297397,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7364_0_0v (by simp) n7364_0_0t7
private theorem n7364_0_0j8 : SpanFeatureComponent (atomOwner ⟨7364,by decide⟩) 131 (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) (⟨7297397,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7364_0_0v (by simp) n7364_0_0t8
private theorem n7364_0_0j9 : SpanFeatureComponent (atomOwner ⟨7364,by decide⟩) 131 (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) (⟨7297397,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7364_0_0v (by simp) n7364_0_0t9
private theorem n7364_0_0j4 : SpanFeatureComponent (atomOwner ⟨7364,by decide⟩) 131 (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) (⟨7297397,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7364_valid endpointValue7365_valid endpointPass7364_4
private theorem n7364_0_0j10 : SpanFeatureComponent (atomOwner ⟨7364,by decide⟩) 131 (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) (⟨7297397,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7364_valid endpointValue7365_valid endpointPass7364_10
theorem atomReplay7364 : Numerics.SpanFeatureBounds (atomOwner ⟨7364,by decide⟩) (atomSpan ⟨7364,by decide⟩) (atomLeft ⟨7364,by decide⟩) (atomRight ⟨7364,by decide⟩) := by
  have hs : atomSpan ⟨7364,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7364,by decide⟩ = (⟨3736225529,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7364,by decide⟩ = (⟨7297397,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7364_0_0j0
  · exact n7364_0_0j1
  · exact n7364_0_0j2
  · exact n7364_0_0j3
  · exact n7364_0_0j4
  · exact n7364_0_0j5
  · exact n7364_0_0j6
  · exact n7364_0_0j7
  · exact n7364_0_0j8
  · exact n7364_0_0j9
  · exact n7364_0_0j10
private theorem n7365_0_0j0 : SpanFeatureComponent (atomOwner ⟨7365,by decide⟩) 131 (⟨7297397,11059200,by decide,by decide⟩ : ℚ) (⟨138381781,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7365_0_0v (by simp) n7365_0_0t0
private theorem n7365_0_0j1 : SpanFeatureComponent (atomOwner ⟨7365,by decide⟩) 131 (⟨7297397,11059200,by decide,by decide⟩ : ℚ) (⟨138381781,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7365_0_0v (by simp) n7365_0_0t1
private theorem n7365_0_0j2 : SpanFeatureComponent (atomOwner ⟨7365,by decide⟩) 131 (⟨7297397,11059200,by decide,by decide⟩ : ℚ) (⟨138381781,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7365_0_0v (by simp) n7365_0_0t2
private theorem n7365_0_0j3 : SpanFeatureComponent (atomOwner ⟨7365,by decide⟩) 131 (⟨7297397,11059200,by decide,by decide⟩ : ℚ) (⟨138381781,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7365_0_0v (by simp) n7365_0_0t3
private theorem n7365_0_0j5 : SpanFeatureComponent (atomOwner ⟨7365,by decide⟩) 131 (⟨7297397,11059200,by decide,by decide⟩ : ℚ) (⟨138381781,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7365_0_0v (by simp) n7365_0_0t5
private theorem n7365_0_0j6 : SpanFeatureComponent (atomOwner ⟨7365,by decide⟩) 131 (⟨7297397,11059200,by decide,by decide⟩ : ℚ) (⟨138381781,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7365_0_0v (fun _ => activeSpan131) n7365_0_0t6
private theorem n7365_0_0j7 : SpanFeatureComponent (atomOwner ⟨7365,by decide⟩) 131 (⟨7297397,11059200,by decide,by decide⟩ : ℚ) (⟨138381781,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7365_0_0v (by simp) n7365_0_0t7
private theorem n7365_0_0j8 : SpanFeatureComponent (atomOwner ⟨7365,by decide⟩) 131 (⟨7297397,11059200,by decide,by decide⟩ : ℚ) (⟨138381781,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7365_0_0v (by simp) n7365_0_0t8
private theorem n7365_0_0j9 : SpanFeatureComponent (atomOwner ⟨7365,by decide⟩) 131 (⟨7297397,11059200,by decide,by decide⟩ : ℚ) (⟨138381781,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7365_0_0v (by simp) n7365_0_0t9
private theorem n7365_0_0j4 : SpanFeatureComponent (atomOwner ⟨7365,by decide⟩) 131 (⟨7297397,11059200,by decide,by decide⟩ : ℚ) (⟨138381781,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7365_valid endpointValue7366_valid endpointPass7365_4
private theorem n7365_0_0j10 : SpanFeatureComponent (atomOwner ⟨7365,by decide⟩) 131 (⟨7297397,11059200,by decide,by decide⟩ : ℚ) (⟨138381781,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7365_valid endpointValue7366_valid endpointPass7365_10
theorem atomReplay7365 : Numerics.SpanFeatureBounds (atomOwner ⟨7365,by decide⟩) (atomSpan ⟨7365,by decide⟩) (atomLeft ⟨7365,by decide⟩) (atomRight ⟨7365,by decide⟩) := by
  have hs : atomSpan ⟨7365,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7365,by decide⟩ = (⟨7297397,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7365,by decide⟩ = (⟨138381781,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7365_0_0j0
  · exact n7365_0_0j1
  · exact n7365_0_0j2
  · exact n7365_0_0j3
  · exact n7365_0_0j4
  · exact n7365_0_0j5
  · exact n7365_0_0j6
  · exact n7365_0_0j7
  · exact n7365_0_0j8
  · exact n7365_0_0j9
  · exact n7365_0_0j10
private theorem n7366_0_0j0 : SpanFeatureComponent (atomOwner ⟨7366,by decide⟩) 131 (⟨138381781,209715200,by decide,by decide⟩ : ℚ) (⟨467043499,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7366_0_0v (by simp) n7366_0_0t0
private theorem n7366_0_0j1 : SpanFeatureComponent (atomOwner ⟨7366,by decide⟩) 131 (⟨138381781,209715200,by decide,by decide⟩ : ℚ) (⟨467043499,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7366_0_0v (by simp) n7366_0_0t1
private theorem n7366_0_0j2 : SpanFeatureComponent (atomOwner ⟨7366,by decide⟩) 131 (⟨138381781,209715200,by decide,by decide⟩ : ℚ) (⟨467043499,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7366_0_0v (by simp) n7366_0_0t2
private theorem n7366_0_0j3 : SpanFeatureComponent (atomOwner ⟨7366,by decide⟩) 131 (⟨138381781,209715200,by decide,by decide⟩ : ℚ) (⟨467043499,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7366_0_0v (by simp) n7366_0_0t3
private theorem n7366_0_0j5 : SpanFeatureComponent (atomOwner ⟨7366,by decide⟩) 131 (⟨138381781,209715200,by decide,by decide⟩ : ℚ) (⟨467043499,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7366_0_0v (by simp) n7366_0_0t5
private theorem n7366_0_0j6 : SpanFeatureComponent (atomOwner ⟨7366,by decide⟩) 131 (⟨138381781,209715200,by decide,by decide⟩ : ℚ) (⟨467043499,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7366_0_0v (fun _ => activeSpan131) n7366_0_0t6
private theorem n7366_0_0j7 : SpanFeatureComponent (atomOwner ⟨7366,by decide⟩) 131 (⟨138381781,209715200,by decide,by decide⟩ : ℚ) (⟨467043499,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7366_0_0v (by simp) n7366_0_0t7
private theorem n7366_0_0j8 : SpanFeatureComponent (atomOwner ⟨7366,by decide⟩) 131 (⟨138381781,209715200,by decide,by decide⟩ : ℚ) (⟨467043499,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7366_0_0v (by simp) n7366_0_0t8
private theorem n7366_0_0j9 : SpanFeatureComponent (atomOwner ⟨7366,by decide⟩) 131 (⟨138381781,209715200,by decide,by decide⟩ : ℚ) (⟨467043499,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7366_0_0v (by simp) n7366_0_0t9
private theorem n7366_0_0j4 : SpanFeatureComponent (atomOwner ⟨7366,by decide⟩) 131 (⟨138381781,209715200,by decide,by decide⟩ : ℚ) (⟨467043499,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7366_valid endpointValue7367_valid endpointPass7366_4
private theorem n7366_0_0j10 : SpanFeatureComponent (atomOwner ⟨7366,by decide⟩) 131 (⟨138381781,209715200,by decide,by decide⟩ : ℚ) (⟨467043499,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7366_valid endpointValue7367_valid endpointPass7366_10
theorem atomReplay7366 : Numerics.SpanFeatureBounds (atomOwner ⟨7366,by decide⟩) (atomSpan ⟨7366,by decide⟩) (atomLeft ⟨7366,by decide⟩) (atomRight ⟨7366,by decide⟩) := by
  have hs : atomSpan ⟨7366,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7366,by decide⟩ = (⟨138381781,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7366,by decide⟩ = (⟨467043499,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7366_0_0j0
  · exact n7366_0_0j1
  · exact n7366_0_0j2
  · exact n7366_0_0j3
  · exact n7366_0_0j4
  · exact n7366_0_0j5
  · exact n7366_0_0j6
  · exact n7366_0_0j7
  · exact n7366_0_0j8
  · exact n7366_0_0j9
  · exact n7366_0_0j10
private theorem n7367_0_0j0 : SpanFeatureComponent (atomOwner ⟨7367,by decide⟩) 131 (⟨467043499,707788800,by decide,by decide⟩ : ℚ) (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7367_0_0v (by simp) n7367_0_0t0
private theorem n7367_0_0j1 : SpanFeatureComponent (atomOwner ⟨7367,by decide⟩) 131 (⟨467043499,707788800,by decide,by decide⟩ : ℚ) (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7367_0_0v (by simp) n7367_0_0t1
private theorem n7367_0_0j2 : SpanFeatureComponent (atomOwner ⟨7367,by decide⟩) 131 (⟨467043499,707788800,by decide,by decide⟩ : ℚ) (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7367_0_0v (by simp) n7367_0_0t2
private theorem n7367_0_0j3 : SpanFeatureComponent (atomOwner ⟨7367,by decide⟩) 131 (⟨467043499,707788800,by decide,by decide⟩ : ℚ) (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7367_0_0v (by simp) n7367_0_0t3
private theorem n7367_0_0j5 : SpanFeatureComponent (atomOwner ⟨7367,by decide⟩) 131 (⟨467043499,707788800,by decide,by decide⟩ : ℚ) (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7367_0_0v (by simp) n7367_0_0t5
private theorem n7367_0_0j6 : SpanFeatureComponent (atomOwner ⟨7367,by decide⟩) 131 (⟨467043499,707788800,by decide,by decide⟩ : ℚ) (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7367_0_0v (fun _ => activeSpan131) n7367_0_0t6
private theorem n7367_0_0j7 : SpanFeatureComponent (atomOwner ⟨7367,by decide⟩) 131 (⟨467043499,707788800,by decide,by decide⟩ : ℚ) (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7367_0_0v (by simp) n7367_0_0t7
private theorem n7367_0_0j8 : SpanFeatureComponent (atomOwner ⟨7367,by decide⟩) 131 (⟨467043499,707788800,by decide,by decide⟩ : ℚ) (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7367_0_0v (by simp) n7367_0_0t8
private theorem n7367_0_0j9 : SpanFeatureComponent (atomOwner ⟨7367,by decide⟩) 131 (⟨467043499,707788800,by decide,by decide⟩ : ℚ) (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7367_0_0v (by simp) n7367_0_0t9
private theorem n7367_0_0j4 : SpanFeatureComponent (atomOwner ⟨7367,by decide⟩) 131 (⟨467043499,707788800,by decide,by decide⟩ : ℚ) (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7367_valid endpointValue7368_valid endpointPass7367_4
private theorem n7367_0_0j10 : SpanFeatureComponent (atomOwner ⟨7367,by decide⟩) 131 (⟨467043499,707788800,by decide,by decide⟩ : ℚ) (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7367_valid endpointValue7368_valid endpointPass7367_10
theorem atomReplay7367 : Numerics.SpanFeatureBounds (atomOwner ⟨7367,by decide⟩) (atomSpan ⟨7367,by decide⟩) (atomLeft ⟨7367,by decide⟩) (atomRight ⟨7367,by decide⟩) := by
  have hs : atomSpan ⟨7367,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7367,by decide⟩ = (⟨467043499,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7367,by decide⟩ = (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7367_0_0j0
  · exact n7367_0_0j1
  · exact n7367_0_0j2
  · exact n7367_0_0j3
  · exact n7367_0_0j4
  · exact n7367_0_0j5
  · exact n7367_0_0j6
  · exact n7367_0_0j7
  · exact n7367_0_0j8
  · exact n7367_0_0j9
  · exact n7367_0_0j10
private theorem n7368_0_0j0 : SpanFeatureComponent (atomOwner ⟨7368,by decide⟩) 131 (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) (⟨2162283,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7368_0_0v (by simp) n7368_0_0t0
private theorem n7368_0_0j1 : SpanFeatureComponent (atomOwner ⟨7368,by decide⟩) 131 (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) (⟨2162283,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7368_0_0v (by simp) n7368_0_0t1
private theorem n7368_0_0j2 : SpanFeatureComponent (atomOwner ⟨7368,by decide⟩) 131 (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) (⟨2162283,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7368_0_0v (by simp) n7368_0_0t2
private theorem n7368_0_0j3 : SpanFeatureComponent (atomOwner ⟨7368,by decide⟩) 131 (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) (⟨2162283,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7368_0_0v (by simp) n7368_0_0t3
private theorem n7368_0_0j5 : SpanFeatureComponent (atomOwner ⟨7368,by decide⟩) 131 (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) (⟨2162283,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7368_0_0v (by simp) n7368_0_0t5
private theorem n7368_0_0j6 : SpanFeatureComponent (atomOwner ⟨7368,by decide⟩) 131 (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) (⟨2162283,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7368_0_0v (fun _ => activeSpan131) n7368_0_0t6
private theorem n7368_0_0j7 : SpanFeatureComponent (atomOwner ⟨7368,by decide⟩) 131 (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) (⟨2162283,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7368_0_0v (by simp) n7368_0_0t7
private theorem n7368_0_0j8 : SpanFeatureComponent (atomOwner ⟨7368,by decide⟩) 131 (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) (⟨2162283,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7368_0_0v (by simp) n7368_0_0t8
private theorem n7368_0_0j9 : SpanFeatureComponent (atomOwner ⟨7368,by decide⟩) 131 (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) (⟨2162283,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7368_0_0v (by simp) n7368_0_0t9
private theorem n7368_0_0j4 : SpanFeatureComponent (atomOwner ⟨7368,by decide⟩) 131 (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) (⟨2162283,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7368_valid endpointValue7369_valid endpointPass7368_4
private theorem n7368_0_0j10 : SpanFeatureComponent (atomOwner ⟨7368,by decide⟩) 131 (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) (⟨2162283,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7368_valid endpointValue7369_valid endpointPass7368_10
theorem atomReplay7368 : Numerics.SpanFeatureBounds (atomOwner ⟨7368,by decide⟩) (atomSpan ⟨7368,by decide⟩) (atomLeft ⟨7368,by decide⟩) (atomRight ⟨7368,by decide⟩) := by
  have hs : atomSpan ⟨7368,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7368,by decide⟩ = (⟨3736386973,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7368,by decide⟩ = (⟨2162283,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7368_0_0j0
  · exact n7368_0_0j1
  · exact n7368_0_0j2
  · exact n7368_0_0j3
  · exact n7368_0_0j4
  · exact n7368_0_0j5
  · exact n7368_0_0j6
  · exact n7368_0_0j7
  · exact n7368_0_0j8
  · exact n7368_0_0j9
  · exact n7368_0_0j10
private theorem n7369_0_0j0 : SpanFeatureComponent (atomOwner ⟨7369,by decide⟩) 131 (⟨2162283,3276800,by decide,by decide⟩ : ℚ) (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7369_0_0v (by simp) n7369_0_0t0
private theorem n7369_0_0j1 : SpanFeatureComponent (atomOwner ⟨7369,by decide⟩) 131 (⟨2162283,3276800,by decide,by decide⟩ : ℚ) (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7369_0_0v (by simp) n7369_0_0t1
private theorem n7369_0_0j2 : SpanFeatureComponent (atomOwner ⟨7369,by decide⟩) 131 (⟨2162283,3276800,by decide,by decide⟩ : ℚ) (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7369_0_0v (by simp) n7369_0_0t2
private theorem n7369_0_0j3 : SpanFeatureComponent (atomOwner ⟨7369,by decide⟩) 131 (⟨2162283,3276800,by decide,by decide⟩ : ℚ) (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7369_0_0v (by simp) n7369_0_0t3
private theorem n7369_0_0j5 : SpanFeatureComponent (atomOwner ⟨7369,by decide⟩) 131 (⟨2162283,3276800,by decide,by decide⟩ : ℚ) (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7369_0_0v (by simp) n7369_0_0t5
private theorem n7369_0_0j6 : SpanFeatureComponent (atomOwner ⟨7369,by decide⟩) 131 (⟨2162283,3276800,by decide,by decide⟩ : ℚ) (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7369_0_0v (fun _ => activeSpan131) n7369_0_0t6
private theorem n7369_0_0j7 : SpanFeatureComponent (atomOwner ⟨7369,by decide⟩) 131 (⟨2162283,3276800,by decide,by decide⟩ : ℚ) (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7369_0_0v (by simp) n7369_0_0t7
private theorem n7369_0_0j8 : SpanFeatureComponent (atomOwner ⟨7369,by decide⟩) 131 (⟨2162283,3276800,by decide,by decide⟩ : ℚ) (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7369_0_0v (by simp) n7369_0_0t8
private theorem n7369_0_0j9 : SpanFeatureComponent (atomOwner ⟨7369,by decide⟩) 131 (⟨2162283,3276800,by decide,by decide⟩ : ℚ) (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7369_0_0v (by simp) n7369_0_0t9
private theorem n7369_0_0j4 : SpanFeatureComponent (atomOwner ⟨7369,by decide⟩) 131 (⟨2162283,3276800,by decide,by decide⟩ : ℚ) (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7369_valid endpointValue7370_valid endpointPass7369_4
private theorem n7369_0_0j10 : SpanFeatureComponent (atomOwner ⟨7369,by decide⟩) 131 (⟨2162283,3276800,by decide,by decide⟩ : ℚ) (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7369_valid endpointValue7370_valid endpointPass7369_10
theorem atomReplay7369 : Numerics.SpanFeatureBounds (atomOwner ⟨7369,by decide⟩) (atomSpan ⟨7369,by decide⟩) (atomLeft ⟨7369,by decide⟩) (atomRight ⟨7369,by decide⟩) := by
  have hs : atomSpan ⟨7369,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7369,by decide⟩ = (⟨2162283,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7369,by decide⟩ = (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7369_0_0j0
  · exact n7369_0_0j1
  · exact n7369_0_0j2
  · exact n7369_0_0j3
  · exact n7369_0_0j4
  · exact n7369_0_0j5
  · exact n7369_0_0j6
  · exact n7369_0_0j7
  · exact n7369_0_0j8
  · exact n7369_0_0j9
  · exact n7369_0_0j10
private theorem n7370_0_0j0 : SpanFeatureComponent (atomOwner ⟨7370,by decide⟩) 131 (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) (⟨467062289,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7370_0_0v (by simp) n7370_0_0t0
private theorem n7370_0_0j1 : SpanFeatureComponent (atomOwner ⟨7370,by decide⟩) 131 (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) (⟨467062289,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7370_0_0v (by simp) n7370_0_0t1
private theorem n7370_0_0j2 : SpanFeatureComponent (atomOwner ⟨7370,by decide⟩) 131 (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) (⟨467062289,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7370_0_0v (by simp) n7370_0_0t2
private theorem n7370_0_0j3 : SpanFeatureComponent (atomOwner ⟨7370,by decide⟩) 131 (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) (⟨467062289,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7370_0_0v (by simp) n7370_0_0t3
private theorem n7370_0_0j5 : SpanFeatureComponent (atomOwner ⟨7370,by decide⟩) 131 (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) (⟨467062289,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7370_0_0v (by simp) n7370_0_0t5
private theorem n7370_0_0j6 : SpanFeatureComponent (atomOwner ⟨7370,by decide⟩) 131 (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) (⟨467062289,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7370_0_0v (fun _ => activeSpan131) n7370_0_0t6
private theorem n7370_0_0j7 : SpanFeatureComponent (atomOwner ⟨7370,by decide⟩) 131 (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) (⟨467062289,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7370_0_0v (by simp) n7370_0_0t7
private theorem n7370_0_0j8 : SpanFeatureComponent (atomOwner ⟨7370,by decide⟩) 131 (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) (⟨467062289,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7370_0_0v (by simp) n7370_0_0t8
private theorem n7370_0_0j9 : SpanFeatureComponent (atomOwner ⟨7370,by decide⟩) 131 (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) (⟨467062289,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7370_0_0v (by simp) n7370_0_0t9
private theorem n7370_0_0j4 : SpanFeatureComponent (atomOwner ⟨7370,by decide⟩) 131 (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) (⟨467062289,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7370_valid endpointValue7371_valid endpointPass7370_4
private theorem n7370_0_0j10 : SpanFeatureComponent (atomOwner ⟨7370,by decide⟩) 131 (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) (⟨467062289,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7370_valid endpointValue7371_valid endpointPass7370_10
theorem atomReplay7370 : Numerics.SpanFeatureBounds (atomOwner ⟨7370,by decide⟩) (atomSpan ⟨7370,by decide⟩) (atomLeft ⟨7370,by decide⟩) (atomRight ⟨7370,by decide⟩) := by
  have hs : atomSpan ⟨7370,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7370,by decide⟩ = (⟨3736462139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7370,by decide⟩ = (⟨467062289,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7370_0_0j0
  · exact n7370_0_0j1
  · exact n7370_0_0j2
  · exact n7370_0_0j3
  · exact n7370_0_0j4
  · exact n7370_0_0j5
  · exact n7370_0_0j6
  · exact n7370_0_0j7
  · exact n7370_0_0j8
  · exact n7370_0_0j9
  · exact n7370_0_0j10
private theorem n7371_0_0j0 : SpanFeatureComponent (atomOwner ⟨7371,by decide⟩) 131 (⟨467062289,707788800,by decide,by decide⟩ : ℚ) (⟨138390131,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7371_0_0v (by simp) n7371_0_0t0
private theorem n7371_0_0j1 : SpanFeatureComponent (atomOwner ⟨7371,by decide⟩) 131 (⟨467062289,707788800,by decide,by decide⟩ : ℚ) (⟨138390131,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7371_0_0v (by simp) n7371_0_0t1
private theorem n7371_0_0j2 : SpanFeatureComponent (atomOwner ⟨7371,by decide⟩) 131 (⟨467062289,707788800,by decide,by decide⟩ : ℚ) (⟨138390131,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7371_0_0v (by simp) n7371_0_0t2
private theorem n7371_0_0j3 : SpanFeatureComponent (atomOwner ⟨7371,by decide⟩) 131 (⟨467062289,707788800,by decide,by decide⟩ : ℚ) (⟨138390131,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7371_0_0v (by simp) n7371_0_0t3
private theorem n7371_0_0j5 : SpanFeatureComponent (atomOwner ⟨7371,by decide⟩) 131 (⟨467062289,707788800,by decide,by decide⟩ : ℚ) (⟨138390131,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7371_0_0v (by simp) n7371_0_0t5
private theorem n7371_0_0j6 : SpanFeatureComponent (atomOwner ⟨7371,by decide⟩) 131 (⟨467062289,707788800,by decide,by decide⟩ : ℚ) (⟨138390131,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7371_0_0v (fun _ => activeSpan131) n7371_0_0t6
private theorem n7371_0_0j7 : SpanFeatureComponent (atomOwner ⟨7371,by decide⟩) 131 (⟨467062289,707788800,by decide,by decide⟩ : ℚ) (⟨138390131,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7371_0_0v (by simp) n7371_0_0t7
private theorem n7371_0_0j8 : SpanFeatureComponent (atomOwner ⟨7371,by decide⟩) 131 (⟨467062289,707788800,by decide,by decide⟩ : ℚ) (⟨138390131,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7371_0_0v (by simp) n7371_0_0t8
private theorem n7371_0_0j9 : SpanFeatureComponent (atomOwner ⟨7371,by decide⟩) 131 (⟨467062289,707788800,by decide,by decide⟩ : ℚ) (⟨138390131,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7371_0_0v (by simp) n7371_0_0t9
private theorem n7371_0_0j4 : SpanFeatureComponent (atomOwner ⟨7371,by decide⟩) 131 (⟨467062289,707788800,by decide,by decide⟩ : ℚ) (⟨138390131,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7371_valid endpointValue7372_valid endpointPass7371_4
private theorem n7371_0_0j10 : SpanFeatureComponent (atomOwner ⟨7371,by decide⟩) 131 (⟨467062289,707788800,by decide,by decide⟩ : ℚ) (⟨138390131,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7371_valid endpointValue7372_valid endpointPass7371_10
theorem atomReplay7371 : Numerics.SpanFeatureBounds (atomOwner ⟨7371,by decide⟩) (atomSpan ⟨7371,by decide⟩) (atomLeft ⟨7371,by decide⟩) (atomRight ⟨7371,by decide⟩) := by
  have hs : atomSpan ⟨7371,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7371,by decide⟩ = (⟨467062289,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7371,by decide⟩ = (⟨138390131,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7371_0_0j0
  · exact n7371_0_0j1
  · exact n7371_0_0j2
  · exact n7371_0_0j3
  · exact n7371_0_0j4
  · exact n7371_0_0j5
  · exact n7371_0_0j6
  · exact n7371_0_0j7
  · exact n7371_0_0j8
  · exact n7371_0_0j9
  · exact n7371_0_0j10
private theorem n7372_0_0j0 : SpanFeatureComponent (atomOwner ⟨7372,by decide⟩) 131 (⟨138390131,209715200,by decide,by decide⟩ : ℚ) (⟨114031,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7372_0_0v (by simp) n7372_0_0t0
private theorem n7372_0_0j1 : SpanFeatureComponent (atomOwner ⟨7372,by decide⟩) 131 (⟨138390131,209715200,by decide,by decide⟩ : ℚ) (⟨114031,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7372_0_0v (by simp) n7372_0_0t1
private theorem n7372_0_0j2 : SpanFeatureComponent (atomOwner ⟨7372,by decide⟩) 131 (⟨138390131,209715200,by decide,by decide⟩ : ℚ) (⟨114031,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7372_0_0v (by simp) n7372_0_0t2
private theorem n7372_0_0j3 : SpanFeatureComponent (atomOwner ⟨7372,by decide⟩) 131 (⟨138390131,209715200,by decide,by decide⟩ : ℚ) (⟨114031,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7372_0_0v (by simp) n7372_0_0t3
private theorem n7372_0_0j5 : SpanFeatureComponent (atomOwner ⟨7372,by decide⟩) 131 (⟨138390131,209715200,by decide,by decide⟩ : ℚ) (⟨114031,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7372_0_0v (by simp) n7372_0_0t5
private theorem n7372_0_0j6 : SpanFeatureComponent (atomOwner ⟨7372,by decide⟩) 131 (⟨138390131,209715200,by decide,by decide⟩ : ℚ) (⟨114031,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7372_0_0v (fun _ => activeSpan131) n7372_0_0t6
private theorem n7372_0_0j7 : SpanFeatureComponent (atomOwner ⟨7372,by decide⟩) 131 (⟨138390131,209715200,by decide,by decide⟩ : ℚ) (⟨114031,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7372_0_0v (by simp) n7372_0_0t7
private theorem n7372_0_0j8 : SpanFeatureComponent (atomOwner ⟨7372,by decide⟩) 131 (⟨138390131,209715200,by decide,by decide⟩ : ℚ) (⟨114031,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7372_0_0v (by simp) n7372_0_0t8
private theorem n7372_0_0j9 : SpanFeatureComponent (atomOwner ⟨7372,by decide⟩) 131 (⟨138390131,209715200,by decide,by decide⟩ : ℚ) (⟨114031,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7372_0_0v (by simp) n7372_0_0t9
private theorem n7372_0_0j4 : SpanFeatureComponent (atomOwner ⟨7372,by decide⟩) 131 (⟨138390131,209715200,by decide,by decide⟩ : ℚ) (⟨114031,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7372_valid endpointValue7373_valid endpointPass7372_4
private theorem n7372_0_0j10 : SpanFeatureComponent (atomOwner ⟨7372,by decide⟩) 131 (⟨138390131,209715200,by decide,by decide⟩ : ℚ) (⟨114031,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7372_valid endpointValue7373_valid endpointPass7372_10
theorem atomReplay7372 : Numerics.SpanFeatureBounds (atomOwner ⟨7372,by decide⟩) (atomSpan ⟨7372,by decide⟩) (atomLeft ⟨7372,by decide⟩) (atomRight ⟨7372,by decide⟩) := by
  have hs : atomSpan ⟨7372,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7372,by decide⟩ = (⟨138390131,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7372,by decide⟩ = (⟨114031,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7372_0_0j0
  · exact n7372_0_0j1
  · exact n7372_0_0j2
  · exact n7372_0_0j3
  · exact n7372_0_0j4
  · exact n7372_0_0j5
  · exact n7372_0_0j6
  · exact n7372_0_0j7
  · exact n7372_0_0j8
  · exact n7372_0_0j9
  · exact n7372_0_0j10
private theorem n7373_0_0j0 : SpanFeatureComponent (atomOwner ⟨7373,by decide⟩) 131 (⟨114031,172800,by decide,by decide⟩ : ℚ) (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7373_0_0v (by simp) n7373_0_0t0
private theorem n7373_0_0j1 : SpanFeatureComponent (atomOwner ⟨7373,by decide⟩) 131 (⟨114031,172800,by decide,by decide⟩ : ℚ) (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7373_0_0v (by simp) n7373_0_0t1
private theorem n7373_0_0j2 : SpanFeatureComponent (atomOwner ⟨7373,by decide⟩) 131 (⟨114031,172800,by decide,by decide⟩ : ℚ) (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7373_0_0v (by simp) n7373_0_0t2
private theorem n7373_0_0j3 : SpanFeatureComponent (atomOwner ⟨7373,by decide⟩) 131 (⟨114031,172800,by decide,by decide⟩ : ℚ) (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7373_0_0v (by simp) n7373_0_0t3
private theorem n7373_0_0j5 : SpanFeatureComponent (atomOwner ⟨7373,by decide⟩) 131 (⟨114031,172800,by decide,by decide⟩ : ℚ) (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7373_0_0v (by simp) n7373_0_0t5
private theorem n7373_0_0j6 : SpanFeatureComponent (atomOwner ⟨7373,by decide⟩) 131 (⟨114031,172800,by decide,by decide⟩ : ℚ) (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7373_0_0v (fun _ => activeSpan131) n7373_0_0t6
private theorem n7373_0_0j7 : SpanFeatureComponent (atomOwner ⟨7373,by decide⟩) 131 (⟨114031,172800,by decide,by decide⟩ : ℚ) (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7373_0_0v (by simp) n7373_0_0t7
private theorem n7373_0_0j8 : SpanFeatureComponent (atomOwner ⟨7373,by decide⟩) 131 (⟨114031,172800,by decide,by decide⟩ : ℚ) (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7373_0_0v (by simp) n7373_0_0t8
private theorem n7373_0_0j9 : SpanFeatureComponent (atomOwner ⟨7373,by decide⟩) 131 (⟨114031,172800,by decide,by decide⟩ : ℚ) (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7373_0_0v (by simp) n7373_0_0t9
private theorem n7373_0_0j4 : SpanFeatureComponent (atomOwner ⟨7373,by decide⟩) 131 (⟨114031,172800,by decide,by decide⟩ : ℚ) (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7373_valid endpointValue7374_valid endpointPass7373_4
private theorem n7373_0_0j10 : SpanFeatureComponent (atomOwner ⟨7373,by decide⟩) 131 (⟨114031,172800,by decide,by decide⟩ : ℚ) (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7373_valid endpointValue7374_valid endpointPass7373_10
theorem atomReplay7373 : Numerics.SpanFeatureBounds (atomOwner ⟨7373,by decide⟩) (atomSpan ⟨7373,by decide⟩) (atomLeft ⟨7373,by decide⟩) (atomRight ⟨7373,by decide⟩) := by
  have hs : atomSpan ⟨7373,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7373,by decide⟩ = (⟨114031,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7373,by decide⟩ = (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7373_0_0j0
  · exact n7373_0_0j1
  · exact n7373_0_0j2
  · exact n7373_0_0j3
  · exact n7373_0_0j4
  · exact n7373_0_0j5
  · exact n7373_0_0j6
  · exact n7373_0_0j7
  · exact n7373_0_0j8
  · exact n7373_0_0j9
  · exact n7373_0_0j10
private theorem n7374_0_0j0 : SpanFeatureComponent (atomOwner ⟨7374,by decide⟩) 131 (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) (⟨17299229,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7374_0_0v (by simp) n7374_0_0t0
private theorem n7374_0_0j1 : SpanFeatureComponent (atomOwner ⟨7374,by decide⟩) 131 (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) (⟨17299229,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7374_0_0v (by simp) n7374_0_0t1
private theorem n7374_0_0j2 : SpanFeatureComponent (atomOwner ⟨7374,by decide⟩) 131 (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) (⟨17299229,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7374_0_0v (by simp) n7374_0_0t2
private theorem n7374_0_0j3 : SpanFeatureComponent (atomOwner ⟨7374,by decide⟩) 131 (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) (⟨17299229,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7374_0_0v (by simp) n7374_0_0t3
private theorem n7374_0_0j5 : SpanFeatureComponent (atomOwner ⟨7374,by decide⟩) 131 (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) (⟨17299229,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7374_0_0v (by simp) n7374_0_0t5
private theorem n7374_0_0j6 : SpanFeatureComponent (atomOwner ⟨7374,by decide⟩) 131 (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) (⟨17299229,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7374_0_0v (fun _ => activeSpan131) n7374_0_0t6
private theorem n7374_0_0j7 : SpanFeatureComponent (atomOwner ⟨7374,by decide⟩) 131 (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) (⟨17299229,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7374_0_0v (by simp) n7374_0_0t7
private theorem n7374_0_0j8 : SpanFeatureComponent (atomOwner ⟨7374,by decide⟩) 131 (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) (⟨17299229,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7374_0_0v (by simp) n7374_0_0t8
private theorem n7374_0_0j9 : SpanFeatureComponent (atomOwner ⟨7374,by decide⟩) 131 (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) (⟨17299229,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7374_0_0v (by simp) n7374_0_0t9
private theorem n7374_0_0j4 : SpanFeatureComponent (atomOwner ⟨7374,by decide⟩) 131 (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) (⟨17299229,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7374_valid endpointValue7375_valid endpointPass7374_4
private theorem n7374_0_0j10 : SpanFeatureComponent (atomOwner ⟨7374,by decide⟩) 131 (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) (⟨17299229,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7374_valid endpointValue7375_valid endpointPass7374_10
theorem atomReplay7374 : Numerics.SpanFeatureBounds (atomOwner ⟨7374,by decide⟩) (atomSpan ⟨7374,by decide⟩) (atomLeft ⟨7374,by decide⟩) (atomRight ⟨7374,by decide⟩) := by
  have hs : atomSpan ⟨7374,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7374,by decide⟩ = (⟨3736601119,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7374,by decide⟩ = (⟨17299229,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7374_0_0j0
  · exact n7374_0_0j1
  · exact n7374_0_0j2
  · exact n7374_0_0j3
  · exact n7374_0_0j4
  · exact n7374_0_0j5
  · exact n7374_0_0j6
  · exact n7374_0_0j7
  · exact n7374_0_0j8
  · exact n7374_0_0j9
  · exact n7374_0_0j10
private theorem n7375_0_0j0 : SpanFeatureComponent (atomOwner ⟨7375,by decide⟩) 131 (⟨17299229,26214400,by decide,by decide⟩ : ℚ) (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7375_0_0v (by simp) n7375_0_0t0
private theorem n7375_0_0j1 : SpanFeatureComponent (atomOwner ⟨7375,by decide⟩) 131 (⟨17299229,26214400,by decide,by decide⟩ : ℚ) (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7375_0_0v (by simp) n7375_0_0t1
private theorem n7375_0_0j2 : SpanFeatureComponent (atomOwner ⟨7375,by decide⟩) 131 (⟨17299229,26214400,by decide,by decide⟩ : ℚ) (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7375_0_0v (by simp) n7375_0_0t2
private theorem n7375_0_0j3 : SpanFeatureComponent (atomOwner ⟨7375,by decide⟩) 131 (⟨17299229,26214400,by decide,by decide⟩ : ℚ) (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7375_0_0v (by simp) n7375_0_0t3
private theorem n7375_0_0j5 : SpanFeatureComponent (atomOwner ⟨7375,by decide⟩) 131 (⟨17299229,26214400,by decide,by decide⟩ : ℚ) (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7375_0_0v (by simp) n7375_0_0t5
private theorem n7375_0_0j6 : SpanFeatureComponent (atomOwner ⟨7375,by decide⟩) 131 (⟨17299229,26214400,by decide,by decide⟩ : ℚ) (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7375_0_0v (fun _ => activeSpan131) n7375_0_0t6
private theorem n7375_0_0j7 : SpanFeatureComponent (atomOwner ⟨7375,by decide⟩) 131 (⟨17299229,26214400,by decide,by decide⟩ : ℚ) (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7375_0_0v (by simp) n7375_0_0t7
private theorem n7375_0_0j8 : SpanFeatureComponent (atomOwner ⟨7375,by decide⟩) 131 (⟨17299229,26214400,by decide,by decide⟩ : ℚ) (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7375_0_0v (by simp) n7375_0_0t8
private theorem n7375_0_0j9 : SpanFeatureComponent (atomOwner ⟨7375,by decide⟩) 131 (⟨17299229,26214400,by decide,by decide⟩ : ℚ) (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7375_0_0v (by simp) n7375_0_0t9
private theorem n7375_0_0j4 : SpanFeatureComponent (atomOwner ⟨7375,by decide⟩) 131 (⟨17299229,26214400,by decide,by decide⟩ : ℚ) (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7375_valid endpointValue7376_valid endpointPass7375_4
private theorem n7375_0_0j10 : SpanFeatureComponent (atomOwner ⟨7375,by decide⟩) 131 (⟨17299229,26214400,by decide,by decide⟩ : ℚ) (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7375_valid endpointValue7376_valid endpointPass7375_10
theorem atomReplay7375 : Numerics.SpanFeatureBounds (atomOwner ⟨7375,by decide⟩) (atomSpan ⟨7375,by decide⟩) (atomLeft ⟨7375,by decide⟩) (atomRight ⟨7375,by decide⟩) := by
  have hs : atomSpan ⟨7375,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7375,by decide⟩ = (⟨17299229,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7375,by decide⟩ = (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7375_0_0j0
  · exact n7375_0_0j1
  · exact n7375_0_0j2
  · exact n7375_0_0j3
  · exact n7375_0_0j4
  · exact n7375_0_0j5
  · exact n7375_0_0j6
  · exact n7375_0_0j7
  · exact n7375_0_0j8
  · exact n7375_0_0j9
  · exact n7375_0_0j10
private theorem n7376_0_0j0 : SpanFeatureComponent (atomOwner ⟨7376,by decide⟩) 131 (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) (⟨58385863,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7376_0_0v (by simp) n7376_0_0t0
private theorem n7376_0_0j1 : SpanFeatureComponent (atomOwner ⟨7376,by decide⟩) 131 (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) (⟨58385863,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7376_0_0v (by simp) n7376_0_0t1
private theorem n7376_0_0j2 : SpanFeatureComponent (atomOwner ⟨7376,by decide⟩) 131 (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) (⟨58385863,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7376_0_0v (by simp) n7376_0_0t2
private theorem n7376_0_0j3 : SpanFeatureComponent (atomOwner ⟨7376,by decide⟩) 131 (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) (⟨58385863,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7376_0_0v (by simp) n7376_0_0t3
private theorem n7376_0_0j5 : SpanFeatureComponent (atomOwner ⟨7376,by decide⟩) 131 (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) (⟨58385863,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7376_0_0v (by simp) n7376_0_0t5
private theorem n7376_0_0j6 : SpanFeatureComponent (atomOwner ⟨7376,by decide⟩) 131 (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) (⟨58385863,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7376_0_0v (fun _ => activeSpan131) n7376_0_0t6
private theorem n7376_0_0j7 : SpanFeatureComponent (atomOwner ⟨7376,by decide⟩) 131 (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) (⟨58385863,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7376_0_0v (by simp) n7376_0_0t7
private theorem n7376_0_0j8 : SpanFeatureComponent (atomOwner ⟨7376,by decide⟩) 131 (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) (⟨58385863,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7376_0_0v (by simp) n7376_0_0t8
private theorem n7376_0_0j9 : SpanFeatureComponent (atomOwner ⟨7376,by decide⟩) 131 (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) (⟨58385863,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7376_0_0v (by simp) n7376_0_0t9
private theorem n7376_0_0j4 : SpanFeatureComponent (atomOwner ⟨7376,by decide⟩) 131 (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) (⟨58385863,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7376_valid endpointValue7377_valid endpointPass7376_4
private theorem n7376_0_0j10 : SpanFeatureComponent (atomOwner ⟨7376,by decide⟩) 131 (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) (⟨58385863,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7376_valid endpointValue7377_valid endpointPass7376_10
theorem atomReplay7376 : Numerics.SpanFeatureBounds (atomOwner ⟨7376,by decide⟩) (atomSpan ⟨7376,by decide⟩) (atomLeft ⟨7376,by decide⟩) (atomRight ⟨7376,by decide⟩) := by
  have hs : atomSpan ⟨7376,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7376,by decide⟩ = (⟨3736664837,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7376,by decide⟩ = (⟨58385863,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7376_0_0j0
  · exact n7376_0_0j1
  · exact n7376_0_0j2
  · exact n7376_0_0j3
  · exact n7376_0_0j4
  · exact n7376_0_0j5
  · exact n7376_0_0j6
  · exact n7376_0_0j7
  · exact n7376_0_0j8
  · exact n7376_0_0j9
  · exact n7376_0_0j10
private theorem n7377_0_0j0 : SpanFeatureComponent (atomOwner ⟨7377,by decide⟩) 131 (⟨58385863,88473600,by decide,by decide⟩ : ℚ) (⟨467094133,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7377_0_0v (by simp) n7377_0_0t0
private theorem n7377_0_0j1 : SpanFeatureComponent (atomOwner ⟨7377,by decide⟩) 131 (⟨58385863,88473600,by decide,by decide⟩ : ℚ) (⟨467094133,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7377_0_0v (by simp) n7377_0_0t1
private theorem n7377_0_0j2 : SpanFeatureComponent (atomOwner ⟨7377,by decide⟩) 131 (⟨58385863,88473600,by decide,by decide⟩ : ℚ) (⟨467094133,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7377_0_0v (by simp) n7377_0_0t2
private theorem n7377_0_0j3 : SpanFeatureComponent (atomOwner ⟨7377,by decide⟩) 131 (⟨58385863,88473600,by decide,by decide⟩ : ℚ) (⟨467094133,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7377_0_0v (by simp) n7377_0_0t3
private theorem n7377_0_0j5 : SpanFeatureComponent (atomOwner ⟨7377,by decide⟩) 131 (⟨58385863,88473600,by decide,by decide⟩ : ℚ) (⟨467094133,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7377_0_0v (by simp) n7377_0_0t5
private theorem n7377_0_0j6 : SpanFeatureComponent (atomOwner ⟨7377,by decide⟩) 131 (⟨58385863,88473600,by decide,by decide⟩ : ℚ) (⟨467094133,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7377_0_0v (fun _ => activeSpan131) n7377_0_0t6
private theorem n7377_0_0j7 : SpanFeatureComponent (atomOwner ⟨7377,by decide⟩) 131 (⟨58385863,88473600,by decide,by decide⟩ : ℚ) (⟨467094133,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7377_0_0v (by simp) n7377_0_0t7
private theorem n7377_0_0j8 : SpanFeatureComponent (atomOwner ⟨7377,by decide⟩) 131 (⟨58385863,88473600,by decide,by decide⟩ : ℚ) (⟨467094133,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7377_0_0v (by simp) n7377_0_0t8
private theorem n7377_0_0j9 : SpanFeatureComponent (atomOwner ⟨7377,by decide⟩) 131 (⟨58385863,88473600,by decide,by decide⟩ : ℚ) (⟨467094133,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7377_0_0v (by simp) n7377_0_0t9
private theorem n7377_0_0j4 : SpanFeatureComponent (atomOwner ⟨7377,by decide⟩) 131 (⟨58385863,88473600,by decide,by decide⟩ : ℚ) (⟨467094133,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7377_valid endpointValue7378_valid endpointPass7377_4
private theorem n7377_0_0j10 : SpanFeatureComponent (atomOwner ⟨7377,by decide⟩) 131 (⟨58385863,88473600,by decide,by decide⟩ : ℚ) (⟨467094133,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7377_valid endpointValue7378_valid endpointPass7377_10
theorem atomReplay7377 : Numerics.SpanFeatureBounds (atomOwner ⟨7377,by decide⟩) (atomSpan ⟨7377,by decide⟩) (atomLeft ⟨7377,by decide⟩) (atomRight ⟨7377,by decide⟩) := by
  have hs : atomSpan ⟨7377,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7377,by decide⟩ = (⟨58385863,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7377,by decide⟩ = (⟨467094133,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7377_0_0j0
  · exact n7377_0_0j1
  · exact n7377_0_0j2
  · exact n7377_0_0j3
  · exact n7377_0_0j4
  · exact n7377_0_0j5
  · exact n7377_0_0j6
  · exact n7377_0_0j7
  · exact n7377_0_0j8
  · exact n7377_0_0j9
  · exact n7377_0_0j10
private theorem n7378_0_0j0 : SpanFeatureComponent (atomOwner ⟨7378,by decide⟩) 131 (⟨467094133,707788800,by decide,by decide⟩ : ℚ) (⟨270313,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7378_0_0v (by simp) n7378_0_0t0
private theorem n7378_0_0j1 : SpanFeatureComponent (atomOwner ⟨7378,by decide⟩) 131 (⟨467094133,707788800,by decide,by decide⟩ : ℚ) (⟨270313,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7378_0_0v (by simp) n7378_0_0t1
private theorem n7378_0_0j2 : SpanFeatureComponent (atomOwner ⟨7378,by decide⟩) 131 (⟨467094133,707788800,by decide,by decide⟩ : ℚ) (⟨270313,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7378_0_0v (by simp) n7378_0_0t2
private theorem n7378_0_0j3 : SpanFeatureComponent (atomOwner ⟨7378,by decide⟩) 131 (⟨467094133,707788800,by decide,by decide⟩ : ℚ) (⟨270313,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7378_0_0v (by simp) n7378_0_0t3
private theorem n7378_0_0j5 : SpanFeatureComponent (atomOwner ⟨7378,by decide⟩) 131 (⟨467094133,707788800,by decide,by decide⟩ : ℚ) (⟨270313,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7378_0_0v (by simp) n7378_0_0t5
private theorem n7378_0_0j6 : SpanFeatureComponent (atomOwner ⟨7378,by decide⟩) 131 (⟨467094133,707788800,by decide,by decide⟩ : ℚ) (⟨270313,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7378_0_0v (fun _ => activeSpan131) n7378_0_0t6
private theorem n7378_0_0j7 : SpanFeatureComponent (atomOwner ⟨7378,by decide⟩) 131 (⟨467094133,707788800,by decide,by decide⟩ : ℚ) (⟨270313,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7378_0_0v (by simp) n7378_0_0t7
private theorem n7378_0_0j8 : SpanFeatureComponent (atomOwner ⟨7378,by decide⟩) 131 (⟨467094133,707788800,by decide,by decide⟩ : ℚ) (⟨270313,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7378_0_0v (by simp) n7378_0_0t8
private theorem n7378_0_0j9 : SpanFeatureComponent (atomOwner ⟨7378,by decide⟩) 131 (⟨467094133,707788800,by decide,by decide⟩ : ℚ) (⟨270313,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7378_0_0v (by simp) n7378_0_0t9
private theorem n7378_0_0j4 : SpanFeatureComponent (atomOwner ⟨7378,by decide⟩) 131 (⟨467094133,707788800,by decide,by decide⟩ : ℚ) (⟨270313,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7378_valid endpointValue7379_valid endpointPass7378_4
private theorem n7378_0_0j10 : SpanFeatureComponent (atomOwner ⟨7378,by decide⟩) 131 (⟨467094133,707788800,by decide,by decide⟩ : ℚ) (⟨270313,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7378_valid endpointValue7379_valid endpointPass7378_10
theorem atomReplay7378 : Numerics.SpanFeatureBounds (atomOwner ⟨7378,by decide⟩) (atomSpan ⟨7378,by decide⟩) (atomLeft ⟨7378,by decide⟩) (atomRight ⟨7378,by decide⟩) := by
  have hs : atomSpan ⟨7378,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7378,by decide⟩ = (⟨467094133,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7378,by decide⟩ = (⟨270313,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7378_0_0j0
  · exact n7378_0_0j1
  · exact n7378_0_0j2
  · exact n7378_0_0j3
  · exact n7378_0_0j4
  · exact n7378_0_0j5
  · exact n7378_0_0j6
  · exact n7378_0_0j7
  · exact n7378_0_0j8
  · exact n7378_0_0j9
  · exact n7378_0_0j10
private theorem n7379_0_0j0 : SpanFeatureComponent (atomOwner ⟨7379,by decide⟩) 131 (⟨270313,409600,by decide,by decide⟩ : ℚ) (⟨467107091,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7379_0_0v (by simp) n7379_0_0t0
private theorem n7379_0_0j1 : SpanFeatureComponent (atomOwner ⟨7379,by decide⟩) 131 (⟨270313,409600,by decide,by decide⟩ : ℚ) (⟨467107091,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7379_0_0v (by simp) n7379_0_0t1
private theorem n7379_0_0j2 : SpanFeatureComponent (atomOwner ⟨7379,by decide⟩) 131 (⟨270313,409600,by decide,by decide⟩ : ℚ) (⟨467107091,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7379_0_0v (by simp) n7379_0_0t2
private theorem n7379_0_0j3 : SpanFeatureComponent (atomOwner ⟨7379,by decide⟩) 131 (⟨270313,409600,by decide,by decide⟩ : ℚ) (⟨467107091,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7379_0_0v (by simp) n7379_0_0t3
private theorem n7379_0_0j5 : SpanFeatureComponent (atomOwner ⟨7379,by decide⟩) 131 (⟨270313,409600,by decide,by decide⟩ : ℚ) (⟨467107091,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7379_0_0v (by simp) n7379_0_0t5
private theorem n7379_0_0j6 : SpanFeatureComponent (atomOwner ⟨7379,by decide⟩) 131 (⟨270313,409600,by decide,by decide⟩ : ℚ) (⟨467107091,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7379_0_0v (fun _ => activeSpan131) n7379_0_0t6
private theorem n7379_0_0j7 : SpanFeatureComponent (atomOwner ⟨7379,by decide⟩) 131 (⟨270313,409600,by decide,by decide⟩ : ℚ) (⟨467107091,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7379_0_0v (by simp) n7379_0_0t7
private theorem n7379_0_0j8 : SpanFeatureComponent (atomOwner ⟨7379,by decide⟩) 131 (⟨270313,409600,by decide,by decide⟩ : ℚ) (⟨467107091,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7379_0_0v (by simp) n7379_0_0t8
private theorem n7379_0_0j9 : SpanFeatureComponent (atomOwner ⟨7379,by decide⟩) 131 (⟨270313,409600,by decide,by decide⟩ : ℚ) (⟨467107091,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7379_0_0v (by simp) n7379_0_0t9
private theorem n7379_0_0j4 : SpanFeatureComponent (atomOwner ⟨7379,by decide⟩) 131 (⟨270313,409600,by decide,by decide⟩ : ℚ) (⟨467107091,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7379_valid endpointValue7380_valid endpointPass7379_4
private theorem n7379_0_0j10 : SpanFeatureComponent (atomOwner ⟨7379,by decide⟩) 131 (⟨270313,409600,by decide,by decide⟩ : ℚ) (⟨467107091,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7379_valid endpointValue7380_valid endpointPass7379_10
theorem atomReplay7379 : Numerics.SpanFeatureBounds (atomOwner ⟨7379,by decide⟩) (atomSpan ⟨7379,by decide⟩) (atomLeft ⟨7379,by decide⟩) (atomRight ⟨7379,by decide⟩) := by
  have hs : atomSpan ⟨7379,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7379,by decide⟩ = (⟨270313,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7379,by decide⟩ = (⟨467107091,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7379_0_0j0
  · exact n7379_0_0j1
  · exact n7379_0_0j2
  · exact n7379_0_0j3
  · exact n7379_0_0j4
  · exact n7379_0_0j5
  · exact n7379_0_0j6
  · exact n7379_0_0j7
  · exact n7379_0_0j8
  · exact n7379_0_0j9
  · exact n7379_0_0j10
private theorem n7380_0_0j0 : SpanFeatureComponent (atomOwner ⟨7380,by decide⟩) 131 (⟨467107091,707788800,by decide,by decide⟩ : ℚ) (⟨58389101,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7380_0_0v (by simp) n7380_0_0t0
private theorem n7380_0_0j1 : SpanFeatureComponent (atomOwner ⟨7380,by decide⟩) 131 (⟨467107091,707788800,by decide,by decide⟩ : ℚ) (⟨58389101,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7380_0_0v (by simp) n7380_0_0t1
private theorem n7380_0_0j2 : SpanFeatureComponent (atomOwner ⟨7380,by decide⟩) 131 (⟨467107091,707788800,by decide,by decide⟩ : ℚ) (⟨58389101,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7380_0_0v (by simp) n7380_0_0t2
private theorem n7380_0_0j3 : SpanFeatureComponent (atomOwner ⟨7380,by decide⟩) 131 (⟨467107091,707788800,by decide,by decide⟩ : ℚ) (⟨58389101,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7380_0_0v (by simp) n7380_0_0t3
private theorem n7380_0_0j5 : SpanFeatureComponent (atomOwner ⟨7380,by decide⟩) 131 (⟨467107091,707788800,by decide,by decide⟩ : ℚ) (⟨58389101,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7380_0_0v (by simp) n7380_0_0t5
private theorem n7380_0_0j6 : SpanFeatureComponent (atomOwner ⟨7380,by decide⟩) 131 (⟨467107091,707788800,by decide,by decide⟩ : ℚ) (⟨58389101,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7380_0_0v (fun _ => activeSpan131) n7380_0_0t6
private theorem n7380_0_0j7 : SpanFeatureComponent (atomOwner ⟨7380,by decide⟩) 131 (⟨467107091,707788800,by decide,by decide⟩ : ℚ) (⟨58389101,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7380_0_0v (by simp) n7380_0_0t7
private theorem n7380_0_0j8 : SpanFeatureComponent (atomOwner ⟨7380,by decide⟩) 131 (⟨467107091,707788800,by decide,by decide⟩ : ℚ) (⟨58389101,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7380_0_0v (by simp) n7380_0_0t8
private theorem n7380_0_0j9 : SpanFeatureComponent (atomOwner ⟨7380,by decide⟩) 131 (⟨467107091,707788800,by decide,by decide⟩ : ℚ) (⟨58389101,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7380_0_0v (by simp) n7380_0_0t9
private theorem n7380_0_0j4 : SpanFeatureComponent (atomOwner ⟨7380,by decide⟩) 131 (⟨467107091,707788800,by decide,by decide⟩ : ℚ) (⟨58389101,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7380_valid endpointValue7381_valid endpointPass7380_4
private theorem n7380_0_0j10 : SpanFeatureComponent (atomOwner ⟨7380,by decide⟩) 131 (⟨467107091,707788800,by decide,by decide⟩ : ℚ) (⟨58389101,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7380_valid endpointValue7381_valid endpointPass7380_10
theorem atomReplay7380 : Numerics.SpanFeatureBounds (atomOwner ⟨7380,by decide⟩) (atomSpan ⟨7380,by decide⟩) (atomLeft ⟨7380,by decide⟩) (atomRight ⟨7380,by decide⟩) := by
  have hs : atomSpan ⟨7380,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7380,by decide⟩ = (⟨467107091,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7380,by decide⟩ = (⟨58389101,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7380_0_0j0
  · exact n7380_0_0j1
  · exact n7380_0_0j2
  · exact n7380_0_0j3
  · exact n7380_0_0j4
  · exact n7380_0_0j5
  · exact n7380_0_0j6
  · exact n7380_0_0j7
  · exact n7380_0_0j8
  · exact n7380_0_0j9
  · exact n7380_0_0j10
private theorem n7381_0_0j0 : SpanFeatureComponent (atomOwner ⟨7381,by decide⟩) 131 (⟨58389101,88473600,by decide,by decide⟩ : ℚ) (⟨17300667,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7381_0_0v (by simp) n7381_0_0t0
private theorem n7381_0_0j1 : SpanFeatureComponent (atomOwner ⟨7381,by decide⟩) 131 (⟨58389101,88473600,by decide,by decide⟩ : ℚ) (⟨17300667,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7381_0_0v (by simp) n7381_0_0t1
private theorem n7381_0_0j2 : SpanFeatureComponent (atomOwner ⟨7381,by decide⟩) 131 (⟨58389101,88473600,by decide,by decide⟩ : ℚ) (⟨17300667,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7381_0_0v (by simp) n7381_0_0t2
private theorem n7381_0_0j3 : SpanFeatureComponent (atomOwner ⟨7381,by decide⟩) 131 (⟨58389101,88473600,by decide,by decide⟩ : ℚ) (⟨17300667,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7381_0_0v (by simp) n7381_0_0t3
private theorem n7381_0_0j5 : SpanFeatureComponent (atomOwner ⟨7381,by decide⟩) 131 (⟨58389101,88473600,by decide,by decide⟩ : ℚ) (⟨17300667,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7381_0_0v (by simp) n7381_0_0t5
private theorem n7381_0_0j6 : SpanFeatureComponent (atomOwner ⟨7381,by decide⟩) 131 (⟨58389101,88473600,by decide,by decide⟩ : ℚ) (⟨17300667,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7381_0_0v (fun _ => activeSpan131) n7381_0_0t6
private theorem n7381_0_0j7 : SpanFeatureComponent (atomOwner ⟨7381,by decide⟩) 131 (⟨58389101,88473600,by decide,by decide⟩ : ℚ) (⟨17300667,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7381_0_0v (by simp) n7381_0_0t7
private theorem n7381_0_0j8 : SpanFeatureComponent (atomOwner ⟨7381,by decide⟩) 131 (⟨58389101,88473600,by decide,by decide⟩ : ℚ) (⟨17300667,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7381_0_0v (by simp) n7381_0_0t8
private theorem n7381_0_0j9 : SpanFeatureComponent (atomOwner ⟨7381,by decide⟩) 131 (⟨58389101,88473600,by decide,by decide⟩ : ℚ) (⟨17300667,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7381_0_0v (by simp) n7381_0_0t9
private theorem n7381_0_0j4 : SpanFeatureComponent (atomOwner ⟨7381,by decide⟩) 131 (⟨58389101,88473600,by decide,by decide⟩ : ℚ) (⟨17300667,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7381_valid endpointValue7382_valid endpointPass7381_4
private theorem n7381_0_0j10 : SpanFeatureComponent (atomOwner ⟨7381,by decide⟩) 131 (⟨58389101,88473600,by decide,by decide⟩ : ℚ) (⟨17300667,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7381_valid endpointValue7382_valid endpointPass7381_10
theorem atomReplay7381 : Numerics.SpanFeatureBounds (atomOwner ⟨7381,by decide⟩) (atomSpan ⟨7381,by decide⟩) (atomLeft ⟨7381,by decide⟩) (atomRight ⟨7381,by decide⟩) := by
  have hs : atomSpan ⟨7381,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7381,by decide⟩ = (⟨58389101,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7381,by decide⟩ = (⟨17300667,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7381_0_0j0
  · exact n7381_0_0j1
  · exact n7381_0_0j2
  · exact n7381_0_0j3
  · exact n7381_0_0j4
  · exact n7381_0_0j5
  · exact n7381_0_0j6
  · exact n7381_0_0j7
  · exact n7381_0_0j8
  · exact n7381_0_0j9
  · exact n7381_0_0j10
private theorem n7382_0_0j0 : SpanFeatureComponent (atomOwner ⟨7382,by decide⟩) 131 (⟨17300667,26214400,by decide,by decide⟩ : ℚ) (⟨912349,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7382_0_0v (by simp) n7382_0_0t0
private theorem n7382_0_0j1 : SpanFeatureComponent (atomOwner ⟨7382,by decide⟩) 131 (⟨17300667,26214400,by decide,by decide⟩ : ℚ) (⟨912349,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7382_0_0v (by simp) n7382_0_0t1
private theorem n7382_0_0j2 : SpanFeatureComponent (atomOwner ⟨7382,by decide⟩) 131 (⟨17300667,26214400,by decide,by decide⟩ : ℚ) (⟨912349,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7382_0_0v (by simp) n7382_0_0t2
private theorem n7382_0_0j3 : SpanFeatureComponent (atomOwner ⟨7382,by decide⟩) 131 (⟨17300667,26214400,by decide,by decide⟩ : ℚ) (⟨912349,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7382_0_0v (by simp) n7382_0_0t3
private theorem n7382_0_0j5 : SpanFeatureComponent (atomOwner ⟨7382,by decide⟩) 131 (⟨17300667,26214400,by decide,by decide⟩ : ℚ) (⟨912349,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7382_0_0v (by simp) n7382_0_0t5
private theorem n7382_0_0j6 : SpanFeatureComponent (atomOwner ⟨7382,by decide⟩) 131 (⟨17300667,26214400,by decide,by decide⟩ : ℚ) (⟨912349,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7382_0_0v (fun _ => activeSpan131) n7382_0_0t6
private theorem n7382_0_0j7 : SpanFeatureComponent (atomOwner ⟨7382,by decide⟩) 131 (⟨17300667,26214400,by decide,by decide⟩ : ℚ) (⟨912349,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7382_0_0v (by simp) n7382_0_0t7
private theorem n7382_0_0j8 : SpanFeatureComponent (atomOwner ⟨7382,by decide⟩) 131 (⟨17300667,26214400,by decide,by decide⟩ : ℚ) (⟨912349,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7382_0_0v (by simp) n7382_0_0t8
private theorem n7382_0_0j9 : SpanFeatureComponent (atomOwner ⟨7382,by decide⟩) 131 (⟨17300667,26214400,by decide,by decide⟩ : ℚ) (⟨912349,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7382_0_0v (by simp) n7382_0_0t9
private theorem n7382_0_0j4 : SpanFeatureComponent (atomOwner ⟨7382,by decide⟩) 131 (⟨17300667,26214400,by decide,by decide⟩ : ℚ) (⟨912349,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7382_valid endpointValue7383_valid endpointPass7382_4
private theorem n7382_0_0j10 : SpanFeatureComponent (atomOwner ⟨7382,by decide⟩) 131 (⟨17300667,26214400,by decide,by decide⟩ : ℚ) (⟨912349,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7382_valid endpointValue7383_valid endpointPass7382_10
theorem atomReplay7382 : Numerics.SpanFeatureBounds (atomOwner ⟨7382,by decide⟩) (atomSpan ⟨7382,by decide⟩) (atomLeft ⟨7382,by decide⟩) (atomRight ⟨7382,by decide⟩) := by
  have hs : atomSpan ⟨7382,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7382,by decide⟩ = (⟨17300667,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7382,by decide⟩ = (⟨912349,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7382_0_0j0
  · exact n7382_0_0j1
  · exact n7382_0_0j2
  · exact n7382_0_0j3
  · exact n7382_0_0j4
  · exact n7382_0_0j5
  · exact n7382_0_0j6
  · exact n7382_0_0j7
  · exact n7382_0_0j8
  · exact n7382_0_0j9
  · exact n7382_0_0j10
private theorem n7383_0_0j0 : SpanFeatureComponent (atomOwner ⟨7383,by decide⟩) 131 (⟨912349,1382400,by decide,by decide⟩ : ℚ) (⟨467126839,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7383_0_0v (by simp) n7383_0_0t0
private theorem n7383_0_0j1 : SpanFeatureComponent (atomOwner ⟨7383,by decide⟩) 131 (⟨912349,1382400,by decide,by decide⟩ : ℚ) (⟨467126839,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7383_0_0v (by simp) n7383_0_0t1
private theorem n7383_0_0j2 : SpanFeatureComponent (atomOwner ⟨7383,by decide⟩) 131 (⟨912349,1382400,by decide,by decide⟩ : ℚ) (⟨467126839,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7383_0_0v (by simp) n7383_0_0t2
private theorem n7383_0_0j3 : SpanFeatureComponent (atomOwner ⟨7383,by decide⟩) 131 (⟨912349,1382400,by decide,by decide⟩ : ℚ) (⟨467126839,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7383_0_0v (by simp) n7383_0_0t3
private theorem n7383_0_0j5 : SpanFeatureComponent (atomOwner ⟨7383,by decide⟩) 131 (⟨912349,1382400,by decide,by decide⟩ : ℚ) (⟨467126839,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7383_0_0v (by simp) n7383_0_0t5
private theorem n7383_0_0j6 : SpanFeatureComponent (atomOwner ⟨7383,by decide⟩) 131 (⟨912349,1382400,by decide,by decide⟩ : ℚ) (⟨467126839,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7383_0_0v (fun _ => activeSpan131) n7383_0_0t6
private theorem n7383_0_0j7 : SpanFeatureComponent (atomOwner ⟨7383,by decide⟩) 131 (⟨912349,1382400,by decide,by decide⟩ : ℚ) (⟨467126839,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7383_0_0v (by simp) n7383_0_0t7
private theorem n7383_0_0j8 : SpanFeatureComponent (atomOwner ⟨7383,by decide⟩) 131 (⟨912349,1382400,by decide,by decide⟩ : ℚ) (⟨467126839,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7383_0_0v (by simp) n7383_0_0t8
private theorem n7383_0_0j9 : SpanFeatureComponent (atomOwner ⟨7383,by decide⟩) 131 (⟨912349,1382400,by decide,by decide⟩ : ℚ) (⟨467126839,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7383_0_0v (by simp) n7383_0_0t9
private theorem n7383_0_0j4 : SpanFeatureComponent (atomOwner ⟨7383,by decide⟩) 131 (⟨912349,1382400,by decide,by decide⟩ : ℚ) (⟨467126839,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7383_valid endpointValue7384_valid endpointPass7383_4
private theorem n7383_0_0j10 : SpanFeatureComponent (atomOwner ⟨7383,by decide⟩) 131 (⟨912349,1382400,by decide,by decide⟩ : ℚ) (⟨467126839,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7383_valid endpointValue7384_valid endpointPass7383_10
theorem atomReplay7383 : Numerics.SpanFeatureBounds (atomOwner ⟨7383,by decide⟩) (atomSpan ⟨7383,by decide⟩) (atomLeft ⟨7383,by decide⟩) (atomRight ⟨7383,by decide⟩) := by
  have hs : atomSpan ⟨7383,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7383,by decide⟩ = (⟨912349,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7383,by decide⟩ = (⟨467126839,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7383_0_0j0
  · exact n7383_0_0j1
  · exact n7383_0_0j2
  · exact n7383_0_0j3
  · exact n7383_0_0j4
  · exact n7383_0_0j5
  · exact n7383_0_0j6
  · exact n7383_0_0j7
  · exact n7383_0_0j8
  · exact n7383_0_0j9
  · exact n7383_0_0j10
private theorem n7384_0_0j0 : SpanFeatureComponent (atomOwner ⟨7384,by decide⟩) 131 (⟨467126839,707788800,by decide,by decide⟩ : ℚ) (⟨2162641,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7384_0_0v (by simp) n7384_0_0t0
private theorem n7384_0_0j1 : SpanFeatureComponent (atomOwner ⟨7384,by decide⟩) 131 (⟨467126839,707788800,by decide,by decide⟩ : ℚ) (⟨2162641,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7384_0_0v (by simp) n7384_0_0t1
private theorem n7384_0_0j2 : SpanFeatureComponent (atomOwner ⟨7384,by decide⟩) 131 (⟨467126839,707788800,by decide,by decide⟩ : ℚ) (⟨2162641,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7384_0_0v (by simp) n7384_0_0t2
private theorem n7384_0_0j3 : SpanFeatureComponent (atomOwner ⟨7384,by decide⟩) 131 (⟨467126839,707788800,by decide,by decide⟩ : ℚ) (⟨2162641,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7384_0_0v (by simp) n7384_0_0t3
private theorem n7384_0_0j5 : SpanFeatureComponent (atomOwner ⟨7384,by decide⟩) 131 (⟨467126839,707788800,by decide,by decide⟩ : ℚ) (⟨2162641,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7384_0_0v (by simp) n7384_0_0t5
private theorem n7384_0_0j6 : SpanFeatureComponent (atomOwner ⟨7384,by decide⟩) 131 (⟨467126839,707788800,by decide,by decide⟩ : ℚ) (⟨2162641,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7384_0_0v (fun _ => activeSpan131) n7384_0_0t6
private theorem n7384_0_0j7 : SpanFeatureComponent (atomOwner ⟨7384,by decide⟩) 131 (⟨467126839,707788800,by decide,by decide⟩ : ℚ) (⟨2162641,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7384_0_0v (by simp) n7384_0_0t7
private theorem n7384_0_0j8 : SpanFeatureComponent (atomOwner ⟨7384,by decide⟩) 131 (⟨467126839,707788800,by decide,by decide⟩ : ℚ) (⟨2162641,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7384_0_0v (by simp) n7384_0_0t8
private theorem n7384_0_0j9 : SpanFeatureComponent (atomOwner ⟨7384,by decide⟩) 131 (⟨467126839,707788800,by decide,by decide⟩ : ℚ) (⟨2162641,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7384_0_0v (by simp) n7384_0_0t9
private theorem n7384_0_0j4 : SpanFeatureComponent (atomOwner ⟨7384,by decide⟩) 131 (⟨467126839,707788800,by decide,by decide⟩ : ℚ) (⟨2162641,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7384_valid endpointValue7385_valid endpointPass7384_4
private theorem n7384_0_0j10 : SpanFeatureComponent (atomOwner ⟨7384,by decide⟩) 131 (⟨467126839,707788800,by decide,by decide⟩ : ℚ) (⟨2162641,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7384_valid endpointValue7385_valid endpointPass7384_10
theorem atomReplay7384 : Numerics.SpanFeatureBounds (atomOwner ⟨7384,by decide⟩) (atomSpan ⟨7384,by decide⟩) (atomLeft ⟨7384,by decide⟩) (atomRight ⟨7384,by decide⟩) := by
  have hs : atomSpan ⟨7384,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7384,by decide⟩ = (⟨467126839,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7384,by decide⟩ = (⟨2162641,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7384_0_0j0
  · exact n7384_0_0j1
  · exact n7384_0_0j2
  · exact n7384_0_0j3
  · exact n7384_0_0j4
  · exact n7384_0_0j5
  · exact n7384_0_0j6
  · exact n7384_0_0j7
  · exact n7384_0_0j8
  · exact n7384_0_0j9
  · exact n7384_0_0j10
private theorem n7385_0_0j0 : SpanFeatureComponent (atomOwner ⟨7385,by decide⟩) 131 (⟨2162641,3276800,by decide,by decide⟩ : ℚ) (⟨7299001,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7385_0_0v (by simp) n7385_0_0t0
private theorem n7385_0_0j1 : SpanFeatureComponent (atomOwner ⟨7385,by decide⟩) 131 (⟨2162641,3276800,by decide,by decide⟩ : ℚ) (⟨7299001,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7385_0_0v (by simp) n7385_0_0t1
private theorem n7385_0_0j2 : SpanFeatureComponent (atomOwner ⟨7385,by decide⟩) 131 (⟨2162641,3276800,by decide,by decide⟩ : ℚ) (⟨7299001,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7385_0_0v (by simp) n7385_0_0t2
private theorem n7385_0_0j3 : SpanFeatureComponent (atomOwner ⟨7385,by decide⟩) 131 (⟨2162641,3276800,by decide,by decide⟩ : ℚ) (⟨7299001,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7385_0_0v (by simp) n7385_0_0t3
private theorem n7385_0_0j5 : SpanFeatureComponent (atomOwner ⟨7385,by decide⟩) 131 (⟨2162641,3276800,by decide,by decide⟩ : ℚ) (⟨7299001,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7385_0_0v (by simp) n7385_0_0t5
private theorem n7385_0_0j6 : SpanFeatureComponent (atomOwner ⟨7385,by decide⟩) 131 (⟨2162641,3276800,by decide,by decide⟩ : ℚ) (⟨7299001,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7385_0_0v (fun _ => activeSpan131) n7385_0_0t6
private theorem n7385_0_0j7 : SpanFeatureComponent (atomOwner ⟨7385,by decide⟩) 131 (⟨2162641,3276800,by decide,by decide⟩ : ℚ) (⟨7299001,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7385_0_0v (by simp) n7385_0_0t7
private theorem n7385_0_0j8 : SpanFeatureComponent (atomOwner ⟨7385,by decide⟩) 131 (⟨2162641,3276800,by decide,by decide⟩ : ℚ) (⟨7299001,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7385_0_0v (by simp) n7385_0_0t8
private theorem n7385_0_0j9 : SpanFeatureComponent (atomOwner ⟨7385,by decide⟩) 131 (⟨2162641,3276800,by decide,by decide⟩ : ℚ) (⟨7299001,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7385_0_0v (by simp) n7385_0_0t9
private theorem n7385_0_0j4 : SpanFeatureComponent (atomOwner ⟨7385,by decide⟩) 131 (⟨2162641,3276800,by decide,by decide⟩ : ℚ) (⟨7299001,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7385_valid endpointValue7386_valid endpointPass7385_4
private theorem n7385_0_0j10 : SpanFeatureComponent (atomOwner ⟨7385,by decide⟩) 131 (⟨2162641,3276800,by decide,by decide⟩ : ℚ) (⟨7299001,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7385_valid endpointValue7386_valid endpointPass7385_10
theorem atomReplay7385 : Numerics.SpanFeatureBounds (atomOwner ⟨7385,by decide⟩) (atomSpan ⟨7385,by decide⟩) (atomLeft ⟨7385,by decide⟩) (atomRight ⟨7385,by decide⟩) := by
  have hs : atomSpan ⟨7385,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7385,by decide⟩ = (⟨2162641,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7385,by decide⟩ = (⟨7299001,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7385_0_0j0
  · exact n7385_0_0j1
  · exact n7385_0_0j2
  · exact n7385_0_0j3
  · exact n7385_0_0j4
  · exact n7385_0_0j5
  · exact n7385_0_0j6
  · exact n7385_0_0j7
  · exact n7385_0_0j8
  · exact n7385_0_0j9
  · exact n7385_0_0j10
private theorem n7386_0_0j0 : SpanFeatureComponent (atomOwner ⟨7386,by decide⟩) 131 (⟨7299001,11059200,by decide,by decide⟩ : ℚ) (⟨33,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7386_0_0v (by simp) n7386_0_0t0
private theorem n7386_0_0j1 : SpanFeatureComponent (atomOwner ⟨7386,by decide⟩) 131 (⟨7299001,11059200,by decide,by decide⟩ : ℚ) (⟨33,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7386_0_0v (by simp) n7386_0_0t1
private theorem n7386_0_0j2 : SpanFeatureComponent (atomOwner ⟨7386,by decide⟩) 131 (⟨7299001,11059200,by decide,by decide⟩ : ℚ) (⟨33,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7386_0_0v (by simp) n7386_0_0t2
private theorem n7386_0_0j3 : SpanFeatureComponent (atomOwner ⟨7386,by decide⟩) 131 (⟨7299001,11059200,by decide,by decide⟩ : ℚ) (⟨33,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7386_0_0v (by simp) n7386_0_0t3
private theorem n7386_0_0j5 : SpanFeatureComponent (atomOwner ⟨7386,by decide⟩) 131 (⟨7299001,11059200,by decide,by decide⟩ : ℚ) (⟨33,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7386_0_0v (by simp) n7386_0_0t5
private theorem n7386_0_0j6 : SpanFeatureComponent (atomOwner ⟨7386,by decide⟩) 131 (⟨7299001,11059200,by decide,by decide⟩ : ℚ) (⟨33,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7386_0_0v (fun _ => activeSpan131) n7386_0_0t6
private theorem n7386_0_0j7 : SpanFeatureComponent (atomOwner ⟨7386,by decide⟩) 131 (⟨7299001,11059200,by decide,by decide⟩ : ℚ) (⟨33,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7386_0_0v (by simp) n7386_0_0t7
private theorem n7386_0_0j8 : SpanFeatureComponent (atomOwner ⟨7386,by decide⟩) 131 (⟨7299001,11059200,by decide,by decide⟩ : ℚ) (⟨33,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7386_0_0v (by simp) n7386_0_0t8
private theorem n7386_0_0j9 : SpanFeatureComponent (atomOwner ⟨7386,by decide⟩) 131 (⟨7299001,11059200,by decide,by decide⟩ : ℚ) (⟨33,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7386_0_0v (by simp) n7386_0_0t9
private theorem n7386_0_0j4 : SpanFeatureComponent (atomOwner ⟨7386,by decide⟩) 131 (⟨7299001,11059200,by decide,by decide⟩ : ℚ) (⟨33,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7386_valid endpointValue7387_valid endpointPass7386_4
private theorem n7386_0_0j10 : SpanFeatureComponent (atomOwner ⟨7386,by decide⟩) 131 (⟨7299001,11059200,by decide,by decide⟩ : ℚ) (⟨33,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7386_valid endpointValue7387_valid endpointPass7386_10
theorem atomReplay7386 : Numerics.SpanFeatureBounds (atomOwner ⟨7386,by decide⟩) (atomSpan ⟨7386,by decide⟩) (atomLeft ⟨7386,by decide⟩) (atomRight ⟨7386,by decide⟩) := by
  have hs : atomSpan ⟨7386,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7386,by decide⟩ = (⟨7299001,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7386,by decide⟩ = (⟨33,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7386_0_0j0
  · exact n7386_0_0j1
  · exact n7386_0_0j2
  · exact n7386_0_0j3
  · exact n7386_0_0j4
  · exact n7386_0_0j5
  · exact n7386_0_0j6
  · exact n7386_0_0j7
  · exact n7386_0_0j8
  · exact n7386_0_0j9
  · exact n7386_0_0j10
private theorem n7387_0_0j0 : SpanFeatureComponent (atomOwner ⟨7387,by decide⟩) 132 (⟨33,50,by decide,by decide⟩ : ℚ) (⟨7299143,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7387_0_0v (by simp) n7387_0_0t0
private theorem n7387_0_0j1 : SpanFeatureComponent (atomOwner ⟨7387,by decide⟩) 132 (⟨33,50,by decide,by decide⟩ : ℚ) (⟨7299143,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7387_0_0v (by simp) n7387_0_0t1
private theorem n7387_0_0j2 : SpanFeatureComponent (atomOwner ⟨7387,by decide⟩) 132 (⟨33,50,by decide,by decide⟩ : ℚ) (⟨7299143,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7387_0_0v (by simp) n7387_0_0t2
private theorem n7387_0_0j3 : SpanFeatureComponent (atomOwner ⟨7387,by decide⟩) 132 (⟨33,50,by decide,by decide⟩ : ℚ) (⟨7299143,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7387_0_0v (by simp) n7387_0_0t3
private theorem n7387_0_0j5 : SpanFeatureComponent (atomOwner ⟨7387,by decide⟩) 132 (⟨33,50,by decide,by decide⟩ : ℚ) (⟨7299143,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7387_0_0v (by simp) n7387_0_0t5
private theorem n7387_0_0j6 : SpanFeatureComponent (atomOwner ⟨7387,by decide⟩) 132 (⟨33,50,by decide,by decide⟩ : ℚ) (⟨7299143,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7387_0_0v (fun _ => activeSpan132) n7387_0_0t6
private theorem n7387_0_0j7 : SpanFeatureComponent (atomOwner ⟨7387,by decide⟩) 132 (⟨33,50,by decide,by decide⟩ : ℚ) (⟨7299143,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7387_0_0v (by simp) n7387_0_0t7
private theorem n7387_0_0j8 : SpanFeatureComponent (atomOwner ⟨7387,by decide⟩) 132 (⟨33,50,by decide,by decide⟩ : ℚ) (⟨7299143,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7387_0_0v (by simp) n7387_0_0t8
private theorem n7387_0_0j9 : SpanFeatureComponent (atomOwner ⟨7387,by decide⟩) 132 (⟨33,50,by decide,by decide⟩ : ℚ) (⟨7299143,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7387_0_0v (by simp) n7387_0_0t9
private theorem n7387_0_0j4 : SpanFeatureComponent (atomOwner ⟨7387,by decide⟩) 132 (⟨33,50,by decide,by decide⟩ : ℚ) (⟨7299143,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7387_valid endpointValue7388_valid endpointPass7387_4
private theorem n7387_0_0j10 : SpanFeatureComponent (atomOwner ⟨7387,by decide⟩) 132 (⟨33,50,by decide,by decide⟩ : ℚ) (⟨7299143,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7387_valid endpointValue7388_valid endpointPass7387_10
theorem atomReplay7387 : Numerics.SpanFeatureBounds (atomOwner ⟨7387,by decide⟩) (atomSpan ⟨7387,by decide⟩) (atomLeft ⟨7387,by decide⟩) (atomRight ⟨7387,by decide⟩) := by
  have hs : atomSpan ⟨7387,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7387,by decide⟩ = (⟨33,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7387,by decide⟩ = (⟨7299143,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7387_0_0j0
  · exact n7387_0_0j1
  · exact n7387_0_0j2
  · exact n7387_0_0j3
  · exact n7387_0_0j4
  · exact n7387_0_0j5
  · exact n7387_0_0j6
  · exact n7387_0_0j7
  · exact n7387_0_0j8
  · exact n7387_0_0j9
  · exact n7387_0_0j10
private theorem n7388_0_0j0 : SpanFeatureComponent (atomOwner ⟨7388,by decide⟩) 132 (⟨7299143,11059200,by decide,by decide⟩ : ℚ) (⟨432547,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7388_0_0v (by simp) n7388_0_0t0
private theorem n7388_0_0j1 : SpanFeatureComponent (atomOwner ⟨7388,by decide⟩) 132 (⟨7299143,11059200,by decide,by decide⟩ : ℚ) (⟨432547,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7388_0_0v (by simp) n7388_0_0t1
private theorem n7388_0_0j2 : SpanFeatureComponent (atomOwner ⟨7388,by decide⟩) 132 (⟨7299143,11059200,by decide,by decide⟩ : ℚ) (⟨432547,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7388_0_0v (by simp) n7388_0_0t2
private theorem n7388_0_0j3 : SpanFeatureComponent (atomOwner ⟨7388,by decide⟩) 132 (⟨7299143,11059200,by decide,by decide⟩ : ℚ) (⟨432547,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7388_0_0v (by simp) n7388_0_0t3
private theorem n7388_0_0j5 : SpanFeatureComponent (atomOwner ⟨7388,by decide⟩) 132 (⟨7299143,11059200,by decide,by decide⟩ : ℚ) (⟨432547,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7388_0_0v (by simp) n7388_0_0t5
private theorem n7388_0_0j6 : SpanFeatureComponent (atomOwner ⟨7388,by decide⟩) 132 (⟨7299143,11059200,by decide,by decide⟩ : ℚ) (⟨432547,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7388_0_0v (fun _ => activeSpan132) n7388_0_0t6
private theorem n7388_0_0j7 : SpanFeatureComponent (atomOwner ⟨7388,by decide⟩) 132 (⟨7299143,11059200,by decide,by decide⟩ : ℚ) (⟨432547,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7388_0_0v (by simp) n7388_0_0t7
private theorem n7388_0_0j8 : SpanFeatureComponent (atomOwner ⟨7388,by decide⟩) 132 (⟨7299143,11059200,by decide,by decide⟩ : ℚ) (⟨432547,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7388_0_0v (by simp) n7388_0_0t8
private theorem n7388_0_0j9 : SpanFeatureComponent (atomOwner ⟨7388,by decide⟩) 132 (⟨7299143,11059200,by decide,by decide⟩ : ℚ) (⟨432547,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7388_0_0v (by simp) n7388_0_0t9
private theorem n7388_0_0j4 : SpanFeatureComponent (atomOwner ⟨7388,by decide⟩) 132 (⟨7299143,11059200,by decide,by decide⟩ : ℚ) (⟨432547,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7388_valid endpointValue7389_valid endpointPass7388_4
private theorem n7388_0_0j10 : SpanFeatureComponent (atomOwner ⟨7388,by decide⟩) 132 (⟨7299143,11059200,by decide,by decide⟩ : ℚ) (⟨432547,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7388_valid endpointValue7389_valid endpointPass7388_10
theorem atomReplay7388 : Numerics.SpanFeatureBounds (atomOwner ⟨7388,by decide⟩) (atomSpan ⟨7388,by decide⟩) (atomLeft ⟨7388,by decide⟩) (atomRight ⟨7388,by decide⟩) := by
  have hs : atomSpan ⟨7388,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7388,by decide⟩ = (⟨7299143,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7388,by decide⟩ = (⟨432547,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7388_0_0j0
  · exact n7388_0_0j1
  · exact n7388_0_0j2
  · exact n7388_0_0j3
  · exact n7388_0_0j4
  · exact n7388_0_0j5
  · exact n7388_0_0j6
  · exact n7388_0_0j7
  · exact n7388_0_0j8
  · exact n7388_0_0j9
  · exact n7388_0_0j10
private theorem n7389_0_0j0 : SpanFeatureComponent (atomOwner ⟨7389,by decide⟩) 132 (⟨432547,655360,by decide,by decide⟩ : ℚ) (⟨467154377,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7389_0_0v (by simp) n7389_0_0t0
private theorem n7389_0_0j1 : SpanFeatureComponent (atomOwner ⟨7389,by decide⟩) 132 (⟨432547,655360,by decide,by decide⟩ : ℚ) (⟨467154377,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7389_0_0v (by simp) n7389_0_0t1
private theorem n7389_0_0j2 : SpanFeatureComponent (atomOwner ⟨7389,by decide⟩) 132 (⟨432547,655360,by decide,by decide⟩ : ℚ) (⟨467154377,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7389_0_0v (by simp) n7389_0_0t2
private theorem n7389_0_0j3 : SpanFeatureComponent (atomOwner ⟨7389,by decide⟩) 132 (⟨432547,655360,by decide,by decide⟩ : ℚ) (⟨467154377,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7389_0_0v (by simp) n7389_0_0t3
private theorem n7389_0_0j5 : SpanFeatureComponent (atomOwner ⟨7389,by decide⟩) 132 (⟨432547,655360,by decide,by decide⟩ : ℚ) (⟨467154377,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7389_0_0v (by simp) n7389_0_0t5
private theorem n7389_0_0j6 : SpanFeatureComponent (atomOwner ⟨7389,by decide⟩) 132 (⟨432547,655360,by decide,by decide⟩ : ℚ) (⟨467154377,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7389_0_0v (fun _ => activeSpan132) n7389_0_0t6
private theorem n7389_0_0j7 : SpanFeatureComponent (atomOwner ⟨7389,by decide⟩) 132 (⟨432547,655360,by decide,by decide⟩ : ℚ) (⟨467154377,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7389_0_0v (by simp) n7389_0_0t7
private theorem n7389_0_0j8 : SpanFeatureComponent (atomOwner ⟨7389,by decide⟩) 132 (⟨432547,655360,by decide,by decide⟩ : ℚ) (⟨467154377,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7389_0_0v (by simp) n7389_0_0t8
private theorem n7389_0_0j9 : SpanFeatureComponent (atomOwner ⟨7389,by decide⟩) 132 (⟨432547,655360,by decide,by decide⟩ : ℚ) (⟨467154377,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7389_0_0v (by simp) n7389_0_0t9
private theorem n7389_0_0j4 : SpanFeatureComponent (atomOwner ⟨7389,by decide⟩) 132 (⟨432547,655360,by decide,by decide⟩ : ℚ) (⟨467154377,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7389_valid endpointValue7390_valid endpointPass7389_4
private theorem n7389_0_0j10 : SpanFeatureComponent (atomOwner ⟨7389,by decide⟩) 132 (⟨432547,655360,by decide,by decide⟩ : ℚ) (⟨467154377,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7389_valid endpointValue7390_valid endpointPass7389_10
theorem atomReplay7389 : Numerics.SpanFeatureBounds (atomOwner ⟨7389,by decide⟩) (atomSpan ⟨7389,by decide⟩) (atomLeft ⟨7389,by decide⟩) (atomRight ⟨7389,by decide⟩) := by
  have hs : atomSpan ⟨7389,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7389,by decide⟩ = (⟨432547,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7389,by decide⟩ = (⟨467154377,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7389_0_0j0
  · exact n7389_0_0j1
  · exact n7389_0_0j2
  · exact n7389_0_0j3
  · exact n7389_0_0j4
  · exact n7389_0_0j5
  · exact n7389_0_0j6
  · exact n7389_0_0j7
  · exact n7389_0_0j8
  · exact n7389_0_0j9
  · exact n7389_0_0j10
private theorem n7390_0_0j0 : SpanFeatureComponent (atomOwner ⟨7390,by decide⟩) 132 (⟨467154377,707788800,by decide,by decide⟩ : ℚ) (⟨912419,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7390_0_0v (by simp) n7390_0_0t0
private theorem n7390_0_0j1 : SpanFeatureComponent (atomOwner ⟨7390,by decide⟩) 132 (⟨467154377,707788800,by decide,by decide⟩ : ℚ) (⟨912419,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7390_0_0v (by simp) n7390_0_0t1
private theorem n7390_0_0j2 : SpanFeatureComponent (atomOwner ⟨7390,by decide⟩) 132 (⟨467154377,707788800,by decide,by decide⟩ : ℚ) (⟨912419,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7390_0_0v (by simp) n7390_0_0t2
private theorem n7390_0_0j3 : SpanFeatureComponent (atomOwner ⟨7390,by decide⟩) 132 (⟨467154377,707788800,by decide,by decide⟩ : ℚ) (⟨912419,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7390_0_0v (by simp) n7390_0_0t3
private theorem n7390_0_0j5 : SpanFeatureComponent (atomOwner ⟨7390,by decide⟩) 132 (⟨467154377,707788800,by decide,by decide⟩ : ℚ) (⟨912419,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7390_0_0v (by simp) n7390_0_0t5
private theorem n7390_0_0j6 : SpanFeatureComponent (atomOwner ⟨7390,by decide⟩) 132 (⟨467154377,707788800,by decide,by decide⟩ : ℚ) (⟨912419,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7390_0_0v (fun _ => activeSpan132) n7390_0_0t6
private theorem n7390_0_0j7 : SpanFeatureComponent (atomOwner ⟨7390,by decide⟩) 132 (⟨467154377,707788800,by decide,by decide⟩ : ℚ) (⟨912419,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7390_0_0v (by simp) n7390_0_0t7
private theorem n7390_0_0j8 : SpanFeatureComponent (atomOwner ⟨7390,by decide⟩) 132 (⟨467154377,707788800,by decide,by decide⟩ : ℚ) (⟨912419,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7390_0_0v (by simp) n7390_0_0t8
private theorem n7390_0_0j9 : SpanFeatureComponent (atomOwner ⟨7390,by decide⟩) 132 (⟨467154377,707788800,by decide,by decide⟩ : ℚ) (⟨912419,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7390_0_0v (by simp) n7390_0_0t9
private theorem n7390_0_0j4 : SpanFeatureComponent (atomOwner ⟨7390,by decide⟩) 132 (⟨467154377,707788800,by decide,by decide⟩ : ℚ) (⟨912419,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7390_valid endpointValue7391_valid endpointPass7390_4
private theorem n7390_0_0j10 : SpanFeatureComponent (atomOwner ⟨7390,by decide⟩) 132 (⟨467154377,707788800,by decide,by decide⟩ : ℚ) (⟨912419,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7390_valid endpointValue7391_valid endpointPass7390_10
theorem atomReplay7390 : Numerics.SpanFeatureBounds (atomOwner ⟨7390,by decide⟩) (atomSpan ⟨7390,by decide⟩) (atomLeft ⟨7390,by decide⟩) (atomRight ⟨7390,by decide⟩) := by
  have hs : atomSpan ⟨7390,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7390,by decide⟩ = (⟨467154377,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7390,by decide⟩ = (⟨912419,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7390_0_0j0
  · exact n7390_0_0j1
  · exact n7390_0_0j2
  · exact n7390_0_0j3
  · exact n7390_0_0j4
  · exact n7390_0_0j5
  · exact n7390_0_0j6
  · exact n7390_0_0j7
  · exact n7390_0_0j8
  · exact n7390_0_0j9
  · exact n7390_0_0j10
private theorem n7391_0_0j0 : SpanFeatureComponent (atomOwner ⟨7391,by decide⟩) 132 (⟨912419,1382400,by decide,by decide⟩ : ℚ) (⟨17302341,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7391_0_0v (by simp) n7391_0_0t0
private theorem n7391_0_0j1 : SpanFeatureComponent (atomOwner ⟨7391,by decide⟩) 132 (⟨912419,1382400,by decide,by decide⟩ : ℚ) (⟨17302341,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7391_0_0v (by simp) n7391_0_0t1
private theorem n7391_0_0j2 : SpanFeatureComponent (atomOwner ⟨7391,by decide⟩) 132 (⟨912419,1382400,by decide,by decide⟩ : ℚ) (⟨17302341,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7391_0_0v (by simp) n7391_0_0t2
private theorem n7391_0_0j3 : SpanFeatureComponent (atomOwner ⟨7391,by decide⟩) 132 (⟨912419,1382400,by decide,by decide⟩ : ℚ) (⟨17302341,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7391_0_0v (by simp) n7391_0_0t3
private theorem n7391_0_0j5 : SpanFeatureComponent (atomOwner ⟨7391,by decide⟩) 132 (⟨912419,1382400,by decide,by decide⟩ : ℚ) (⟨17302341,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7391_0_0v (by simp) n7391_0_0t5
private theorem n7391_0_0j6 : SpanFeatureComponent (atomOwner ⟨7391,by decide⟩) 132 (⟨912419,1382400,by decide,by decide⟩ : ℚ) (⟨17302341,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7391_0_0v (fun _ => activeSpan132) n7391_0_0t6
private theorem n7391_0_0j7 : SpanFeatureComponent (atomOwner ⟨7391,by decide⟩) 132 (⟨912419,1382400,by decide,by decide⟩ : ℚ) (⟨17302341,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7391_0_0v (by simp) n7391_0_0t7
private theorem n7391_0_0j8 : SpanFeatureComponent (atomOwner ⟨7391,by decide⟩) 132 (⟨912419,1382400,by decide,by decide⟩ : ℚ) (⟨17302341,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7391_0_0v (by simp) n7391_0_0t8
private theorem n7391_0_0j9 : SpanFeatureComponent (atomOwner ⟨7391,by decide⟩) 132 (⟨912419,1382400,by decide,by decide⟩ : ℚ) (⟨17302341,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7391_0_0v (by simp) n7391_0_0t9
private theorem n7391_0_0j4 : SpanFeatureComponent (atomOwner ⟨7391,by decide⟩) 132 (⟨912419,1382400,by decide,by decide⟩ : ℚ) (⟨17302341,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7391_valid endpointValue7392_valid endpointPass7391_4
private theorem n7391_0_0j10 : SpanFeatureComponent (atomOwner ⟨7391,by decide⟩) 132 (⟨912419,1382400,by decide,by decide⟩ : ℚ) (⟨17302341,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7391_valid endpointValue7392_valid endpointPass7391_10
theorem atomReplay7391 : Numerics.SpanFeatureBounds (atomOwner ⟨7391,by decide⟩) (atomSpan ⟨7391,by decide⟩) (atomLeft ⟨7391,by decide⟩) (atomRight ⟨7391,by decide⟩) := by
  have hs : atomSpan ⟨7391,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7391,by decide⟩ = (⟨912419,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7391,by decide⟩ = (⟨17302341,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7391_0_0j0
  · exact n7391_0_0j1
  · exact n7391_0_0j2
  · exact n7391_0_0j3
  · exact n7391_0_0j4
  · exact n7391_0_0j5
  · exact n7391_0_0j6
  · exact n7391_0_0j7
  · exact n7391_0_0j8
  · exact n7391_0_0j9
  · exact n7391_0_0j10

theorem replayPart230 : CoversIndices AtomReplayed 7360 7392 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7360 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7360
  · intro h
    exact atomReplay7361
  · intro h
    exact atomReplay7362
  · intro h
    exact atomReplay7363
  · intro h
    exact atomReplay7364
  · intro h
    exact atomReplay7365
  · intro h
    exact atomReplay7366
  · intro h
    exact atomReplay7367
  · intro h
    exact atomReplay7368
  · intro h
    exact atomReplay7369
  · intro h
    exact atomReplay7370
  · intro h
    exact atomReplay7371
  · intro h
    exact atomReplay7372
  · intro h
    exact atomReplay7373
  · intro h
    exact atomReplay7374
  · intro h
    exact atomReplay7375
  · intro h
    exact atomReplay7376
  · intro h
    exact atomReplay7377
  · intro h
    exact atomReplay7378
  · intro h
    exact atomReplay7379
  · intro h
    exact atomReplay7380
  · intro h
    exact atomReplay7381
  · intro h
    exact atomReplay7382
  · intro h
    exact atomReplay7383
  · intro h
    exact atomReplay7384
  · intro h
    exact atomReplay7385
  · intro h
    exact atomReplay7386
  · intro h
    exact atomReplay7387
  · intro h
    exact atomReplay7388
  · intro h
    exact atomReplay7389
  · intro h
    exact atomReplay7390
  · intro h
    exact atomReplay7391
end Frankl.CertificateFeature
